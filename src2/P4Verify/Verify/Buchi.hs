-- | Move 1 of the full-LTL roadmap: compile the *negation* of an 'LTL' formula
-- to a generalized Büchi automaton (GBA). The automaton accepts exactly the
-- runs that violate the original property, so an accepting product lasso is a
-- counterexample and its absence is a proof.
--
-- The construction is the declarative Baier–Katoen GNBA (Principles of Model
-- Checking, Def. 5.34): states are the /elementary/ subsets of the closure of
-- @¬φ@; a state's atom literals are its observation guard; acceptance is
-- generalized Büchi with one class per @Until@ subformula. It is a finite,
-- concrete object — atoms are kept opaque and evaluated later by the product.
module Verify.Buchi
  ( Lit(..)
  , Gba(..)
  , ltlNegationGba
  ) where

import Data.List (nub, sort)
import Verify.Temporal.Logic (LTL(..))

-- | A guard literal over an atom: @Lit True a@ requires @a@, @Lit False a@ requires @¬a@.
data Lit atom = Lit Bool atom
  deriving (Eq, Show)

-- | A generalized Büchi automaton. States are @0 .. gbaStateCount-1@.
-- @gbaAccept@ lists the acceptance classes (each a list of accepting state
-- indices); an empty @gbaAccept@ means every state is accepting.
data Gba atom = Gba
  { gbaStateCount :: Int
  , gbaInit       :: [Int]
  , gbaLabel      :: [[Lit atom]]
  , gbaTrans      :: [[Int]]
  , gbaAccept     :: [[Int]]
  }
  deriving (Show)

-- | Minimal LTL with negation (for the closure), atoms kept opaque.
data F atom
  = FTrue
  | FAtom atom
  | FNot (F atom)
  | FAnd (F atom) (F atom)
  | FNext (F atom)
  | FUntil (F atom) (F atom)
  deriving (Eq, Ord, Show)

-- | Negation with double-negation cancellation (keeps the closure finite).
fnot :: F atom -> F atom
fnot = \case
  FNot x -> x
  x -> FNot x

-- | Translate the surface 'LTL' into the minimal connective set.
toF :: LTL atom -> F atom
toF = \case
  LTLTrue -> FTrue
  LTLFalse -> fnot FTrue
  LTLAtom a -> FAtom a
  LTLNot x -> fnot (toF x)
  LTLAnd a b -> FAnd (toF a) (toF b)
  LTLOr a b -> fnot (FAnd (fnot (toF a)) (fnot (toF b)))
  LTLNext x -> FNext (toF x)
  LTLFinally x -> FUntil FTrue (toF x)
  LTLGlobally x -> fnot (FUntil FTrue (fnot (toF x)))
  LTLUntil a b -> FUntil (toF a) (toF b)
  LTLRelease a b -> fnot (FUntil (fnot (toF a)) (fnot (toF b)))

{- LaTeX (paper Figure 4a): negation GBA construction (Baier--Katoen GNBA).

\noindent\textbf{(a) Negation automaton} $\mathcal{A}_{\neg\varphi}$ (Baier--Katoen GNBA of $\psi=\neg\varphi$).
Let $\mathrm{cl}(\psi)$ be the closure of $\psi$ (subformula- and negation-closed).
A set $B\subseteq\mathrm{cl}(\psi)$ is \emph{elementary} iff it is maximally
consistent ($\mathit{true}\in B$; for each $g$, exactly one of $g,\neg g\in B$) and
locally consistent:
\[
g_1\wedge g_2 \in B \iff g_1\in B \wedge g_2\in B,
\qquad
\big(g_2\in B \Rightarrow g_1\,U\,g_2\in B\big)\ \wedge\
\big(g_1\,U\,g_2\in B \wedge g_2\notin B \Rightarrow g_1\in B\big).
\]
$\mathcal{A}_{\neg\varphi}=(Q,\,Q_0,\,\delta,\,\ell,\,\{F_1,\dots,F_m\})$ with
$Q=\{\text{elementary }B\}$, $\ \ell(B)=B\cap\mathit{AP}$ (atom literals),
$\ Q_0=\{B\mid \psi\in B\}$, one class per until
$F_{g_1 U g_2}=\{B\mid g_1\,U\,g_2\notin B \vee g_2\in B\}$, and
\[
B \xrightarrow{\ \delta\ } B' \iff
\Big(\forall\, X g\in\mathrm{cl}:\ Xg\in B \Leftrightarrow g\in B'\Big)\ \wedge\
\Big(\forall\, g_1 U g_2\in\mathrm{cl}:\ g_1\,U\,g_2\in B \Leftrightarrow
   g_2\in B \vee (g_1\in B \wedge g_1\,U\,g_2\in B')\Big).
\]
-}
ltlNegationGba :: Ord atom => LTL atom -> Gba atom
ltlNegationGba formula =
  Gba
    { gbaStateCount = length states
    , gbaInit = [i | (i, b) <- indexed, target `elem` b]
    , gbaLabel = [[Lit (FAtom a `elem` b) a | a <- atomsCl] | b <- states]
    , gbaTrans = [[j | (j, b') <- indexed, transOk b b'] | b <- states]
    , gbaAccept = [[i | (i, b) <- indexed, notElem u b || y `elem` b] | u@(FUntil _ y) <- untils]
    }
  where
    target = fnot (toF formula)

    sub f = f : case f of
      FNot x -> sub x
      FAnd x y -> sub x ++ sub y
      FNext x -> sub x
      FUntil x y -> sub x ++ sub y
      _ -> []
    cl = nub (FTrue : fnot FTrue : concatMap (\g -> [g, fnot g]) (sub target))
    atomsCl = nub [a | FAtom a <- cl]
    untils = nub [u | u@FUntil {} <- cl]

    -- one representative per {f, ¬f} pair; an assignment picks a side of each.
    reps = nub [min f (fnot f) | f <- cl]
    states = nub [sort choice | choice <- mapM (\r -> [r, fnot r]) reps, elementary choice]
    indexed = zip [0 ..] states

    elementary b =
      FTrue `elem` b
        && and [(FAnd x y `elem` b) == (x `elem` b && y `elem` b) | FAnd x y <- cl]
        && and [untilLocal b x y | FUntil x y <- cl]

    untilLocal b x y =
      (notElem y b || elem (FUntil x y) b)
        && (notElem (FUntil x y) b || elem y b || elem x b)

    transOk b b' =
      and [(FNext x `elem` b) == (x `elem` b') | FNext x <- cl]
        && and
          [ (FUntil x y `elem` b) == (y `elem` b || (x `elem` b && FUntil x y `elem` b'))
          | FUntil x y <- cl
          ]
