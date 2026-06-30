module Main (main) where

import HaskellSkills.Lint qualified as Lint

main :: IO ()
main =
  Lint.check
    [ Lint.module_ "app/StepperExec.hs"
    ]
