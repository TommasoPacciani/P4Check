"""Flask server for webapp2 — the src2 (p4-core) verify→debug pipeline.

Repoints the old webapp at the new exes:
  * /verify       -> verify-arch2            (one-shot JSON verdict)
  * /debug/start  -> verify-debug-frontend2  (long-lived JSON-over-stdio, the
    shared Session core)
  * /debug/command, /debug/stop drive that process.

The control-plane input model is a request parameter (--model). Only
``byactions-fresh`` is wired through today; the UI greys the others out.
"""

import json
import os
import socket
import subprocess
import tempfile
import uuid

from flask import Flask, jsonify, render_template, request

app = Flask(__name__)

# Root of the cabal project (one level up from webapp2/)
PROJECT_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
EXAMPLE_DIR = os.path.join(os.path.dirname(__file__), "example")
VERIFY_EXE = "verify-arch2"
VERIFY_DEBUG_FRONTEND_EXE = "verify-debug-frontend2"

SPEC_EXT = ".p4-ltl"

# The only model the engine refutes with a synthesized counterexample today.
DEFAULT_MODEL = "byactions-fresh"
ALLOWED_MODELS = {"byactions-fresh", "byactions-fixed", "byentries"}

# Active debug sessions: session_id -> subprocess.Popen
debug_sessions: dict[str, subprocess.Popen] = {}


def _read_text(path: str) -> str:
    with open(path, encoding="utf-8") as f:
        return f.read()


def _matches_example_spec(program_name: str, filename: str) -> bool:
    """A spec belongs to <program> if it is <program>.p4-ltl or
    <program>.<label>.p4-ltl."""
    if not filename.endswith(SPEC_EXT):
        return False
    if filename == program_name + SPEC_EXT:
        return True
    return filename.startswith(program_name + ".")


def _example_spec_label(program_name: str, filename: str) -> str | None:
    if filename == program_name + SPEC_EXT:
        return None
    inner = filename[len(program_name) + 1 : -len(SPEC_EXT)]
    return inner or None


def _example_spec_sort_key(program_name: str, filename: str) -> tuple[bool, str]:
    label = _example_spec_label(program_name, filename)
    return (label is not None, label or "")


def _example_spec_display_name(program_name: str, filename: str) -> str:
    return _example_spec_label(program_name, filename) or "default"


def _model_arg(data: dict) -> str:
    model = (data or {}).get("model", DEFAULT_MODEL)
    return model if model in ALLOWED_MODELS else DEFAULT_MODEL


@app.route("/")
def index():
    return render_template("index.html")


@app.route("/examples")
def examples():
    """Scan example/ for .p4 files with one or more matching .p4-ltl specs."""
    result = {}
    if not os.path.isdir(EXAMPLE_DIR):
        return jsonify(result)

    example_files = sorted(os.listdir(EXAMPLE_DIR))
    for fname in example_files:
        if not fname.endswith(".p4"):
            continue
        program_name = fname[:-3]
        spec_files = sorted(
            (s for s in example_files if _matches_example_spec(program_name, s)),
            key=lambda s: _example_spec_sort_key(program_name, s),
        )
        result[program_name] = {
            "display_name": program_name,
            "program_file": fname,
            "program": _read_text(os.path.join(EXAMPLE_DIR, fname)),
            "selected_spec_id": spec_files[0] if spec_files else None,
            "specs": [
                {
                    "id": s,
                    "display_name": _example_spec_display_name(program_name, s),
                    "spec_file": s,
                    "content": _read_text(os.path.join(EXAMPLE_DIR, s)),
                }
                for s in spec_files
            ],
        }
    return jsonify(result)


def _write_sources(program: str, spec: str) -> tuple[str, str]:
    p4_fd, p4_path = tempfile.mkstemp(suffix=".p4")
    tl_fd, tl_path = tempfile.mkstemp(suffix=SPEC_EXT)
    with os.fdopen(p4_fd, "w") as f:
        f.write(program)
    with os.fdopen(tl_fd, "w") as f:
        f.write(spec)
    return p4_path, tl_path


@app.route("/verify", methods=["POST"])
def verify():
    """Run the one-shot verifier; return its JSON verdict verbatim."""
    data = request.get_json()
    p4_path, tl_path = _write_sources(data.get("program", ""), data.get("spec", ""))
    try:
        result = subprocess.run(
            ["cabal", "run", "-v0", VERIFY_EXE, "--", p4_path, tl_path, "--model", _model_arg(data)],
            capture_output=True,
            text=True,
            timeout=120,
            cwd=PROJECT_ROOT,
        )
        stdout = result.stdout.strip()
        try:
            return jsonify(json.loads(stdout))
        except json.JSONDecodeError:
            return jsonify({"verdict": "error", "reason": stdout or result.stderr, "epochs": []})
    except subprocess.TimeoutExpired:
        return jsonify({"verdict": "error", "reason": "Verification timed out (120s)", "epochs": []})
    except Exception as e:
        return jsonify({"verdict": "error", "reason": str(e), "epochs": []})
    finally:
        os.unlink(p4_path)
        os.unlink(tl_path)


def _read_json_line(proc: subprocess.Popen) -> str | None:
    """Next JSON object line from proc stdout, skipping non-JSON noise."""
    while True:
        line = proc.stdout.readline()
        if not line:
            return None
        stripped = line.lstrip()
        if stripped.startswith("{"):
            return stripped.strip()


def _send_command(proc: subprocess.Popen, command: dict) -> dict:
    proc.stdin.write(json.dumps(command) + "\n")
    proc.stdin.flush()
    response_line = _read_json_line(proc)
    if not response_line:
        raise RuntimeError("verify-debug-frontend2 ended unexpectedly")
    return json.loads(response_line)


@app.route("/debug/start", methods=["POST"])
def debug_start():
    """Spawn verify-debug-frontend2 and return its first (ready) frame."""
    data = request.get_json()
    p4_path, tl_path = _write_sources(data.get("program", ""), data.get("spec", ""))
    try:
        proc = subprocess.Popen(
            ["cabal", "run", "-v0", VERIFY_DEBUG_FRONTEND_EXE, "--", p4_path, tl_path, "--model", _model_arg(data)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=PROJECT_ROOT,
        )
        ready_line = _read_json_line(proc)
        if not ready_line:
            stderr = proc.stderr.read() if proc.stderr else ""
            proc.kill()
            os.unlink(p4_path)
            os.unlink(tl_path)
            return jsonify({"error": "verify-debug-frontend2 produced no JSON output", "stderr": stderr})
        try:
            ready = json.loads(ready_line)
        except json.JSONDecodeError:
            proc.kill()
            os.unlink(p4_path)
            os.unlink(tl_path)
            return jsonify({"error": "Failed to parse ready response", "raw": ready_line})

        session_id = str(uuid.uuid4())
        debug_sessions[session_id] = proc
        proc._webapp2_temps = (p4_path, tl_path)
        return jsonify({"session_id": session_id, "ready": ready})
    except Exception as e:
        for path in (p4_path, tl_path):
            try:
                os.unlink(path)
            except OSError:
                pass
        return jsonify({"error": str(e)})


@app.route("/debug/command", methods=["POST"])
def debug_command():
    """Forward one JSON command to an active session, return the response frame."""
    data = request.get_json()
    session_id = data.get("session_id")
    command = data.get("command", {})

    if not session_id or session_id not in debug_sessions:
        return jsonify({"error": "Invalid or expired debug session"}), 404

    proc = debug_sessions[session_id]
    if proc.poll() is not None:
        _cleanup_session(session_id)
        return jsonify({"error": "Debug session has ended"}), 410

    try:
        response = _send_command(proc, command)
        if response.get("type") == "done":
            _cleanup_session(session_id)
        return jsonify(response)
    except (BrokenPipeError, OSError, RuntimeError):
        _cleanup_session(session_id)
        return jsonify({"error": "Debug session connection lost"}), 410
    except json.JSONDecodeError:
        return jsonify({"error": "Invalid response from debugger"}), 500


@app.route("/debug/stop", methods=["POST"])
def debug_stop():
    data = request.get_json()
    session_id = data.get("session_id")
    if not session_id or session_id not in debug_sessions:
        return jsonify({"status": "ok", "message": "No active session"})
    _cleanup_session(session_id)
    return jsonify({"status": "ok"})


def _cleanup_session(session_id: str):
    proc = debug_sessions.pop(session_id, None)
    if proc is None:
        return
    try:
        proc.kill()
        proc.wait(timeout=5)
    except Exception:
        pass
    for path in getattr(proc, "_webapp2_temps", ()) or ():
        try:
            os.unlink(path)
        except OSError:
            pass


if __name__ == "__main__":
    def _choose_port(preferred: int) -> int:
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as probe:
            try:
                probe.bind(("", preferred))
            except OSError:
                probe.bind(("", 0))
            return probe.getsockname()[1]

    port = int(os.environ.get("P4CHECK2_PORT") or _choose_port(5001))
    os.environ["P4CHECK2_PORT"] = str(port)
    print(f"Starting webapp2 on http://127.0.0.1:{port}")
    app.run(debug=True, port=port)
