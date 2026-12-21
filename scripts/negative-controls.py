#!/usr/bin/env python3
"""The independent replay rejects a shortened circuit and changed PGN."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
assert __debug__
with tempfile.TemporaryDirectory(prefix="lost-wins-negative-") as name:
    trial = Path(name)
    for folder in ("ChessPerfectPlay", "examples", "scripts"):
        shutil.copytree(ROOT/folder, trial/folder)
    script = trial/"scripts/check-witness.py"
    program = trial/"ChessPerfectPlay/Chess5154/WingProgram.lean"
    original = program.read_text()
    assert original.count("chunk0 := zipMoves w0 b0 0 0 147") == 1
    program.write_text(original.replace("chunk0 := zipMoves w0 b0 0 0 147",
                                         "chunk0 := zipMoves w0 b0 0 0 146"))
    first = subprocess.run([sys.executable,"-B",str(script)],capture_output=True,text=True)
    assert first.returncode and "AssertionError" in first.stderr
    assert "len(decoded) == 2247" in first.stderr
    print("PASS shortened compact circuit rejected")
    program.write_text(original)
    pgn = trial/"examples/marathon.pgn"
    source = pgn.read_text()
    # The new first move is legal, but is not the exact source history.
    assert source.count("1. d4 d5") == 1
    pgn.write_text(source.replace("1. d4 d5","1. d3 d5"))
    second = subprocess.run([sys.executable,"-B",str(script)],capture_output=True,text=True)
    assert second.returncode and "AssertionError" in second.stderr
    print("PASS altered opening PGN rejected")
