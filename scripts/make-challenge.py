#!/usr/bin/env python3
"""Extract the precise game rules, path and verified presentation statements."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ROOT / "ChessPerfectPlay/Chess5154"
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()


def read(name):
    return (MODULES / (name + ".lean")).read_text()


def between(name, start, end):
    s = read(name)
    return s[s.index(start):s.index(end, s.index(start))].rstrip()


frozen = read("Frozen")
license_header = frozen[:frozen.index("module")].rstrip()
board = frozen[frozen.index("namespace Chess\n"):frozen.index("/-- White has a strategy that guarantees")].rstrip()
live = between("Play", "def Live ", "\ntheorem Live.hasMove")
seat = between("Play", "def seat ", "\n/-- A fixed legal policy")
wins = between("Reset", "def WinsFrom ", "\ntheorem WinsFrom.excludes")
roster = between("Roster", "def unit ", "\nvariable ")
path = between("PawnClock", "def Full ", "\nvariable ")
definitions = between("MarathonStatements", "namespace Chess.Marathon", "\nend Chess.Marathon")
targets = ["starting_point", "longest", "lost_wins", "fixed_plan", "end_choices"]
proof = read("MarathonPublication")
claims = []
for name in targets:
    match = re.search(r"^theorem " + name + r"\b[\s\S]*?(?= := by)", proof, re.M)
    assert match
    claims.append(match.group() + " := by\n  sorry")
header = """module

public import Mathlib

@[expose] public section

/-!
# A sharp maximum of 2,247 consecutive lost wins

From a specified legal 60-ply history, measure the length in half-moves
of a segment whose every decision point, including its endpoint,
is reachable, live and has all sixteen pieces of each color. Optional
draw claims are legal but need not be chosen. The full game semantics
below include automatic draws and checkmate precedence.

The result attains the sharp maximum even if the side to move at every
point has a forced win against all legal opponent strategies. A fixed
four-move list for each color mates in the underlying board rules, and
the separate history-aware winning statement handles optional and
automatic draws. The endpoint also admits two different terminal
moves at the 150th half-move, as well as an immediate draw claim.
-/"""
challenge = "\n\n".join([license_header, header, board, live, seat, wins,
    "namespace Roster\nopen Finset", roster, "end Roster",
    "namespace Small.Wing.Run", path, "end Small.Wing.Run\nend Chess",
    definitions, *claims, "end Chess.Marathon"]) + "\n"
config = {"challenge_module": "Challenge", "solution_module": "Solution",
          "theorem_names": ["Chess.Marathon." + name for name in targets],
          "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
encoded = json.dumps(config, ensure_ascii=False, indent=2) + "\n"
if args.check:
    assert (ROOT / "Challenge.lean").read_text() == challenge
    assert (ROOT / "comparator.json").read_text() == encoded
else:
    (ROOT / "Challenge.lean").write_text(challenge)
    (ROOT / "comparator.json").write_text(encoded)
print(f"{len(targets)} exact targets, {len(challenge.splitlines())} lines, {len(challenge.encode())} bytes")
