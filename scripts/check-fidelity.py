#!/usr/bin/env python3
"""Check pinned W007 sources, port transformations and exact public targets."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULES = ROOT / "ChessPerfectPlay/Chess5154"
manifest = json.loads((ROOT / "source-provenance.json").read_text())
config = json.loads((ROOT / "comparator.json").read_text())
parser = argparse.ArgumentParser()
parser.add_argument("--original", type=Path, help="Chess-perfect-play worktree")
args = parser.parse_args()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def port(text, name):
    text = re.sub(r"^import (.+)$", r"public import \1", text, flags=re.M)
    imports = list(re.finditer(r"^public import .+$", text, re.M))
    first,last = imports[0].start(),imports[-1].end()
    text = text[:first]+"module\n\n"+text[first:last]+"\n\n@[expose] public section"+text[last:]
    aliases = {"if_pos":"ite_eq_left","if_neg":"ite_eq_right","if_true":"ite_true",
        "if_false":"ite_false","dif_pos":"dite_eq_left","dif_neg":"dite_eq_right",
        "Nat.strong_induction_on":"Nat.strongRecOn"}
    text = re.sub(r"\b(?:"+"|".join(map(re.escape,aliases))+r")\b", lambda m:aliases[m.group()], text)
    text = text.replace("private instance ","instance ")
    if name == "Roster.lean":
        text = text.replace(
            "def unit (d : Color) : Option Piece → ℕ\n  | some pc => if pc.color = d then 1 else 0\n  | none => 0",
            "def unit (d : Color) (pc : Option Piece) : ℕ :=\n  Option.casesOn pc 0 (fun v ↦ if v.color = d then 1 else 0)")
    if name == "Formation.lean":
        i = 0
        def rename(match):
            nonlocal i
            i += 1
            return f"instance formationDecision{i} "
        text = re.sub(r"^instance (?=\()", rename, text, flags=re.M)
        assert i == 4
    if name == "Marker.lean":
        text = text.replace("split_ifs <;> first | contradiction | exact v | simp",
                            "split_ifs <;> first | exact v | simp")
    if name in ("Vacated.lean","RookRight.lean"):
        text = text.replace("split_ifs at on <;> first | exact on | contradiction |",
                            "split_ifs at on <;> first | exact on |")
    return text


if args.original:
    args.original = args.original.resolve()
    inventory = args.original / "workstreams/W007-chess-5154/evidence/snapshot.sha256"
    assert digest(inventory) == manifest["w007_manifest_sha256"]
    old_hashes = {name: h for h,name in (line.split("  ", 1) for line in inventory.read_text().splitlines())}

paths=set()
for record in manifest["files"]:
    path=ROOT / record["path"]
    paths.add(path)
    assert digest(path)==record["ported_sha256"],path
    if args.original:
        old=args.original / record["path"]
        assert digest(old)==old_hashes[record["path"]]==record["original_sha256"]
        method=record["method"]
        if method.startswith("prior port: "):
            prior=args.original / "submissions" / method.split(": ",1)[1] / record["path"]
            assert path.read_bytes()==prior.read_bytes(),path
        else:
            assert port(old.read_text(),old.name)==path.read_text(),path

for record in manifest["new_modules"]:
    path=ROOT / record["path"]
    paths.add(path)
    assert digest(path)==record["sha256"],path

for record in manifest["auxiliary"]:
    path=ROOT / record["path"]
    assert digest(path)==record["sha256"],path
    if args.original:
        old=args.original / record["original_path"]
        assert digest(old)==old_hashes[record["original_path"]]==record.get("original_sha256",record["sha256"])
        if record.get("method")=="example path adaptation":
            assert path.read_text()==old.read_text().replace("../marathon.html","../examples/marathon.html")

assert paths == set(MODULES.glob("*.lean"))
assert len(manifest["files"]) == 131 and len(manifest["new_modules"]) == 2 and len(paths) == 133
subprocess.run([sys.executable, str(ROOT/"scripts/make-challenge.py"),"--check"],check=True)
challenge=(ROOT/"Challenge.lean").read_text()
assert re.findall(r"^(?:public )?import (.+)$",challenge,re.M)==["Mathlib"]
assert challenge.count("\n  sorry\n")==len(config["theorem_names"])==5
assert len(challenge.splitlines())<=1000 and len(challenge.encode())<=100*1024
assert set(config["permitted_axioms"])=={"propext","Quot.sound","Classical.choice"}
for path in [*ROOT.glob("*.lean"),*paths,*ROOT.glob("scripts/*.lean")]:
    assert not path.is_symlink()
    source=path.read_text()
    assert re.search(r"^module\s*$",source,re.M),path
    assert len(source.splitlines())<=10000,path
    if path == ROOT/"Challenge.lean":continue
    code=re.sub(r"/-[\s\S]*?-/","",source)
    code=re.sub(r'--[^\n]*|"[^"\n]*"',"",code)
    assert not re.search(r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool)\b|(?m:^\s*axiom\s)",code),path
print("PASS 131 W007 modules and two exact presentation wrappers, witnesses and Challenge limits")
if args.original:print("PASS original inventory and exact port transformations")
