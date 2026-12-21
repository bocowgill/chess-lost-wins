#!/usr/bin/env python3
"""Validate the YAML and its correspondence to Comparator and the axiom report.

Requires PyYAML and jsonschema. Pass the official v0.4 schema from the
mathlib-initiative/formalization.yaml repository.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("schema", type=Path)
parser.add_argument("--arxiv-taxonomy", type=Path)
parser.add_argument("--msc-taxonomy", type=Path)
args = parser.parse_args()

schema = json.loads(args.schema.read_text())
metadata = yaml.safe_load((ROOT / "formalization.yaml").read_text())
config = json.loads((ROOT / "comparator.json").read_text())
jsonschema.Draft7Validator(schema).validate(metadata)
assert metadata["version"] == "v0.4"
assert metadata["project"]["responsible_maintainers"]
assert metadata["project"]["description"]
assert metadata["project"]["license"] == "Apache-2.0"
assert "Apache License" in (ROOT / "LICENSE").read_text()
assert metadata["status"]["sorry_count"] == metadata["status"]["sorry_in_definitions"] == 0
results = metadata["status"]["main_results"]
assert [r["declaration"] for r in results] == config["theorem_names"]
axiom_report = (ROOT / "verification/axioms.txt").read_text()
for result in results:
    name = result["declaration"]
    assert result["comparator_config"] == "comparator.json"
    assert result["sorry_count"] == 0
    assert (ROOT / result["file"]).is_file()
    line = next(line for line in axiom_report.splitlines() if line.startswith(f"'{name}' "))
    if result["axioms"]:
        m = re.search(r"\[(.*)\]", line)
        assert m and set(m.group(1).split(", ")) == set(result["axioms"])
    else:
        assert "does not depend on any axioms" in line

for key, file in (("arxiv",args.arxiv_taxonomy), ("msc2020",args.msc_taxonomy)):
    codes = metadata["classification"][key]
    assert codes and len(codes) == len(set(codes))
    if file:
        taxonomy = json.loads(file.read_text())
        assert all(code in taxonomy for code in codes)
        print(f"PASS {key} taxonomy codes: {', '.join(codes)}")

print("PASS metadata against schema v0.4")
print("Schema SHA-256:", hashlib.sha256(args.schema.read_bytes()).hexdigest())
print("PASS five target records, source paths and exact axiom metadata")
print("Review status:", metadata["review"]["status"])
