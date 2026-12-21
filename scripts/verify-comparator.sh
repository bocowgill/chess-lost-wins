#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ $# -gt 1 || ($# -eq 1 && "$1" != --local-exports) ]]; then
  printf 'Usage: %s [--local-exports]\n' "$0" >&2
  exit 2
fi

prefix=$(lean --print-prefix)
verification_dir=$(mktemp -d "${TMPDIR:-/tmp}/chess-lost-wins-comparator.XXXXXX")
printf 'Local working directory: %s\n' "$verification_dir"
config="$verification_dir/comparator.json"
python3 - comparator.json "$config" "$prefix" <<'PY'
import json
from pathlib import Path
import sys
source, destination, prefix = sys.argv[1:]
config = json.loads(Path(source).read_text())
assert set(config) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
assert config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution"
assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
assert len(config["theorem_names"]) == 5
config["external_kernels"] = {
    "nanoda": [str(Path(prefix, "bin", "nanoda_bin"))],
    "con-ron": [str(Path(prefix, "bin", "con-ron")), "--verified", "--jobs=4", "--progress=100"],
}
Path(destination).write_text(json.dumps(config, indent=2) + "\n")
PY

if [[ $# -eq 0 ]]; then
  lake comparator --config "$config"
  exit
fi

# Local trusted-source mode (macOS). Hosted verification is independent.
lake --wfail build Solution
lake build Challenge
targets=(
  Quot Quot.mk Quot.lift Quot.ind
  propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam
)
while IFS= read -r theorem; do targets+=("$theorem"); done < <(
  python3 -c 'import json; print("\n".join(json.load(open("comparator.json"))["theorem_names"]))'
)
LEAN_ABORT_ON_PANIC=1 lake env leanexport Challenge -- "${targets[@]}" > "$verification_dir/challenge.ndjson"
LEAN_ABORT_ON_PANIC=1 lake env leanexport Solution -- "${targets[@]}" > "$verification_dir/solution.ndjson"
shasum -a 256 "$verification_dir/challenge.ndjson" "$verification_dir/solution.ndjson"
lake comparator --config "$config" \
  --challenge-from-export "$verification_dir/challenge.ndjson" \
  --solution-from-export "$verification_dir/solution.ndjson" \
  --inadvisably-no-sandbox
