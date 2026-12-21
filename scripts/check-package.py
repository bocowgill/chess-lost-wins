#!/usr/bin/env python3
"""Check the curated repository footprint, local links and package hashes."""
import argparse
import hashlib
import os
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--write-manifests", action="store_true")
args = parser.parse_args()
assert __debug__
package_record = ROOT / "verification/final-package.sha256"
proof_record = ROOT / "verification/verified-proof.sha256"
layout_report = ROOT / "verification/package-check.txt"
FILES = []
for directory, subdirectories, files in os.walk(ROOT):
    subdirectories[:] = sorted(
        s for s in subdirectories if s not in (".git", ".lake", "__pycache__")
    )
    for filename in files:
        path = Path(directory) / filename
        if path == package_record or filename == ".DS_Store":
            continue
        assert not path.is_symlink()
        FILES.append(path)

for path in FILES:
    source = path.read_text()
    assert source.endswith("\n"), path
    assert all(line == line.rstrip() for line in source.splitlines()), path
    if path.suffix == ".md":
        for target in re.findall(r"\]\(([^)]+)\)", source):
            if target.startswith(("https://", "http://", "#")):
                continue
            target = target.split("#")[0]
            assert (path.parent / target).resolve().is_relative_to(ROOT), (path, target)
            assert (path.parent / target).exists(), (path, target)

lean_files = [p for p in FILES if p.suffix == ".lean"]
max_lines = max(len(p.read_text().splitlines()) for p in lean_files)
assert max_lines <= 10000
size = sum(p.stat().st_size for p in FILES)
assert size < 500 * 1024 * 1024
lines = [
    "PASS local Markdown links, UTF-8 text and whitespace, pinned text witness files",
    f"PASS {len(lean_files)} Lean files; largest {max_lines} lines",
    "PASS curated size below 500 MiB",
]
layout_text = "\n".join(lines) + "\n"
print(layout_text, end="")

proof_files = [
    path for path in FILES
    if path.suffix in (".lean", ".py", ".sh")
    or path.suffix in (".mjs", ".pgn", ".html")
    or path.name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                    "comparator.json", "source-provenance.json", "requirements.txt")
]


def manifest(paths):
    return "".join(
        hashlib.sha256(path.read_bytes()).hexdigest()
        + "  " + str(path.relative_to(ROOT)) + "\n" for path in sorted(paths)
    )


if args.write_manifests:
    proof_record.write_text(manifest(proof_files))
    layout_report.write_text(layout_text)
    final_files = set(FILES) | {proof_record, layout_report}
    package_record.write_text(manifest(final_files))
else:
    assert layout_report.read_text() == layout_text
    assert proof_record.read_text() == manifest(proof_files)
    assert package_record.read_text() == manifest(FILES)
    print("PASS proof and full package SHA-256 manifests")
