# Standalone verification report

Prepared 2026-12-21 for the standalone repository
`bocowgill/chess-lost-wins`. The responsible author confirmed review
and authorized GitHub publication. Hosted Palomar verification remains
pending. The standalone project isolates the W007 result on consecutive
lost wins, with two presentation wrappers.

## Exact results

The five [Challenge statements](../Challenge.lean) are

- `Chess.Marathon.starting_point` — reachable live full-army starting
  history, clock 2.
- `Chess.Marathon.longest` — exact greatest live full-army length,
  2247.
- `Chess.Marathon.lost_wins` — same maximum with a winning mover
  at each of the 2248 points.
- `Chess.Marathon.fixed_plan` — same maximum with the explicit
  four-instruction mating lists and history-aware wins.
- `Chess.Marathon.end_choices` — Black can claim a draw or make
  either of two moves reaching clock 150, giving checkmate or
  automatic draw respectively.

The original certificate uses 42 periodic knight instructions,
four entry instructions and fourteen pawn pushes in a schedule.
The formal proof covers all legal opposing responses to the
specified attack at every reachable live point. The pawn-space
bound applies to all full-army live continuations from the fixed
history.

## Local validation

| Check | Result | Evidence |
| --- | --- | --- |
| W007 original and W008 subsequent snapshot | PASS | [history-integrity](history-integrity.txt) |
| Exact 131-module source port and presentation statements | PASS | [source fidelity](fidelity.txt) |
| Original schedule regeneration | PASS | [regeneration](regeneration.txt) |
| Exact PGN, schedule, legal replies, 50/75-move and repetition safeguards | PASS | [independent replay](witness.txt) |
| Interactive viewer | PASS | [viewer tests](viewer.txt) |
| Shortened circuit and changed PGN mutation controls | PASS | [negative controls](negative-controls.txt) |
| Lean Solution with warnings treated as errors | PASS | [build](solution-build-final.txt) |
| Full axiom audit | PASS, 133 modules, 4,988 constants, 3,041 theorem constants | [audit](axioms.txt) |
| Metadata schema and exact target axiom records | PASS | [metadata](metadata.txt) |
| Exact Comparator and full kernel replay | PASS, Lean, con-ron, NanoDa | [Comparator](comparator.txt) |
| Final package integrity and whitespace | PASS | `verification/package-check.txt` |

All five theorems depend exactly on the three permitted standard
axioms propext, Classical.choice and Quot.sound. The Challenge
contains five intentional theorem placeholders isolated from Solution.
The 715-line, 27,927-byte Challenge meets the hard 1000-line and 100 KiB limits,
while exceeding the preferred line count.

The pinned proof export passed all three local kernels. Con-ron
accepted 7,196 declarations in verified mode. The exact statement
comparison returned `Your solution is okay!`. This is the local
trusted-source check with the Linux sandbox disabled on macOS. Hosted
Palomar verification remains a separate gate. Earlier declaration
matching failures were resolved by explicit, equivalent recursors,
with the original and corrected build logs retained separately.

The independent replay checks all 2,247 actual plies and the fixed
attacks at all 2,248 decision points, including 22,480 attack nodes,
8,992 opposing replies and 4,496 mating leaves. Every pawn reset
occurs at clock 149, with the final point also at 149. A maximum of
four repetitions was found. The exact 60-ply prefix is included
in the legal-history check, and the first move of each mating attack
is a capture. All opponent claims are ruled out in replay. At the
final point Ne2# and Nh7 achieve the specified distinct outcomes.

## Source and novelty

See [novelty and rule audit](../novelty-audit.md) for prior longest-game
constructions, the earlier Silverman board tactic, FIDE rules and
the scope of the suggested novelty claim. The unrestricted initial
game value remains outside this result.

The curated files and the proof inputs are bound by
`verification/final-package.sha256` and
`verification/verified-proof.sha256`.

Metadata is author-reviewed. Bo Cowgill confirmed his review of this
standalone result and responsibility as author and maintainer. The
structured metadata identifies the predecessor W007 source inventory.
