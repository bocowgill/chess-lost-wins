# A sharp maximum of 2,247 consecutive lost wins in chess

Bo Cowgill

In ordinary chess, both players can repeatedly throw away a forced win.
From the specific position reached by the legal opening in this
formalization, the longest continuation preserving all 32 pieces and
remaining live at every decision point is **2,247 half-moves**. The
same maximum is achieved with the side to move winning at every
one of the 2,248 decision points.

```text
After 30...Qb6, White to move

8  . B B . . . . .
7  . . . . . p p p
6  r q k r p . n n
5  p p p p . . . .
4  P P P P . . . .
3  R Q K R P . N N
2  . . . . . P P P
1  . b b . . . . .
   a b c d e f g h
```

Each color can win by a fixed four-instruction mating attack in
the left wing. Instead, the constructed continuation moves knights
in the right wing and advances a pawn just before the automatic
75-move draw would end the game. At the final decision point Black
can claim a draw, play **Ne2#** or play **Nh7** for the automatic draw.

The theorem concerns the fixed reachable history and full-army
restriction. It is a construction about game-theoretic value,
and the value of chess from the usual starting array remains open.

- [Play the constructed game in the interactive viewer](examples/marathon.html)
- [PGN of the complete constructed game](examples/marathon.pgn)
- [Research note](research-note.md)
- [Novelty and rule audit](novelty-audit.md)
- [Exact Lean statements](Challenge.lean)
- [Verification report](verification/REPORT.md)

Codex was used to formalize and verify the result. A working paper
is in preparation.

## Reproduce

Install the toolchain specified by `lean-toolchain` and run

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake env lean scripts/Audit.lean
python3 -B scripts/check-fidelity.py
python3 -B scripts/check-package.py
```

Challenge contains five intentional statement holes for Comparator.
Solution and its proof modules contain completed proofs. For the
independent replay with the pinned chess library, use

```sh
python3 -m pip install -r requirements.txt
python3 -B scripts/check-witness.py
node scripts/test-marathon.mjs
```

The [provenance manifest](source-provenance.json) records the exact
research sources and compatibility port, and [SUBMIT.md](SUBMIT.md)
describes the registry preparation.
