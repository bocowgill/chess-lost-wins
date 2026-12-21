# A sharp maximum of 2,247 consecutive lost wins in chess

## Statements

Use ordinary chess including the history-dependent draw rules.
A game is live if no automatic outcome has occurred. A full-army
live segment of length n consists of n legal half-moves and n+1
reachable live decision points, each retaining sixteen pieces of
each color. The two players may decline optional draw claims.

The starting game is reached after the following legal opening.

```text
1.d4 d5 2.Bd2 Bd7 3.Bb4 Bb5 4.Bc5 Bc4 5.Bb6 Bb3
6.a4 a5 7.Nc3 Nc6 8.Ba7 Ba2 9.e3 e6 10.Bb5 Bb4
11.Ba6 Ba3 12.b3 b6 13.Bb7 Bb2 14.Bc8 Bc1
15.Nce2 Nce7 16.Ng3 Ng6 17.c4 c5 18.Ke2 Ke7
19.Kd3 Kd6 20.Kc3 Kc6 21.Bb8 Bb1 22.Ra3 Ra6
23.Qc2 Qc7 24.Nf3 Nf6 25.Rd1 Rd8 26.Rd3 Rd6
27.Ng1 Ng8 28.Nh3 Nh6 29.b4 b5 30.Qb3 Qb6
```

Its FEN is
`1BB5/5ppp/rqkrp1nn/pppp4/PPPP4/RQKRP1NN/5PPP/1bb5 w - - 2 31`.
The theorem includes the actual history, not just the FEN.

**Sharp maximum.** Every full-army live segment from this game has
length at most 2,247. Such a segment exists with a winning strategy
for the side to move at every decision point. Consequently every one
of its 2,247 moves gives the other player a forced win.

**Uniform attack.** Throughout the segment the following list of
White instructions suffices against every legal Black reply,
with early termination at checkmate.

```text
a4-b5, c4-b5, b4-c5, b3-a4
```

For Black the list is reflected vertically.

```text
a5-b4, c5-b4, b5-c4, b6-a5
```

These lists are proved to mate under the board rules. A separate
history-aware winning-strategy theorem establishes the value under
the optional and automatic draw rules. The underlying development
constructs a legal fallback for each player (`fallback_legal`) and
proves existence and uniqueness of the finite result for all pairs
of legal strategies at reachable games, so the opponent quantifier
in the winning predicate is inhabited.

**Endpoint.** At the final point Black has a legal draw claim.
Black can also play Ne2# or Nh7, which both reach halfmove clock 150.
Checkmate takes precedence for Ne2#, and Nh7 results in an automatic draw.

## Why 2,247 is sharp

At the initial point the halfmove clock is 2. Along any full-army
segment, no capture is possible because it would decrease the
opponent's piece count. On each file its two pawns cannot pass one
another. A noncapturing pawn move reduces the number of empty ranks
between the two pawns by at least one. The total initially is 14,
with contributions

| File | a–d (each) | e | f–h (each) |
| --- | ---: | ---: | ---: |
| Empty ranks between pawns | 0 | 2 | 4 |

The clock increases by one on each other move and resets on a
pawn move. Liveness implies a clock below 150, since the automatic
75-move rule or checkmate would end the game at clock 150. Thus

```text
2 + n < 150(14 + 1) = 2250,
```

which yields n ≤ 2247. The proof is independent of the prescribed
strategy and applies to all legal continuations retaining 32 pieces.

Attainment uses knight circuits of lengths six and eight, with
three successive choices of such circuits. A program of 42
periodic knight instructions, four entry instructions, 14 pawn
pushes and a schedule describes the continuation. The first
interval has 147 quiet moves. Each of the next fourteen
intervals has a pawn push and 149 quiet moves. The resulting
count is 147 + 14 + 14×149 = 2247. The independent replay finds
at most four occurrences of each board and turn on the
constructed continuation.

The local attack is adapted from the 4×4 Silverman position,
whose short forced win was already known. The two remote bishops
of the attacking side restrict king escapes behind the 4×4
region. The left wing is invariant during the long sequence.
The first move of either four-instruction plan is a capture,
which resets the draw clock. The formal proof lifts the short
attack to a history-aware win.

The claim does not specify a minimum number of instructions or
minimum proof size. The extremum is for the specified starting
history and full-army live segments. The full recorded PGN plays
the final Black checkmate after the counted segment.

## Verification

The [proof](Challenge.lean) directly states the history-aware
game semantics, legal initial route, full-army live segment,
winning strategy and fixed mating list. The supporting Lean
development proves the pawn-space bound, reachability, the
local universal attack and history safeguards. The
[independent witness replay](verification/witness.txt)
also checks the exact opening, compact circuit schedule, PGN,
every legal adversarial reply to each plan and both final moves.
