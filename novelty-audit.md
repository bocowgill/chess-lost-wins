# Novelty and rule audit

Prepared 2026-12-21. The contribution under review is a sharp
full-army live segment bound from a specified reachable chess
history, attained even when the game-theoretic winner switches
on every move.

## Prior work

- Tom Murphy VII, [Is this the longest Chess game?](https://blog.mathieuacher.com/assets/longest.pdf)
  (SIGBOVIK, 1 April 2020), constructs a 17,697-ply orthodox game
  using the 75-move and fivefold repetition rules. His construction
  already establishes the clock-reset and reversible-move approach
  to making legal play long. The full-army constraint, fixed reachable
  history, and forced-winner reversal at every move are the different
  conditions of our theorem.
- [François Labelle’s longest-game analysis](https://www.wismuth.com/chess/longest-game.html)
  presents the established 75-move accounting for very long chess
  games. We do not claim novelty for the clock-reset calculation.
- [Kirill Kryukov's analysis of 4×4 chess](https://kirill-kryukov.com/chess/4x4-chess/)
  gives the previously proposed Silverman board and its four-move
  mating solution. One displayed king-capture variation specifies
  bxa3 after the move to b3. The legal universal continuation for
  our specific board is bxc3. The primary Silverman 1981 source
  was not located. We attribute the board via Kryukov and leave
  priority for individual mating moves unclaimed. A prior discussion
  of multiple solutions also appears in [Puzzling Stack Exchange](https://puzzling.stackexchange.com/questions/78279/4x4-chessboard-bishops-and-knights-are-removed-4-moves-to-checkmate).
- Mehmet Mars Seven, [Repetition does not change the game-theoretic
  value of chess](https://kclpure.kcl.ac.uk/ws/portalfiles/portal/386663587/repetition-in-chess.pdf)
  (manuscript dated 9 September 2026), studies whether perfect-play
  value changes under alternative repetition conventions. His result
  concerns strategies preserving a win. Our constructed moves
  abandon wins and repetition is controlled by the actual history.
- The [2019 longest series of mutual exclamation-mark moves question](https://chess.stackexchange.com/questions/24140/longest-series-of-mutual-moves)
  and the endgame-record examples in its answers concern unique
  value-preserving moves. This is a distinct maximization target.
- A [chess history account of missed mates](https://chesshistory.com/winter/extra/missedmates.html)
  documents examples of missed immediate wins in play and analysis.
  We found no previous mathematical result with our exact sharp
  full-army alternating-winner claim in the sources searched.

Searches used the exact quantity 2,247, consecutive missed wins,
mutual blunders, alternating forced wins, value-preserving moves,
longest legal game and four-by-four mating studies. This search does
not establish priority. The proposed publication claim combines a
specified sharp extremum, a witnessed forced-winner reversal at every
live decision point, and a uniform four-instruction attack. Avoid a
claim about the longest unrestricted chess game, all possible full-army
starting positions, games actually played or priority for the short tactic.

## Rule conventions

[FIDE Laws effective January 2023](https://handbook.fide.com/chapter/e012023)
provide the source rules. Article 9.6 prescribes automatic fivefold
repetition and the 75-move termination, with checkmate taking precedence.
Article 9.2 and 9.3 provide optional threefold and 50-move claims,
including by an intended move. Article 5 defines checkmate, stalemate
and dead position. The Lean game treats a draw claim as a distinct
available action, and includes actual history when deciding repetition.
Chessclock timing, tournament adjudication and draw agreement are
outside the mathematical model.

The formal bound includes every decision point, including the
endpoint. A legal move that terminates the game therefore lies outside
the counted live segment. This distinction explains why the
terminal 150th half-move is an endpoint corollary.
