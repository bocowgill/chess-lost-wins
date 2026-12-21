#!/usr/bin/env python3
"""Decode the actual Lean circuits, replay the PGN, and check every attack."""
from collections import Counter
from pathlib import Path
import re
import chess as c
import chess.pgn
from marathon import turns, FRONT, BACK, OPEN

ROOT = Path(__file__).resolve().parents[1]
MODULES = ROOT / "ChessPerfectPlay/Chess5154"
assert __debug__


def uci(src, dst):
    return c.square_name(int(src)) + c.square_name(int(dst))


def parse_ops(text, kind):
    ops = re.findall(rf"{kind} (\d+) (\d+)", text)
    return [uci(src, dst) for src, dst in ops]


program = (MODULES / "WingProgram.lean").read_text()
circuits = {}
for name, entry, period in re.findall(r"^def ([wb]\d) : Circuit := ⟨\[(.*?)\],\s*\[(.*?)\]⟩", program, re.M | re.S):
    circuits[name] = (parse_ops(entry, "leap"), parse_ops(period, "leap"))
assert len(circuits) == 6


def at_step(name, i):
    entry, period = circuits[name]
    return entry[i] if i < len(entry) else period[(i-len(entry)) % len(period)]


decoded = []
resets=[]
for name, white, black, wi, bi, size, extra in re.findall(
    r"^def (chunk\d+) := zipMoves (w\d) (b\d) (\d+) (\d+) (\d+)(.*)$", program, re.M
):
    assert name == f"chunk{len(resets)}"
    moves = [at_step(white if t % 2 == 0 else black, (int(wi) if t % 2 == 0 else int(bi)) + t//2)
             for t in range(int(size))]
    decoded.extend(moves)
    if extra:
        push, = parse_ops(extra, "push")
        decoded.append(push)
        resets.append((len(decoded), push))
assert len(decoded) == 2247 and len(resets) == 14
assert len(circuits["w0"][0]) + len(circuits["b0"][0]) + len(circuits["w1"][0]) + len(circuits["b1"][0]) == 4
assert sum(len(period) for entry, period in circuits.values()) == 42

with (ROOT / "examples/marathon.pgn").open() as file:
    pgn = chess.pgn.read_game(file)
    assert pgn is not None and not pgn.errors and chess.pgn.read_game(file) is None
moves = list(pgn.mainline_moves())
assert len(moves) == 60 + 2247 + 1
assert [m.uci() for m in moves[60:-1]] == decoded

opening_text = (MODULES / "WingFresh.lean").read_text().split("def march : List Ply := ",1)[1].split("\ndef here",1)[0]
opening = [c.square_name(c.square(int(f), int(r))) + c.square_name(c.square(int(g), int(t)))
           for f,r,g,t in re.findall(r"move (\d+) (\d+) (\d+) (\d+)", opening_text)]
assert len(opening) == 60 and [m.uci() for m in moves[:60]] == opening
board = c.Board()
for expected, san in zip(moves[:60], OPEN.split()):
    assert board.parse_san(san) == expected
    assert board.is_valid() and not board.is_game_over(claim_draw=False) and expected in board.legal_moves
    board.push(expected)
assert board.fen() == "1BB5/5ppp/rqkrp1nn/pppp4/PPPP4/RQKRP1NN/5PPP/1bb5 w - - 2 31"
print("PASS exact 60-ply opening and starting FEN:", board.fen())
assert board.halfmove_clock == 2

stats = Counter()


def check_attack(b, plan, side, first=False):
    stats["attack_nodes"] += 1
    if b.is_checkmate():
        assert b.turn != side
        stats["checkmates"] += 1
        return
    assert not b.is_game_over(claim_draw=False)
    assert first or b.halfmove_clock < 100
    if b.turn == side:
        assert plan
        m = c.Move.from_uci(plan[0])
        assert m in b.legal_moves
        if first:
            assert b.is_capture(m)
        b.push(m)
        if first:
            assert b.halfmove_clock == 0
        check_attack(b, plan[1:], side)
        b.pop()
    else:
        assert not b.can_claim_draw(), "opponent claim interrupts attack"
        replies = list(b.legal_moves)
        assert replies
        stats["opponent_replies"] += len(replies)
        for m in replies:
            b.push(m)
            check_attack(b, plan, side)
            b.pop()


projection_counts = Counter()
reset_hits=[]
for i in range(2248):
    assert board.is_valid() and not board.is_game_over(claim_draw=False)
    assert c.popcount(board.occupied_co[c.WHITE]) == 16 and c.popcount(board.occupied_co[c.BLACK]) == 16
    assert board.halfmove_clock < 150
    projection_counts[board.board_fen(),board.turn] += 1
    assert projection_counts[board.board_fen(),board.turn] < 5
    plan = FRONT if board.turn else BACK
    check_attack(board, plan, board.turn, True)
    if i == 2247:
        break
    m = moves[i+60]
    assert m in board.legal_moves and not board.is_capture(m)
    if board.is_zeroing(m):
        assert board.halfmove_clock == 149
        reset_hits.append((i+1,m.uci()))
    board.push(m)
assert reset_hits == resets and board.halfmove_clock == 149 and board.turn == c.BLACK
assert 2 + 2247 < 150 * (14+1) == 2250
assert len(reset_hits) == 14
assert board.can_claim_draw()
assert moves[-1].uci() == "f4e2"
assert c.Move.from_uci("f8h7") in board.legal_moves
draw = board.copy()
draw.push(c.Move.from_uci("f8h7"))
assert draw.halfmove_clock == 150 and draw.outcome(claim_draw=False).termination == c.Termination.SEVENTYFIVE_MOVES
board.push(moves[-1])
assert board.halfmove_clock == 150 and board.is_checkmate()
assert board.outcome(claim_draw=False).winner == c.BLACK
print("PASS all 2247 legal full-army live plies; 2248 winning four-instruction attacks")
print("Reset schedule:", reset_hits)
print("Maximum projected repetitions:", max(projection_counts.values()))
print("Attack verification counts:", dict(stats))
print("PASS final clock 149, claim available, Ne2# and Nh7 draw on clock 150")
