"""A short program for 2,247 consecutive missed wins. Python is a replay
control. The common checked attack and optimality live in Lean."""
from itertools import cycle,islice
from collections import Counter
import chess as c

OPEN='d4 d5 Bd2 Bd7 Bb4 Bb5 Bc5 Bc4 Bb6 Bb3 a4 a5 Nc3 Nc6 Ba7 Ba2 e3 e6 Bb5 Bb4 Ba6 Ba3 b3 b6 Bb7 Bb2 Bc8 Bc1 Nce2 Nce7 Ng3 Ng6 c4 c5 Ke2 Ke7 Kd3 Kd6 Kc3 Kc6 Bb8 Bb1 Ra3 Ra6 Qc2 Qc7 Nf3 Nf6 Rd1 Rd8 Rd3 Rd6 Ng1 Ng8 Nh3 Nh6 b4 b5 Qb3 Qb6'
SWITCH='d4 d5 Bd2 Bd7 Bb4 Bb5 Bc5 Bc4 Bb6 Bb3 a4 a5 Nc3 Nc6 Ba7 Ba2 e4 e5 Bb5 Bb4 Ba6 Ba3 b4 b5 Bb7 Bb2 Bc8 Bc1 g4 g5 Nce2 Nce7 Ng3 Ng6 c4 c5 Ke2 Ke7 Kd3 Kd6 Kc3 Kc6 Bb8 Bb1 Ra3 Ra6 Qb3 Qb6 f4 f5 Nf3 Nf6 Rd1 Rd8 Rd3 Rd6 Ng1 Ng8 h3 h6 h4 h5'
TWIN='d4 d5 Bd2 Bd7 Bb4 Bb5 Bc5 Bc4 Bb6 Bb3 a4 a5 Nc3 Nc6 Ba7 Ba2 e4 e5 Bb5 Bb4 Ba6 Ba3 b4 b5 Bb7 Bb2 Bc8 Bc1 g4 g5 Nce2 Nce7 Ng3 Ng6 c4 c5 Ke2 Ke7 Kd3 Kd6 Kc3 Kc6 Bb8 Bb1 Ra3 Ra6 Qb3 Qb6 f4 f5 Nf3 Nf6 Rd1 Rd8 Rd3 Rd6 Ng1 Ng8 h3 h5 h4'
PUSH=['f6','f5','f4','f3','h6','h5','h4','h3','g6','g5','g4','g3','e5','e4']
FRONT='a4b5 c4b5 b4c5 b3a4'.split()
BACK='a5b4 c5b4 b5c4 b6a5'.split()
def periodic(prefix,loop,n):
    return prefix+list(islice(cycle(loop),n+1-len(prefix)))
def product(lane1,lane2,seq):
    return [frozenset((lane1[i],lane2[j])) for i,j in seq]
def plans():
    # Enter the perimeter from the centre, match the six-cycle on the other bank.
    a=product('g1 h3 g5'.split(),'h1 g3 h5'.split(),
        periodic([(1,1)],[(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1),(0,0)],299))
    b=product('h4 g6 h8'.split(),'g4 h6 g8'.split(),
        periodic([],[(1,1),(1,2),(0,2),(0,1),(0,0),(1,0)],295))
    # Start with one chord and one crossing to align the next two gates.
    d=product('g5 f7'.split(),'f1 g3 f5'.split(),
        periodic([(0,1)],[(1,1),(1,0),(0,0),(0,1),(0,2),(1,2)],300))
    e=product('f4 g6 f8'.split(),'g4 f6 g8'.split(),
        periodic([(1,2),(1,1)],[(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1),(0,0)],296))
    # Now two knights of one colour share a five-square zigzag.
    left='h4 f5 h6 f7 h8'.split()
    right='f4 h5 f6 h7 f8'.split()
    f=product(left,left,periodic([],[(1,3),(1,2),(0,2),(0,3),(0,4),(1,4),(2,4),(2,3)],525))
    g=product(right,right,periodic([],[(0,2),(0,3),(0,4),(1,4),(1,3),(1,2)],518))
    return [(a,b,4),(d,e,4),(f,g,7)]

def shifts(seq):
    for a,b in zip(seq,seq[1:]):
        x,=a-b;y,=b-a
        yield x+y

def turns():
    i=0
    for a,b,n in plans():
        w=list(shifts(a));k=list(shifts(b))
        for j in range(n):
            limit=74 if i==0 else 75
            for t in range(limit):
                yield w.pop(0)
                if t+1<limit:yield k.pop(0)
            if i<14:yield PUSH[i]
            i+=1
        assert not w and not k

def script(b,xs,side):
    if b.is_checkmate():return b.turn!=side
    if not xs or b.is_stalemate():return False
    if b.turn==side:
        m=c.Move.from_uci(xs[0])
        if m not in b.legal_moves:return False
        b.push(m);ok=script(b,xs[1:],side);b.pop()
        return ok
    for m in b.legal_moves:
        b.push(m);ok=script(b,xs,side);b.pop()
        if not ok:return False
    return True

def main():
    b=c.Board()
    for s in OPEN.split():
        assert not b.is_game_over()
        b.push_san(s)
    print('start',b.fen())
    repeats=Counter()
    for n,x in enumerate(turns()):
        assert c.popcount(b.occupied)==32 and not b.is_check()
        key=b.board_fen(),b.turn
        repeats[key]+=1
        assert repeats[key]<5 and b.halfmove_clock<150,(n,x,b.fen(),repeats[key])
        assert script(b,FRONT if b.turn else BACK,b.turn)
        m=b.parse_san(x)
        assert not b.is_capture(m)
        if b.is_zeroing(m):
            print(n+1,x,b.halfmove_clock,max(repeats.values()))
        b.push(m)
    assert n+1==2247 and b.halfmove_clock==149
    repeats[b.board_fen(),b.turn]+=1
    assert max(repeats.values())<=4
    assert script(b,FRONT if b.turn else BACK,b.turn)
    assert not b.is_game_over()
    print(n+1,b.fen(),len(repeats),Counter(repeats.values()))
    print([b.san(m) for m in b.legal_moves if not b.is_zeroing(m)])

if __name__=='__main__':main()
