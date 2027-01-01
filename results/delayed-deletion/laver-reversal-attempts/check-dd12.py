# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-dd12.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Verify a 12-position counterexample to the DD enlargement conjecture.

No external packages, files or SAT solver. A mask is the tuple of positions
it keeps. Position 0 comes first. Run with Python 3.9 or later.
"""
from functools import lru_cache
from itertools import product

S = 12
FULL = tuple(range(S))
H = (1, 2, 4, 11)
X = (4,5,6,8,10,11)

def require(condition):
    if not condition:
        raise AssertionError("certificate failed")

def compose(a, b):
    # Keep a, then b.
    return tuple(a[j] for j in b if j < len(a))

@lru_cache(None)
def answer(a, b):
    if (a,b)==((0,1,4),(0,2)): return (0,4,10)
    if (a,b)==((0,4,10),(1,2)):
        return X
    targets = compose(a, b)
    p = next((i for i in a if i not in targets), S)
    kept = list(range(p))
    # For each required output, force c[a[i]] = targets[i]. Fill unforced
    # earlier ranks with the smallest legal numbers. Stop at the last rank.
    for index, value in zip(a, targets):
        if index < p:
            continue
        start = max(p+1, kept[-1]+1 if kept else 0)
        kept.extend(range(start, start+index-len(kept)))
        kept.append(value)
    return tuple(kept)

def generate():
    board = {H}
    sizes = [1]
    while True:
        new = {answer(a, b) for a,b in product(board, repeat=2)} - board
        if not new:
            break
        for row in new:
            require(tuple(sorted(set(row))) == row)
            require(all(0 <= i < S for i in row))
        board.update(new)
        sizes.append(len(board))
    require(X in board)
    print("Successive board sizes:", sizes)
    return board

def verify(board):
    # Check the actual deletion equations independently of the construction.
    def run(items, mask):
        return tuple(x for rank,x in enumerate(items) if rank in mask)
    for a,b in product(board, repeat=2):
        c = answer(a,b)
        require(c in board)
        left = run(run(FULL,a), b)
        right = run(run(FULL,c), a)
        require(left == right)
        require(min(set(FULL)-set(c), default=S) == min(set(a)-set(left), default=S))
    print("Verified all",len(board)**2,"ordered pairs, including the first loss.")

def level_nine():
    n = 512
    rows = [[0]*(n+1) for i in range(n+1)]
    rows[n][1:] = range(1,n+1)
    for i in range(n-1,0,-1):
        rows[i][1] = i+1
        for j in range(1,n):
            r = rows[i][j]
            require(r > i)
            rows[i][j+1] = rows[r][i+1]
    for i, expected in [(1,[1,2,4,8]), (12,[0,1,4,5]),
                        (16,[0,1,2,3,5,6]), (48,[0,1,2,3,6,7]),
                        (112,[0,1,2,3,7,8])]:
        xs = [rows[i][1<<q] for q in range(len(expected))]
        vs = [(x & -x).bit_length()-1 for x in xs]
        require(vs == expected)
        print("Row", i, vs)

if __name__ == "__main__":
    board = generate()
    require(len(board)==220)
    verify(board)
    require({min(set(FULL)-set(m),default=S) for m in board}==set(range(S+1)))
    level_nine()
    for bits in range(1<<S):
        c = tuple(i for i in FULL if bits>>i & 1)
        require(len(c) <= X[3] or (c[X[2]],c[X[3]]) != (X[4],X[5]))
    print("No answer can send ranks 6 and 8 to 10 and 11.")
