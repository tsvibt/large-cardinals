# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/verify-dd16.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Verify a 16-position counterexample to the DD enlargement conjecture.

No external packages, files or SAT solver. A mask is the tuple of positions
it keeps. Position 0 comes first. Run with Python 3.9 or later.
"""
from functools import lru_cache
from itertools import product

S = 16
FULL = tuple(range(S))
H = (1, 2, 4, 8)
X = (8, 9, 10, 12, 14, 15)

def require(condition):
    if not condition:
        raise AssertionError("certificate failed")

def compose(a, b):
    # Keep a, then b.
    return tuple(a[j] for j in b if j < len(a))

@lru_cache(None)
def answer(a, b):
    if (a, b) == ((0, 8), (1,)):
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
    require(sizes == [1,2,4,11,30,64,117,155,365,413,459,469])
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

def table9():
    N = 512
    # Index zero in each row represents the argument N. Row N is the identity.
    rows = [[0]*(N+1) for _ in range(N+1)]
    rows[N][1:] = range(1,N+1)
    for i in range(N-1,0,-1):
        rows[i][1] = i+1
        for j in range(1,N):
            t = rows[i][j]
            require(t > i)
            rows[i][j+1] = rows[t][i+1]
    for i,expected in [(1,[2,12,240,256]),(12,[13,14,464,480])]:
        values = [rows[i][j] for j in (1,2,4,8)]
        require(values == expected)
        print("Row",i,"at inputs 1,2,4,8:",values,
              "valuations:",[(v & -v).bit_length()-1 for v in values])

def obstruction():
    require(H == (1,2,4,8))
    # The proof in the note forces b(2)=4 and b(3)=5 in any labeling.
    require(X[3]-X[2] > X[5]-X[4])
    for m in range(1<<S):
        c = tuple(i for i in FULL if (m>>i)&1)
        require(len(c) <= X[3] or (c[X[2]],c[X[3]]) != (X[4],X[5]))
    print("No 16-bit answer can send ranks 10 and 12 to 14 and 15.")

if __name__ == "__main__":
    board = generate()
    verify(board)
    table9()
    obstruction()
