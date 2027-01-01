# Provenance. Imported 2026-12-31. Source: local working notes of the Codex sessions, file arrows/check_arrows.py.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for the overlap and padding arguments. Use python3 -B."""
from itertools import product, combinations


def is_submap(d, f):
    return all(f[i] == v for i, v in d)


def check_search():
    universe = list(product(range(2), repeat=3))
    pieces = [tuple(zip(dom, vals)) for dom in combinations(range(3), 2)
              for vals in product(range(2), repeat=2)]
    counts = [[is_submap(p, f) for f in universe] for p in pieces]
    covers, calls = 0, 0
    for mask in range(1, 1 << len(pieces)):
        indices = [i for i in range(len(pieces)) if mask >> i & 1]
        mult = [sum(counts[i][j] for i in indices) for j in range(8)]
        if min(mult) == 0:
            continue
        covers += 1
        for f in universe:
            known = set()
            for width in [2, 1, 0]:
                reduced = [{i for i, _ in pieces[j]} - known for j in indices
                           if all(f[i] == v for i, v in pieces[j] if i in known)]
                assert reduced and max(map(len, reduced)) <= width
                if set() in reduced:
                    break
                add, batch = set(), 0
                for dom in reduced:
                    if not dom & add:
                        add |= dom
                        batch += 1
                assert batch <= max(mult) and len(add) <= width * batch
                known |= add
            else:
                raise AssertionError()
            calls += 1
    print("binary covers", covers, "full adaptive branches", calls)


def check_descents():
    cases = 0
    for k in range(4, 8):
        for n in range(k+1, k+12):
            for bits in product([0,1], repeat=n-k):
                seq = (1,) + bits + (0,)
                desc = [k+i for i in range(n-k+1) if seq[i] and not seq[i+1]]
                assert 1 <= len(desc) <= (n-k+2)//2
                for h in range(k+1, n+1):
                    for i in desc:
                        # left or right test cannot meet its required stop.
                        assert (i > k and i >= h) or (i < n and i+1 <= h)
                cases += 1
    print("sentinel strings", cases)


def check_padding():
    count = 0
    # Most significant bit means column position 1.
    n, k, s = 8, 4, 6
    prefix = lambda x,h: x >> (n-h) << (n-h)
    for d in range(1,n+1):
        for fixed in [True, False]:
            if d != k and not fixed:
                continue
            b = (1 << (n-d))-1
            lo = b if fixed else b+1
            new_lo = lo if fixed else 1 << (n-s)
            for h in range(s+1,n+1):
                for t in range(lo,1<<n):
                    for value in range(new_lo, 1<<n):
                        th, vh = prefix(t,h), prefix(value,h)
                        stop = value == th and prefix(th,h-1)==th
                        advance = vh >= th and vh.bit_count() > s
                        if not (stop or advance):
                            continue
                        assert value >= lo
                        if vh == prefix(b,h):
                            assert fixed and th == vh
                        count += 1
    print("successful output tests",count)


if __name__ == '__main__':
    check_search()
    check_descents()
    check_padding()
