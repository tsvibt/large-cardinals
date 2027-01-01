# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-orbit-cuts.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite certificate for the bounded-output obstruction. Python 3.10+, no packages."""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
from itertools import product, pairwise

if not __debug__:
    raise SystemExit("Run without -O")
# A small table used only to choose fillers. Check every choice directly below.
LOW = {tuple(map(int, t)) for t in (
    "", "0", "01", "012", "0123", "01234", "0124", "013", "0134", "014",
    "02", "024", "03", "04", "1", "12", "124", "13", "14", "2", "23",
    "234", "24", "3", "34", "4")}
W, V, E = Q(21, 4), Q(11, 2), Q(7)
MID = Q(43, 8)
START = (1, 2, 4, Q(41, 8), E)


def proj(p):
    return tuple(x for x in p if x < 5)


def delta(p):
    return next((i for i, x in enumerate(p) if i != x), len(p))


def at(p, i):
    return p[i] if i < len(p) else 5


@cache
def low_choice(a, b):
    return min((c for c in LOW if delta(c) == at(a, delta(b))
                and all(at(c, x) == at(a, at(b, i)) for i, x in enumerate(a))),
               key=lambda c: (-len(c), c))


def fill(r, y):
    if r == [3, 4]:
        return MID
    if r in ([1, 2, 4], [0, 2, 4], [2, 3, 4], [0, 1, 4]):
        return 5 + (y - 5) / 10
    left = max(Q(5), r[-1]) if r else Q(5)
    top = (W if left < W else V if left < V else E) if r and r[-1] >= 4 else E
    return (left + min(y, top)) / 2


@cache
def recipe(p, b):
    """p is the first five values of f, b lists the outputs of g below 5."""
    forced = tuple((p[i], p[j]) for i, j in enumerate(b) if j < len(p))
    low = low_choice(proj(p), b)
    r = []
    for x, y in forced:
        while len(r) < min(x, 5):
            r.append(low[len(r)] if len(r) < len(low) else fill(r, y))
        if x < 5:
            r.append(y)
    return tuple(r), forced


def generate():
    profiles = set(LOW) | {START}
    todo = list(profiles)
    while todo:
        p = todo.pop()
        assert len(p) <= 5 and proj(p) in LOW and all(x < y for x, y in pairwise(p))
        assert all(type(x) is int and 0 <= x < 5 or type(x) is Q and 5 < x <= E
                   for x in p)
        for b in LOW:
            r, _ = recipe(p, b)
            if r not in profiles:
                profiles.add(r)
                todo.append(r)
    return profiles


# A mask is a tuple of (rightmost input, output minus input) pieces.
# Arguments beyond the last piece go to s. The identity ends at s-1.
def value(mask, x):
    return next((x + t for end, t in mask if x <= end), s)


def crit(mask):
    return mask[0][0] + 1 if mask and mask[0][1] == 0 else 0


def band(x):
    return bisect_right(starts, x) - 1


def complete(anchors, c):
    """Greedy integer interpolation. Maintain the band condition above base 2."""
    out = []
    pos, offset = 0, 0
    for x, y in sorted(anchors.items()):
        while pos <= x:
            if pos == x:
                offset = y - x
                end = pos
            else:
                end = x-1
                if c > 2 and pos >= 3:
                    i = band(pos)
                    end = min(end, starts[i+1]-1)
                    if pos > 3 and pos == starts[i]:
                        shift = band(pos-1+offset) - band(pos-1)
                        assert 0 <= i+shift <= 3
                        offset = max(offset, starts[i+shift] - pos)
            if out and out[-1][1] == offset:
                out.pop()
            out.append((end, offset))
            pos = end+1
    return tuple(out)


def verify_mask(m):
    prev, off = -1, -1
    for end, t in m:
        assert end > prev and t > off and end+t < s
        prev, off = end, t
    c = crit(m)
    last = prev
    if c == 2:
        x = value(m, 2)
        if x <= last:
            y = value(m, x)
            assert band(x) < band(y)
            assert last == x or (x == 3 and last == 4 and value(m, 4) == s-1)
            if x >= 4:
                links.add((x, y))
    if c > 2:
        # On a constant-offset piece the difference can decrease only
        # where the input band changes. Also check every piece boundary.
        probes = {3, last, *starts}
        for end, t in m:
            probes.update((end, end+1))
        for t in starts:
            probes.add(t-1)
        shifts = [band(value(m, i))-band(i) for i in sorted(probes) if 3 <= i <= last]
        assert shifts == sorted(shifts), (m, shifts)


def answer(p, b):
    r, pairs = recipe(p, b)
    # Only called for a moving arrow that lands below 5 with visible image.
    d = p[delta(b)]
    anchors = dict(enumerate(map(real, r)))
    for x, y in pairs:
        X, Y = real(x), real(y)
        assert anchors.setdefault(X, Y) == Y
    m = complete(anchors, real(d))
    assert crit(m) == real(d)
    assert all(value(m, real(x)) == real(y) for x, y in pairs)
    assert m[-1][0] == real(pairs[-1][0])
    assert profile(m) == r
    verify_mask(m)
    return m


def profile(m):
    return tuple(reverse[value(m, i)] for i in range(5) if value(m, i) < s)


def run():
    for a, b in product(LOW, repeat=2):
        assert tuple(a[i] for i in b if i < len(a)) in LOW
    j = complete(dict(enumerate(map(real, START))), 0)
    masks = {j}
    assert profile(j) == START and j[-1][0] == 4
    verify_mask(j)
    count = 0
    assert all(tuple(range(i)) in profiles for i in range(6))
    for p, b in product(profiles, LOW):
        i = delta(b)
        if i == len(b) or b[i] >= len(p):
            continue  # Cut at f(delta(g)), including the identity at s.
        m = answer(p, b)
        assert profile(m) in profiles
        masks.add(m)
        count += 1
    assert (4, real(MID)) in links and (real(MID), real(E)) in links
    assert (len(profiles), count, len(masks)) == (587, 6684, 2075)
    print(len(profiles), "profiles,", len(LOW), "right projections,", count, "active cases")
    print(len(masks), "distinct masks before adding cuts")
    print("Exponents of P, w, Q, e:", *(real(x).bit_length()-1 for x in (W, MID, V, E)))
    print("Links at or above 4, as pairs of exponents:",
          sorted((x.bit_length()-1, y.bit_length()-1) for x, y in links))
    seq = [None, j]
    for i in range(2, 11):
        f = seq[-1]
        assert f[-1][0] <= 4
        m = answer(profile(f), proj(START))
        assert m in masks and crit(m) == value(f, crit(j))
        assert all(value(m, value(f, t)) == value(f, value(j, t)) for t in range(5))
        seq.append(m)
    # All left arguments in the next display are short, so these are full squares.
    def lift(f, g):
        assert f[-1][0] <= 4
        h = answer(profile(f), proj(profile(g)))
        assert h in masks and crit(h) == value(f, crit(g))
        for t in range(5):
            assert value(h, value(f, t)) == value(f, value(g, t))
        return h

    R = lift(seq[4], seq[3])
    assert profile(R) == (3, 4, MID, E)
    K, M = lift(R, j), lift(R, seq[3])
    H, I = lift(K, seq[4]), lift(M, seq[4])
    assert (crit(H), value(H, 2), value(H, 4)) == (2, 4, real(MID))
    assert (crit(I), value(I, 2), value(I, real(MID))) == (2, real(MID), s-1)
    assert all(real(MID) not in tuple(map(real, profile(m))) for m in seq[1:7])
    assert seq[7][-1][0] == 3 and profile(seq[7]) == (3, 4, MID, V)
    assert R[-1][0] == 3
    assert value(j, 3) == 2**22 and value(seq[2], 3) == 2**50
    assert (real(W), real(MID), real(V), s-1) == (2**73, 2**74, 2**193, 2**206)
    assert real(W) < real(MID) < real(V)
    assert value(R, 2) == value(seq[8], 4) == real(MID)
    assert value(seq[7], 1) == 4 and value(seq[10], 4) == s
    print("Verified the ten rows, the two abutting links, T = w, and j10(4) = s.")
    # A concrete pair that has no full answer even among all masks.
    X = lift(seq[2], seq[3])
    y, z = value(X, 1), value(X, 2)
    assert y == 2**16 and 4 < y < z == value(seq[2], 3) < real(MID)
    assert value(I, z) < s
    assert value(I, z) - value(I, y) == z - y < value(I, 2) - value(I, 1)
    print("No full answer to (I, X). Exponents of y and z:", y.bit_length()-1, z.bit_length()-1)
    # Concrete check of the relabeling formula at the marked points.
    w = real(MID)
    assert value(I, z) > value(I, y) > w
    for n, count in [(4, 3), (1000, 9), (10**25, 101)]:
        stride = n + 2 + 2 * count

        def phi(t, i):
            if i <= 4:
                return i
            if i == s:
                return phi(t, s-1) + 1
            return 4 + (i-4)*stride + 2*count*max(0, i-w) + t*(i == w)

        cuts = {phi(t, w) for t in range(count)}
        T = phi(count//2, value(seq[8], 4))
        assert len(cuts) == count and min(cuts) < T < max(cuts)
        for t in range(count):
            assert phi(t, 5) > n
            assert phi(t, value(I, z)) - phi(t, value(I, y)) < phi(t, w) - 1
            for x in (3, 4, 5, w-1, w, w+1):
                assert 0 < phi(t, x)-phi(t, x-1) <= phi(t, x+1)-phi(t, x)
    print("Checked sample relabelings with 3, 9 and 101 cuts.")



if __name__ == "__main__":
    profiles = generate()
    upper = sorted({x for p in profiles for x in p if x > 4} | {W,V,E})
    lookup = {x: 1 << (i+4) for i, x in enumerate(upper)}
    lookup.update({x:x for x in range(5)})
    real = lookup.__getitem__
    reverse = {v:k for k,v in lookup.items()}
    s = real(E)+1
    starts = (3, 4, real(W), real(V), s)
    links = set()
    run()
