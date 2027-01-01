#!/usr/bin/env python3
"""A system of level maps for F(5) with exactly 66 ordinary levels.

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the
direction of Tsvi Benson-Tilsen. Companion of f-five-marks.md. Not peer reviewed.

A map f on the levels 0..65 is stored as 67 bytes; the value 66 is infinity.
Section 2 of the note defines "level map", "transport" and "level system".
The script starts from ten maps, one for each triple of the marks 0,1,2,4,65,
closes them under a rule star(x, y), and checks, for every pair, the two facts
that the note uses: the result is a level map, and it satisfies transport.
A result that is a clip of a stored map is not stored again (Lemma 2).
Standard library only. Usage: python3 f-five-marks-levels.py
"""
import time
from itertools import combinations

N = 66
INF = N
P = N - 1
IDENT = bytes(range(N + 1))
PAD = bytes(range(N + 1, 256))      # bytes.translate wants 256 entries


def level(f):
    """Least level moved by f (INF for the identity)."""
    for i in range(N):
        if f[i] != i:
            return i
    return INF


def is_level_map(f):
    """Conditions (L1) to (L3) of the note."""
    d = level(f)
    if d == INF or len(f) != N + 1 or f[INF] != INF:
        return False
    if any(f[i] <= i for i in range(d, N)):
        return False
    if any(f[i] >= f[i + 1] and f[i] != INF for i in range(N)):
        return False
    if any(f[i] == INF != f[i + 1] for i in range(N)):
        return False
    return f[f[f[d]]] == INF


def make(d, values):
    return bytes(list(range(d)) + values + [INF] * (N + 1 - d - len(values)))


def clips(f):
    """All maps clip_v(f) with level(f) < v, f itself included."""
    d, out = level(f), set()
    for v in range(d + 1, N + 1):
        out.add(bytes(a if a < v else INF for a in f))
    return out


def fill(z, j, lz):
    """Value of a new map at a level j that transport does not decide."""
    if lz == 0:
        return z[j - 1] + 1
    b = 0                       # longest binary prefix of j below lz
    q = 64
    while q:
        if j & q:
            if b + q >= lz:
                break
            b += q
        q //= 2
    r = j - b
    h = 1 << (r.bit_length() - 1)
    if r > h:
        v = z[b + h] + z[b + r - h] - b
    else:
        v = 2 * z[b + h // 2] - b if h > 1 else 0
    return min(INF, max(v, z[j - 1] + 1, j + 1))


def star(x, comp, lz):
    """A map z of level lz with z(x(i)) = comp(i), where comp = x after y."""
    z = [INF] * (N + 1)
    z[:lz] = range(lz)
    last = -1
    for i in range(N):
        c, d = x[i], comp[i]
        if c == INF or d == INF:
            break
        for j in range(max(last + 1, lz), c):
            z[j] = fill(z, j, lz)
        z[c] = d
        last = c
    return bytes(z)


GENERATORS = {
    (0, 1, 2): make(0, [1, 2]),
    (0, 1, 4): make(0, [1, 4, 16, 64]),
    (0, 1, P): make(0, [1, P]),
    (0, 2, 4): make(0, [2, 3, 4, 5]),
    (0, 2, P): make(0, [2, 3, P]),
    (0, 4, P): make(0, [4, 5, 6, 7, P]),
    (1, 2, 4): make(1, [2, 4, 6]),
    (1, 2, P): make(1, [2, P]),
    (1, 4, P): make(1, [4, 8, 12, P]),
    (2, 4, P): make(2, [4, 5, P]),
}


def check_f5():
    marks = (0, 1, 2, 4, P)
    for t in combinations(marks, 3):
        f = GENERATORS[t]
        assert is_level_map(f) and level(f) == t[0]
        assert f[t[0]] == t[1] and f[t[1]] == t[2]
    for a, b, c, d in combinations(marks, 4):
        assert all(GENERATORS[a, b, c][i] < d for i in range(c))


def main():
    t0 = time.time()
    check_f5()
    print("ten generators: rule 1 and rule 2 hold for the marks 0,1,2,4,65")
    rows, known = [], set()
    by_level = [[] for _ in range(N)]

    def add(f):
        if f not in known:
            known.update(clips(f))
            rows.append(f)
            by_level[level(f)].append(f)

    for f in GENERATORS.values():
        add(f)
    seen = []                   # for each row: how far each level list was used
    done, results, sweep = False, 0, 0
    while not done:
        done, sweep = True, sweep + 1
        k = 0
        while k < len(rows):
            x = rows[k]
            table = x + PAD
            if k == len(seen):
                seen.append([0] * N)
            s = seen[k]
            for d in range(N):
                lz = x[d]
                if lz == INF:
                    break
                new = by_level[d][s[d]:]
                if not new:
                    continue
                done = False
                s[d] += len(new)
                # y.translate(table) is the map "x after y"
                for comp in {y.translate(table) for y in new}:
                    z = star(x, comp, lz)
                    results += 1
                    assert x.translate(z + PAD) == comp, "transport fails"
                    assert z[:lz] == IDENT[:lz] and z[lz] != lz, "wrong level"
                    if z not in known:  # known maps were checked before
                        assert is_level_map(z), "no level map"
                        add(z)
            k += 1
        print("sweep %d: %d stored maps, %d with clips, %d results checked"
              % (sweep, len(rows), len(known), results), flush=True)
    print("closed: every pair has a product that satisfies transport")
    for f in rows:
        assert clips(f) <= known
    big = [f for f in known if level(f) == 4 and f[4] >= 16 and f[f[4]] != INF]
    print("maps D of level 4 with D(4) >= 16 and D(D(4)) finite:", len(big))
    shown = max(f[4] for f in known if level(f) == 4 and f[f[4]] != INF)
    print("largest D(4) for D of level 4 with D(D(4)) finite:", shown)
    print("seconds: %.0f" % (time.time() - t0))


if __name__ == "__main__":
    main()
