# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/orbit_split.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Symbolic verification of the split, plus a separate finite counterexample.

Run with Python 3.10+ and assertions enabled. No dependencies.
The symbolic part checks the local construction, not the general induction.
"""

from dataclasses import dataclass
from itertools import product

# Every named point is below saturation. Their actual distances are unknown.
points = list("abcde")


@dataclass
class PartialMap:
    critical: str
    images: dict[str, str]

    def value(self, p):
        if points.index(p) < points.index(self.critical):
            return p
        return self.images.get(p)

    def check(self):
        known = []
        for p in points:
            y = self.value(p)
            if y is None:
                continue
            assert y in points
            if p in self.images:
                assert self.images[p] == y
            known.append(points.index(y))
            if points.index(p) >= points.index(self.critical):
                assert points.index(y) > points.index(p)
        assert all(u < v for u, v in zip(known, known[1:]))

    def name_image(self, x, name, lo, hi):
        # Strict increase puts the image inside the indicated open gap.
        # Adjacent *names* may have arbitrarily many points between them.
        assert name not in points and self.value(x) is None
        assert points.index(hi) == points.index(lo) + 1
        assert any(self.value(i) == lo for i in points[:points.index(x)])
        assert any(self.value(i) == hi for i in points[1 + points.index(x):])
        points.insert(points.index(hi), name)
        self.images[x] = name
        self.check()

    def path(self, seq):
        assert self.critical == seq[0]
        assert all(self.value(x) == y for x, y in zip(seq, seq[1:]))


def lift(f, g):
    # h(f(x)) = f(g(x)), c(h) = f(c(g)).
    f.check()
    g.check()
    critical = f.value(g.critical)
    assert critical is not None
    images = {}
    for x in points:
        y, z = f.value(x), g.value(x)
        if y is not None and z is not None and f.value(z) is not None:
            images[y] = f.value(z)
    h = PartialMap(critical, images)
    h.check()
    return h


def split_certificate():
    points[:] = "abcde"
    j = PartialMap("a", dict(a="b", b="c", c="d"))
    r = PartialMap("b", dict(b="c", c="d", d="e"))
    g = lift(r, j)
    g.path("acde")
    g.name_image("b", "v", "c", "d")
    q = lift(g, j)
    q.path("cvde")
    R = lift(q, g)
    R.path("ave")
    assert R.value("b") == "d"
    R.name_image("c", "w", "d", "e")
    K, M = lift(R, j), lift(R, g)
    K.path("vdw")
    M.path("vw")
    assert M.value("d") == "e"
    H, I = lift(K, q), lift(M, q)
    H.path("cdw")
    I.path("cwe")
    lift(H, j).path("abdw")
    assert "".join(points) == "abcvdwe"
    # Name the intermediate point in the copy of the first two links.
    I.name_image("d", "z", "w", "e")
    lift(I, j).path("abwz")
    lift(I, lift(H, j)).path("abze")
    print("Split verified; four links with prefix (a,b) and ends c,d,w,z,e.")


def exponent_certificate():
    m = 0
    for _ in range(4):
        m += 2**m
    assert m == 2059
    print("Last two doublings give 2^(2^2059).")


def finite_example():
    # A list is encoded by the positions of its set bits, least first.
    s = 8
    family = [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 18, 19, 20, 31, 51,
              63, 64, 65, 66, 67, 68, 69, 70, 79, 80, 84, 115, 127, 198, 255]
    rows = {m: tuple(i for i in range(s) if m >> i & 1)
            + (s,) * (s + 1 - m.bit_count()) for m in family}
    c = {m: next((i for i in range(s) if i != f[i]), s)
         for m, f in rows.items()}
    for a, b in product(family, repeat=2):
        f, g = rows[a], rows[b]
        assert any(c[h] == f[c[b]] and
                   all(rows[h][f[i]] == f[g[i]] for i in range(s+1))
                   for h in family)
    assert rows[198][:5] == (1, 2, 6, 7, 8)
    # Classical row 1 computed by the finite table recurrence, zero last.
    n = 1 << s
    table = [list(range(n))] + [[0] * n for _ in range(n-1)]
    for a in reversed(range(1, n)):
        for b in range(n-1):
            table[a][b+1] = table[table[a][b]][(a+1) % n]
    def J(i):
        x = table[1][(1 << i) % n]
        return (x & -x).bit_length()-1 if x else s
    assert [J(i) for i in range(5)] == [1, 2, 4, 8, 8]
    assert rows[198][3] < J(3)
    print("All 961 squares checked. Pointwise comparison fails at input 3.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    split_certificate()
    exponent_certificate()
    finite_example()
