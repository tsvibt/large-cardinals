# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-8/uniform.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Build the normalized lift from the full previous stage and check small iterates."""
from pathlib import Path
import sys
import json

here = Path(__file__).resolve().parent
previous = here.parent / "2026-12-26-huge-elementary-7"
sys.path.insert(0, str(previous))
from check import verify
from prefix import labels


def lift(T, seeds):
    N = T.top
    E = sorted(labels(T), key=lambda x: (x != 0, repr(x)))
    ids = {x: i for i, x in enumerate(E)}
    d = [T.d(x) for x in E]
    K = [ids[T.K(i)] for i in range(N+2)]
    S = set(range(len(E)))

    def product(i, j):
        return ids[T.mul(E[i], E[j])]

    def row(i):
        return [product(i, j) for j in range(len(E))]

    table = [[d[product(x, c)] for c in K] for x in range(len(E))]
    z = []
    for k in range(N):
        j, = [x for x in S if d[x] == k and table[x][k] == N]
        z.append(j)
    P = [row(j) for j in z] + [list(range(len(E)))]
    B = [set(p) for p in P]
    pre = [{y: x for x, y in enumerate(p)} for p in P]
    for k in range(N+1):
        assert B[k] == {0, K[N]} | {x for x in S if d[x]<k and product(K[N], x) == product(K[k], x)}
        if k:
            assert B[k-1] <= B[k]
        for x in S:
            if table[x][k] == N:
                rx = row(x)
                assert all(rx[y] == rx[pre[k][P[k][y]]] for y in S)
                T.mul.cache_clear()

    def tight(x):
        return table[x][table[x][d[x]]] >= N

    omit = set(K) | set(z)
    new = [[]] + [sorted(x for x in B[i] - B[i-1] - omit if tight(x))
                  for i in range(1, N+1)]
    number = [{x: f for f,x in enumerate(group)} for group in new]

    def label(i, x):
        assert x in B[i] and tight(x)
        if x in K:
            return ['K', i if x == K[N] else d[x]]
        if x in z:
            return ['S',d[x]]
        if x in number[i]:
            return number[i][x]
        return ['E',i-1,label(i-1,x)]

    def record(i, x):
        a = d[x]
        t = sum(v < N for v in table[x])
        j = table[x][t-1]
        q = product(K[N],x)
        assert 0 <= a < t < i and t-1 <= j < i
        if number[i][x] % 256 == 0:
            T.mul.cache_clear()
        return dict(a=a, t=t, j=j, top=table[x][t] == N,
                    m=label(j, P[j][x]), b=label(i-1, P[i-1][x]),
                    q=number[i][q],
                    images=[label(i, product(x,pre[t][g])) for g in new[t]])

    out = []
    for seed in seeds:
        c = T.triple(seed)[2]
        out.append([c, label(c, P[c][ids[seed]])])
    return dict(stages=[[record(i,x) for x in group] for i,group in enumerate(new)],
                seeds=out)


def restrict(cert):
    """Close the seed descriptors under the references actually needed."""
    old = cert["stages"]
    keep = [set() for _ in old]

    def add(i, x):
        if type(x) is int:
            keep[i].add(x)
        elif x[0] == "E":
            add(x[1], x[2])
        else:
            assert x[0] in ("S", "K")

    for i, x in cert["seeds"]:
        add(i, x)
    while True:
        before = sum(map(len, keep))
        for i, group in enumerate(keep):
            for f in list(group):
                a = old[i][f]
                add(i, a["q"])
                add(i-1, a["b"])
                add(a["j"], a["m"])
                for g in keep[a["t"]]:
                    add(i, a["images"][g])
        if sum(map(len, keep)) == before:
            break
    ids = [{v: k for k, v in enumerate(sorted(group))} for group in keep]

    def new(i, x):
        if type(x) is int:
            return ids[i][x]
        if x[0] == "E":
            return ["E", x[1], new(x[1], x[2])]
        return x

    def record(i, a):
        return dict(a, q=new(i, a["q"]), b=new(i-1, a["b"]),
                    m=new(a["j"], a["m"]),
                    images=[new(i, a["images"][g]) for g in ids[a["t"]]])

    return dict(stages=[[record(i, old[i][f]) for f in group]
                        for i, group in enumerate(ids)],
                seeds=[[i, new(i, x)] for i, x in cert["seeds"]])


def compare(c, d):
    """Recover a permutation from the seeds, then check all records."""
    a, b = c["stages"], d["stages"]
    assert list(map(len, a)) == list(map(len, b))
    m = [{} for _ in a]

    def unpack(stages, i, x):
        # Inclusion and stretch coincide on an already clipped virtual row.
        inclusion = False
        while isinstance(x, list) and x[0] in ("I", "E"):
            if x[0] == "I":
                inclusion = True
                i, x = i-1, x[1]
            else:
                i, x = x[1], x[2]
        if inclusion:
            assert type(x) is int and stages[i][x]["q"] == x
        return i, x

    def pair(i, x, y):
        j, x = unpack(a, i, x)
        k, y = unpack(b, i, y)
        assert j == k
        if type(x) is int and type(y) is int:
            assert m[j].setdefault(x, y) == y
        else:
            assert x == y

    for (i, x), (j, y) in zip(c["seeds"], d["seeds"], strict=True):
        assert i == j
        pair(i, x, y)
    while True:
        before = sum(map(len, m))
        for i, group in enumerate(m):
            for f, g in list(group.items()):
                x, y = a[i][f], b[i][g]
                for key in ("a", "t", "j", "top"):
                    assert x[key] == y[key]
                pair(i, x["q"], y["q"])
                pair(i-1, x["b"], y["b"])
                pair(x["j"], x["m"], y["m"])
                for p, q in m[x["t"]].items():
                    pair(i, x["images"][p], y["images"][q])
        if before == sum(map(len, m)):
            break
    for i, group in enumerate(m):
        assert set(group) == set(range(len(a[i])))
        assert set(group.values()) == set(range(len(b[i])))
    print(before, "records match the earlier certificate up to renaming and placement")


if __name__ == "__main__":
    marks = (0, 1, 2)
    cert = dict(stages=[[], []], seeds=[])
    for k in range(3, 7):
        print("Checking", k, "marks")
        stages, seeds = verify(cert, require_six=(k == 6))
        T = stages[-1]
        assert T.top == marks[-1]
        assert [T.triple(x) for x in seeds] == list(zip(marks, marks[1:], marks[2:]))
        if k < 6:
            full = lift(T, seeds)
            cert = restrict(full)
            print("Retained", sum(map(len, cert["stages"])), "of",
                  sum(map(len, full["stages"])), "records")
            marks = (0,) + tuple(1 << a for a in marks)
    # Only after verification use the old file as a comparison.
    compare(cert, json.loads((previous / "p6.json").read_text()))
