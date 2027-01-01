# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-7/prefix.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Compare the first four stages to the earlier raw P(5) table."""
from array import array
import json
from pathlib import Path
import sys
from check import verify


def labels(T):
    if T.i == 0:
        return {0, 1, 2, 3}
    out = set()
    for p in labels(T.B):
        out.update((T.J(p), T.X(p)))
        out.update(T.I(T.B.K(j), p) for j in range(T.B.top+2))
        out.update(T.Y(f, p) for f in range(len(T.rows)))
    return out


def old(T, x):
    if not T.i or not x:
        return x
    if x[0] == "Y":
        f, p = x[1:]
        names = {2: [(1, 2)], 3: [(2, 3), (0, 2, 3)],
                 4: [(0, 1, 3, 4), (3, 4), (2, 3, 4), (0, 3, 4), (0, 2, 4)]}
        pairs = [i for i, r in enumerate(T.rows) if r["q"] != i]
        if f not in pairs:
            f, = [i for i in pairs if T.rows[i]["q"] == f]
            if not p:
                p = T.B.K(T.B.top)
        return "Y", names[T.i][pairs.index(f)], old(T.B, p)
    return (x[0],) + tuple(old(T.B, a) for a in x[1:])


def compare(path):
    data = json.loads(Path(__file__).with_name("p6.json").read_text())
    data["stages"] = data["stages"][:5]
    data["seeds"] = data["seeds"][:2]
    levels, _ = verify(data, require_six=False)
    T = levels[4]
    raw = array("I")
    raw.frombytes(Path(path).read_bytes())
    n, e, top = raw[:3]
    assert n == 2226 and top == 17 and len(raw) == 3+n+n*n
    source = labels(T)
    mapping = {old(T, a): a for a in source}
    assert len(mapping) == len(source) == n
    ordered = [mapping[k] for k in sorted(mapping, key=repr)]
    assert ordered[e] == 0
    assert [T.d(x) for x in ordered] == list(raw[3:3+n])
    indices = dict(zip(ordered, range(n)))
    for i, x in enumerate(ordered):
        start = 3+n+n*i
        for j, y in enumerate(ordered):
            assert indices[T.mul(x, y)] == raw[start+j], (i, j)
        if i % 64 == 63:
            T.mul.cache_clear()
    print("Matched every level and all", n*n, "products of the old raw table.")


if __name__ == "__main__":
    compare(sys.argv[1])
