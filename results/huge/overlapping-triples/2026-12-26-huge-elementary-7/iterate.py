# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-7/iterate.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Iterate the same proposed construction from three through six marks."""
import json
from pathlib import Path
import sys
from build import certify
from check import verify
from prefix import labels


def expand(T, seeds):
    elements = sorted(labels(T), key=lambda z: (z != 0, repr(z)))
    ids = {x: i for i, x in enumerate(elements)}
    assert ids[0] == 0
    K = [ids[T.K(i)] for i in range(T.top + 2)]
    levels = [T.d(x) for x in elements]
    G = [ids[x] for x in seeds]
    print("Input", len(elements), "labels. Seeds", G)
    M = []
    for i, x in enumerate(elements):
        M.append([ids[T.mul(x, y)] for y in elements])
        if i % 64 == 63:
            T.mul.cache_clear()
    return certify(M, K, levels, G)


def compare_prefix(small, large):
    """Check agreement through the old height after matching row names."""
    permutations = []
    def label(stage, x):
        if type(x) is int:
            return permutations[stage][x]
        if x[0] == "I":
            return ["I", label(stage-1, x[1])]
        if x[0] == "E":
            return ["E", x[1], label(x[1], x[2])]
        return x

    def keys(rows):
        sig = [(r["a"], r["t"], r["j"], r["top"], r["q"] == k)
               for k, r in enumerate(rows)]
        assert len(set(sig)) == len(rows)  # Used only up to stage 4.
        return sig

    for i, stage in enumerate(small["stages"]):
        target = large["stages"][i]
        src, dst = keys(stage), keys(target)
        assert set(src) == set(dst)
        p = [dst.index(key) for key in src]
        permutations.append(p)
        for k, r in enumerate(stage):
            images = [None] * len(r["images"])
            for g, image in enumerate(r["images"]):
                images[permutations[r["t"]][g]] = label(i, image)
            new = dict(r, q=p[r["q"]], b=label(i-1, r["b"]),
                       m=label(r["j"], r["m"]), images=images)
            assert new == target[p[k]], (i, k, new, target[p[k]])
    assert [[i, label(i, x)] for i, x in small["seeds"]] == large["seeds"][:len(small["seeds"])]


if __name__ == "__main__":
    data = {"stages": [[], []], "seeds": []}
    marks = (0, 1, 2)
    for k in range(3, 7):
        print(k, "marks")
        tables, seeds = verify(data, require_six=(k == 6))
        T = tables[-1]
        assert T.top == marks[-1]
        assert [T.triple(x) for x in seeds] == list(zip(marks, marks[1:], marks[2:]))
        if k == 6:
            break
        candidate = expand(T, seeds)
        compare_prefix(data, candidate)
        print("All old records retained up to renaming through stage", T.i)
        data = candidate
        marks = (0,) + tuple(1 << j for j in marks)
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(json.dumps(data, separators=(",", ":")) + "\n")
