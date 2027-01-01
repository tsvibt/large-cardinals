# Provenance. Imported 2026-12-31. Source: branch cardinals/two-history-copying, commit ca70cfa997c5, path jobs/2026-12-27-two-history-copying/check-ABBA-separation.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Reproduce the prefix experiment in ABBA-incomparable-measures.md, §6.

Use the signed scan from the delay checker.  This exercises a finite rule
only.  It does not test the passage from ultrafilters to normal measures.
"""
from itertools import combinations, product
from pathlib import Path
import runpy

scan = runpy.run_path(str(Path(__file__).with_name("check-ABBA-delays.py")))
expand, merge, moves = (scan[name] for name in ("expand", "merge", "moves"))
key, build, B = (scan[name] for name in ("key", "build", "B"))


def words_through(n):
    return ["".join(w) for length in range(n + 1)
            for w in product("AB", repeat=length)]


def check_separation(n=9):
    a = (0, 1)
    words = sorted(words_through(n), key=key)
    code = {w: expand(w, a) for w in words}
    for u, v in zip(words, words[1:]):
        assert key(u) < key(v) and merge(code[u], code[v]) < 0, (u, v)
    assert merge(code["ABBA"], code["BABA"]) < 0

    # Evaluate every probe once, including when the point stops at p.
    row = {"": (False, False), "A": (True, False), "B": (True, True)}
    answers = {}
    for v in words:
        for k in range(min(n, len(v) + 1)):
            graph = code[v[:k] + "B"]
            bits = tuple(moves(graph, letter, code[v]) for letter in (a, B))
            assert bits == row[v[k:k+1]], (v, k, bits)
            answers[v, k] = bits
    assert (answers["ABBA", 0][1], answers["BABA", 0][1]) == (False, True)

    pairs = 0
    for u, v in combinations(words, 2):
        k = 0
        while k < min(len(u), len(v)) and u[k] == v[k]:
            k += 1
        assert answers[u, k] != answers[v, k], (u, v, k)
        pairs += 1
    assert pairs == len(words) * (len(words) - 1) // 2
    print(f"{len(words)} words, {len(answers)} two-column probes, {pairs} pairs separated")


def check_example():
    # The seven witnesses in the README. Verify (K) through N+1 = 3
    # on each of them by testing every unordered pair, then read the bits.
    words = sorted(words_through(3), key=key)
    observations = set()
    for t in range(3):
        for mask in range(1 << t):
            delays = {d for d in range(1, t+1) if mask & (1 << (d-1))}
            a = build(t+1, delays)
            if t == 1 and delays == {1}:
                assert a == (0, 0, 1, 0, 2, -3)
            code = {w: expand(w, a) for w in words}
            for u, v in combinations(words, 2):
                assert merge(code[u], code[v]) < 0, (a, u, v)
            p = "".join(str(int(moves(code["B"*r], B, a))) for r in (1, 2))
            q = "".join(str(int(moves(a, B, code["B"*d + "A"]))) for d in (1, 2))
            observations.add((p, q))
    assert observations == {("00", "00"), ("10", "00"), ("10", "10"),
                            ("11", "00"), ("11", "01"), ("11", "10"), ("11", "11")}
    print("N=2 witnesses:", " ".join(f"{p}/{q}" for p, q in sorted(observations)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_separation()
    check_example()
