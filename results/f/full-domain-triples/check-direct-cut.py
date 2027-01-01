# Provenance. Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/check-direct-cut.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Test the proposed Q-to-F cut in proof-audit.md on four small tables.

Check every four-point orbit and every choice of cutting label at its last
level. Inputs use the original variants checker. Python 3.10+.
"""

from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).parent / "drafts" / "check-huge-variants.py"))


def check(n, seeds=None):
    mul, level = helpers["classical"](n)
    A = set(range(1 << n)) if seeds is None else helpers["generated"](mul, seeds)
    assert all(mul(i, mul(j, k)) == mul(mul(i, j), mul(i, k))
               for i in A for j in A for k in A)
    f = helpers["inspect_table"](n, A, mul, level, 4)

    def repeat(x, y, count):
        for _ in range(count):
            y = mul(x, y)
        return y

    B = {x for x in A if repeat(x, x, 3) == 0}
    g = helpers["inspect_table"](n, B, mul, level, 3)
    tests = 0
    for z in A:
        a, b, c, d = helpers["path"](z, f, level, 4)
        if d == n:
            continue
        assert a < b < c < d
        for v in A:
            if level(v) != d:
                continue
            x = repeat(v, z, 4)
            assert x in B and helpers["path"](x, g, level, 3) == (a, b, c)
            for y in B:
                i = level(y)
                if i < c:
                    assert g[x][i] == f[z][i] < d
            tests += 1
    assert tests > 0
    print(f"{len(A)} to {len(B)} labels, pairs (z, v) checked = {tests}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for degree in (5, 6, 7):
        check(degree)
    check(17, [15, 130944])
