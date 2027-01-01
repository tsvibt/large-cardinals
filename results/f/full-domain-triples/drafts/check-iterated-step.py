# Provenance. Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/drafts/check-iterated-step.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Reproduce the successor check in F-iterated-ineffability.md, sections 3 and 9.

A set of ordinals is a bit mask. A list is a tuple with f[i] a subset of i.
Check the local update and the arithmetic budget only. No finite experiment
here tests stationarity, constructibility, pairing, or proof translation.
Run with Python 3.10+ and assertions enabled.
"""
from itertools import product


def initial_segment(i):
    return (1 << i) - 1


def agreement(f, answer):
    return sum(1 << i for i, row in enumerate(f)
               if row == (answer & initial_segment(i)))


def homogeneous(f, points):
    return all(f[i] == (f[j] & initial_segment(i))
               for j in range(len(f)) if points & (1 << j)
               for i in range(j) if points & (1 << i))


def check(n):
    top = 1 << n
    cases = 0
    for upper in product(*(range(1 << i) for i in range(n + 1))):
        lower, answer = upper[:-1], upper[n]
        matching = agreement(lower, answer)
        for answer_up in (answer, answer | top):
            matching_up = agreement(upper, answer_up)
            mismatch = agreement(upper, answer_up ^ 1)
            # Every subset of a homogeneous set is homogeneous.
            assert homogeneous(lower, matching)
            assert homogeneous(upper, matching_up)
            for y in range(top):
                y_up = y | top
                z = y & matching
                z_up = y_up & matching_up
                assert z_up == (z | top)
                # Negative controls: change an old bit, or lose the hit.
                assert not (y_up & mismatch & top)
                assert not (y & matching_up & top)
                cases += 1
    return cases


def check_budget():
    for a in range(1, 101):
        k = 2 * a + 10
        for q in range(1, 1001):
            slack = k * (q + 2) - (q * (2 * a + 5) + (a + 2) + 1)
            assert slack == 5 * q + 3 * a + 17 > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    counts = [check(n) for n in range(1, 6)]
    assert counts == [8, 64, 1024, 32768, 2097152]
    check_budget()
    print("Instances by cutoff", counts, "total", sum(counts))
    print("Two negative controls and 100,000 budget checks passed.")
