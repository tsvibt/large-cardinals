#!/usr/bin/env python3
# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/face_countdown.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite antichain countdown. Python 3.9+, no external dependencies.

Try python face_countdown.py 1 16 and python face_countdown.py --test.
The optional limit counts internal search steps for each requested term.
Higher levels quickly become expensive.
"""
from argparse import ArgumentParser
from itertools import combinations, product


def le(h, x, y):
    """The partial order at level h."""
    if h == 0:
        return x[0] <= y[0] and x[1] <= y[1]
    return all(any(le(h - 1, a, b) for a in x) for b in y)


def earlier(h, x, y):
    """Strict linear order. For antichains the end marker sorts last."""
    if h == 0:
        return x < y
    for a, b in zip(x, y):
        if a != b:
            return earlier(h - 1, a, b)
    return len(x) > len(y)


def top(h, n):
    return () if h else (n, n)


class SearchLimit(Exception):
    pass


def previous(h, n, x, budget=None):
    """Greatest object strictly below x with both coordinates at most n."""
    if budget is not None:
        budget[0] -= 1
        if budget[0] < 0:
            raise SearchLimit
    if h == 0:
        i, j = x
        if j:
            return (i, j - 1)
        return (i - 1, n) if i else None

    # First try appending, then replacing a child as far right as possible.
    # A successful choice can be followed immediately by the end marker.
    for pos in range(len(x), -1, -1):
        prefix = x[:pos]
        if h == 1:
            # Increasing first coordinates and decreasing second coordinates.
            lo = prefix[-1][0] + 1 if prefix else 0
            hi = prefix[-1][1] - 1 if prefix else n
            a, b = n, hi
            if pos < len(x):
                i, j = x[pos]
                a, b = (i, j - 1) if j else (i - 1, hi)
            if lo <= a and b >= 0:
                return prefix + ((a, b),)
            continue
        y = (top(h - 1, n) if pos == len(x)
             else previous(h - 1, n, x[pos], budget))
        while y is not None and (not prefix or earlier(h - 1, prefix[-1], y)):
            if all(not le(h - 1, a, y) for a in prefix):
                return prefix + (y,)
            y = previous(h - 1, n, y, budget)
    return None


def show(h, x):
    if not h:
        return str(x)
    return "{" + ", ".join(show(h - 1, y) for y in x) + "}"


def run(h, terms, limit):
    x = top(h, 1)
    for n in range(1, terms + 1):
        print(n, show(h, x), flush=True)
        if n == terms:
            return
        try:
            x = previous(h, n + 1, x, [limit])
        except SearchLimit:
            print("Search limit reached. Termination was not detected.")
            return
        if x is None:
            print(f"Terminated after {n} terms.")
            return


def brute(h, n):
    """Construct the whole finite level, only for tiny tests."""
    if h == 0:
        return list(product(range(n + 1), repeat=2))
    lower = brute(h - 1, n)
    values = []
    for size in range(len(lower) + 1):
        for xs in combinations(lower, size):
            if all(not le(h - 1, a, b) and not le(h - 1, b, a)
                   for a, b in combinations(xs, 2)):
                values.append(xs)
    from functools import cmp_to_key
    values.sort(key=cmp_to_key(lambda a, b: int(earlier(h, b, a))
                                             - int(earlier(h, a, b))))
    return values


def tests():
    for h, n in [(0, 4), (1, 3), (2, 1), (3, 1)]:
        xs = brute(h, n)
        assert xs[-1] == top(h, n)
        for i, x in enumerate(xs):
            assert previous(h, n, x) == (xs[i-1] if i else None)
            assert all(not le(h, x, y) for y in xs[:i])
        print(f"Checked all {len(xs)} objects at height {h}, bound {n}.")
    xs = [(1, 1), (1, 0), (0, 3), (0, 2), (0, 1), (0, 0), None]
    for n, x in enumerate(xs[:-1], 2):
        assert previous(0, n, x) == xs[n-1]
    print("Height 0 terminates after 6 terms.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int, nargs="?", default=1)
    parser.add_argument("terms", type=int, nargs="?", default=16)
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.height < 0 or args.terms < 1 or args.limit < 1:
        parser.error("Use nonnegative height and positive terms and limit.")
    if args.test:
        tests()
    else:
        run(args.height, args.terms, args.limit)
