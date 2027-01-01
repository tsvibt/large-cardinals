# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-successor-contexts, commit 4bffeea187e7, path jobs/2026-12-31-dd-successor-contexts/cycles.py in the project's private working repository.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Exhaust the reduced search for nonterminal cycles of trimmed successors."""
from itertools import combinations


def masks(n):
    # Visible lists with last value n-1. No padding in this program.
    for bits in range(1 << (n-1)):
        yield tuple(j for j in range(n-1) if (bits >> j) & 1) + (n-1,)


def edges(h, a):
    u = len(a)-1
    if u not in h or a[u] == u:
        return
    m = h.index(u)
    pairs = [(a[i], a[h[i]]) for i in range(m+1)]
    possible = [tuple(range(a[0])) + (pairs[0][1],)]
    for (r, s), (x, y) in zip(pairs, pairs[1:]):
        if y-s < x-r:
            return
        possible = [old + gap + (y,)
                    for gap in combinations(range(s+1, y), x-r-1)
                    for old in possible]
    for b in possible:
        if len(b)-1 in h:
            yield b


def find_cycle(h, n):
    seen = set()

    def search(a, stack):
        if a in stack:
            return stack[stack.index(a):]
        if a in seen:
            return None
        seen.add(a)
        for b in edges(h, a):
            result = search(b, stack + [a])
            if result:
                return result

    for a in masks(n):
        if len(a)-1 in h:
            result = search(a, [])
            if result:
                return result


if __name__ == "__main__":
    for n in range(2, 13):
        for h in masks(n):
            if h[0] == 0:
                continue
            cycle = find_cycle(h, n)
            if cycle:
                raise ValueError((n, h, cycle))
        print("no cycle with maximum", n-1, flush=True)
