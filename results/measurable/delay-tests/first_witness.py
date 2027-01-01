# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/first_witness.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Reference checker for the short test on page 14 of first-witness.pdf.

Call passes(rows, arrival, d, delay). Vertices are 0,...,len(rows)-1.
rows[x] is a nonnegative integer with bit y set for edge x -> y (x < y).
Bit x of rows[x] is the answer u(x), never a membership edge. arrival[x]
is the first round containing x. No external packages or files are used.

This is an executable definition, intended for inspection. It does not search
for graphs. The module's small self-tests exercise components, not the theorem.
"""


def _indices(bits):
    """Yield set bit positions in increasing order."""
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def _layers(rows, levels, d):
    """Yield (pair colors, first representatives for the next update).

    A common identifier means the same color at this depth. Keys are ordered
    pairs. We store sets of all first representatives as integer bit masks.
    """
    vertices = range(len(rows))
    colors = {}
    for x in vertices:
        for y in vertices:
            colors[x, y] = (
                (x > y) - (x < y),
                int(x < y and (rows[x] >> y) & 1),
                int(y < x and (rows[y] >> x) & 1),
                (rows[x] >> x) & 1,
                (rows[y] >> y) & 1,
            )
    for k in range(d):
        mids = list(_indices(levels[8*d - k]))
        ends = list(_indices(levels[8*d - k - 1]))
        palette, new, first = {}, {}, {}
        for x in ends:
            for y in ends:
                patterns = set()
                witnesses = 0
                for z in mids:
                    sides = colors[x, z], colors[z, y]
                    if sides not in patterns:
                        patterns.add(sides)
                        witnesses |= 1 << z
                first[x, y] = witnesses
                key = colors[x, y], frozenset(patterns)
                new[x, y] = palette.setdefault(key, len(palette))
        yield colors, first
        colors = new
    yield colors, {}


def _expand(inputs, first):
    """F(inputs), with no recursive closure."""
    out = inputs
    for x in _indices(inputs):
        for y in _indices(inputs):
            out |= first[x, y]
    return out


def _paths(rows, cols, tags, old):
    """Least intermediate for each path from a tag to an old vertex."""
    result = 0
    for t in _indices(tags):
        successors = rows[t] & ~(1 << t)
        for a in _indices(old):
            choices = successors & cols[a]
            result |= choices & -choices
    return result


def _agrees(rows, answers, candidates, tests):
    for p in _indices(candidates):
        membership = rows[p] & ~(1 << p)
        if not ((membership ^ answers) & tests):
            return True
    return False


def _append_ok(colors, region, old, present, traces):
    available = {traces[v] for v in _indices(present)}
    for t in _indices(old):
        groups = {}
        for x in _indices(region):
            c = colors[x, t]
            groups[c] = groups.get(c, 0) | (1 << x)
        for block in groups.values():
            for a in _indices(old):
                if (traces[a] | block) not in available:
                    return False
    return True


def passes(rows, arrival, d, delay):
    """Decide the short test for two sequences of integers and integer d,e."""
    n = len(rows)
    if type(d) is not int or d < 8 or type(delay) is not int or delay not in (0, 1):
        return False
    if n != len(arrival) or n <= 6*d:
        return False
    if any(type(t) is not int or not 0 <= t <= 8*d for t in arrival):
        return False
    if any(type(r) is not int or r < 0 or r.bit_length() > n or
           r & ((1 << x) - 1) for x, r in enumerate(rows)):
        return False

    levels = [0] * (8*d + 1)
    cols = [0] * n
    answers = 0
    for x, row in enumerate(rows):
        levels[arrival[x]] |= 1 << x
        answers |= row & (1 << x)
        for y in _indices(row & ~(1 << x)):
            cols[y] |= 1 << x
    for i in range(1, len(levels)):
        levels[i] |= levels[i-1]

    if levels[0].bit_count() != 2 or not levels[0] & 1:
        return False
    h = levels[0].bit_length() - 1
    r1 = levels[1].bit_length() - 1
    if h >= r1:
        return False
    small = (1 << h) - 1
    points = (1 << (r1 + 1)) - (1 << (h + 1))
    for v in levels[:6*d+1]:
        prefix = v & small
        if prefix == small or prefix & (prefix + 1):
            return False

    window = levels[6*d]
    extra = levels[6*d+1]
    if len({cols[x] & extra for x in _indices(window)}) != window.bit_count():
        return False
    for i in range(1, d):
        paths = _paths(rows, cols, small & window, levels[i])
        tests = paths & levels[i+1+delay]
        candidates = points & levels[i+1] & ~levels[i]
        if not _agrees(rows, answers, candidates, tests):
            return False

    # All append regions must use the witnesses from every depth. Retain
    # each color matrix until that union of witnesses has been computed.
    all_first = {}
    color_tables = []
    for colors, first in _layers(rows, levels, d):
        color_tables.append(colors)
        for pair, bits in first.items():
            if (extra >> pair[0]) & 1 and (extra >> pair[1]) & 1:
                all_first[pair] = all_first.get(pair, 0) | bits
    for i in range(6*d):
        if _expand(levels[i], all_first) & ~levels[i+1]:
            return False

    traces = [col & window for col in cols]
    for i in range(5*d):
        high = levels[6*d+2] & ~((1 << levels[i].bit_length()) - 1)
        q = sum(1 << x for x in _indices(extra) if not (cols[x] & high))
        region = window & _expand(q, all_first)
        for colors in color_tables:
            if not _append_ok(colors, region, levels[i], levels[i+1], traces):
                return False
    return True


def _self_test():
    """Compare masks against direct set definitions on tiny matrices."""
    from itertools import product

    n = 4
    vertices = range(n)
    entire = (1 << n) - 1
    levels = [entire] * 17
    for rows in product(*(range(0, 1 << n, 1 << x) for x in vertices)):
        def edge(x, y):
            return x < y and bool(rows[x] & (1 << y))

        cols = [sum(1 << x for x in vertices if edge(x, y)) for y in vertices]
        answers = sum(rows[x] & (1 << x) for x in vertices)
        for t, a in product(vertices, repeat=2):
            paths = [z for z in vertices if edge(t, z) and edge(z, a)]
            assert _paths(rows, cols, 1 << t, 1 << a) == (1 << min(paths) if paths else 0)
        for p in vertices:
            for mask in range(1 << n):
                expected = all(edge(p, z) == bool(answers & (1 << z))
                               for z in vertices if mask & (1 << z))
                assert _agrees(rows, answers, 1 << p, mask) == expected
        tables = list(_layers(rows, levels, 2))
        for colors, first in tables[:-1]:
            for x, y in product(vertices, repeat=2):
                def sides(z):
                    return colors[x, z], colors[z, y]
                expected = {min(z for z in vertices if sides(z) == s)
                            for s in map(sides, vertices)}
                assert set(_indices(first[x, y])) == expected
            for t in vertices:
                for region in (3, 6, 15):
                    blocks = [{y for y in _indices(region)
                               if colors[x, t] == colors[y, t]} for x in _indices(region)]
                    available = [set(_indices(v)) for v in cols]
                    assert _append_ok(colors, region, 1 << t, entire, cols) == all(
                        (available[t] | block) in available for block in blocks)
    # A cropped step discards the final endpoint, but can still use it as a middle.
    levels = [1] * 7 + [3, 7]
    steps = list(_layers([4, 0, 0], levels, 1))
    assert len(steps[1][0]) == 4 and steps[0][1][0, 1] & 4
    assert not passes([0], [0], 8, 0)
    print("Passed component checks on all 1,024 upper triangular 4 by 4 matrices.")


if __name__ == "__main__":
    _self_test()

