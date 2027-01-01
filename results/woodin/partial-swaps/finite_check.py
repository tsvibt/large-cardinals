# Provenance. Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/finite_check.py in the project's private working repository.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local checks for finite.md and words.md. Python 3.10+, assertions enabled."""
from itertools import permutations, product


def positive_tests():
    # Six blocks. Some links are complete within a block, others empty.
    A = range(18)
    tags = range(0, 18, 3)

    def H(x, y, z):
        return len({x, y, z}) < 3 or x // 3 == y // 3 == z // 3 in (0, 1, 3, 5)

    pairs = list(product(A, repeat=2))
    tag_pairs = list(permutations(tags, 2))
    answers = {}
    for x, y in pairs:
        assert (x == y) == all(H(x, y, t) for t in tags[:3])
        for p, q in tag_pairs:
            # Enumerate all possible b's for which r can be chosen.
            answers[x, y, p, q] = {b for b in A if H(p, q, b)
                                   and any(H(x, y, r) and H(r, p, b) for r in A)}
    for (x, y), (z, w) in product(pairs, repeat=2):
        # Reverse the tag order for the second private variable.
        possible = all(answers[x, y, p, q] & answers[z, w, q, p] for p, q in tag_pairs)
        assert possible == (x == y or z == w)
    return len(pairs)**2


def padding():
    # All partitions (via restricted growth strings) on six coordinates.
    def grow(prefix):
        if len(prefix) == 6:
            yield prefix
        else:
            for i in range(max(prefix) + 2):
                yield from grow(prefix + (i,))

    def instance(p, wz):
        return len(set(zip(p, wz, strict=True))) == len(set(p))

    def pad(w):
        return w + (w[0],)*3

    count = 0
    for p in grow((0,)):
        pp = pad(p[:3]) + pad(p[3:])
        for wz in product(range(3), repeat=6):
            data = pad(wz[:3]) + pad(wz[3:])
            assert instance(p, wz) == instance(pp, data)
            if instance(p, wz):
                for k in (3, 4, 5, 9, 10, 11):
                    bad = data[:k] + ((data[k] + 1) % 3,) + data[k+1:]
                    assert not instance(pp, bad)
            count += 1
    return count


def gates():
    # All directed tests on three vertices. Enumerate all admissible kept
    # assignments in the abstract R/B/C/complement graph, including the last
    # day's unconstrained rejections. Trim at day 2 with host last day 6.
    A = range(3)
    n, N = 2, 6
    count, partial = 0, 0
    for days in [(0, 1, 2), (0, 2, 3), (2, 1, 6), (6, 0, 2), (0, 6, 1)]:
        for mask in range(1 << 9):
            # Generate vertices in lex order. Only earlier targets matter.
            edge = {(x, y) for x,y in product(A, repeat=2) if (mask >> (3*x+y)) & 1}
            heads = []
            for x in A:
                for y in A:
                    heads.append((('C', x, y), max(days[x], days[y]), [('R', y)] if y < x else []))
                for y in A:
                    heads.append((('B', x, y), max(days[x], days[y]), [('C', x, y)]))
                heads.append((('R', x), days[x], [('B', x, y) for y in A if (x,y) in edge]))
                heads.append((('N', x), days[x], [('R', x)]))

            born = {u:t for u,t,_ in heads}
            kept = set()

            def visit(i, omitted_free):
                nonlocal count, partial
                if i == len(heads):
                    count += 1
                    partial += omitted_free
                    for x in A:
                        if days[x] > n:
                            continue
                        root = ('R', x) in kept
                        assert root != (('N', x) in kept)
                        earlier = [y for y in A if y < x and (x,y) in edge and ('R',y) in kept]
                        if root:
                            assert all(days[y] > n for y in earlier)
                        elif days[x] < n:
                            assert any(days[y] <= days[x]+1 for y in earlier)
                    return
                u, t, targets = heads[i]
                blocked = [v for v in targets if v in kept]
                if not blocked:
                    kept.add(u)
                    visit(i+1, omitted_free)
                    kept.remove(u)
                if t == N or any(born[v] <= t+1 for v in blocked):
                    visit(i+1, omitted_free or not blocked)

            visit(0, False)
    assert partial > 0
    return count, partial


if __name__ == '__main__':
    print(positive_tests(), 'four-argument disjunction checks')
    print(padding(), 'pattern and padding cases')
    total, partial = gates()
    print(total, 'admissible gate assignments, including', partial, 'with free last-day rejections')
