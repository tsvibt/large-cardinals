# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/check-diagonal-stages.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local verification for diagonal-stages.md (Python 3.10+, assertions on).

Explicit source and target trees. The tests do not search all strategies,
all public rules, or every k. Heights are numbers of edges.
"""
from functools import lru_cache
from itertools import product
from collections import Counter

counts = Counter()


def path(*edges):
    return frozenset(edges[:i] for i in range(len(edges) + 1))


def inspect(tree, m):
    return frozenset(s for s in tree if max(len(s), *s, 0) <= m)


@lru_cache(None)
def arrow(src, tgt, m, bound=None, fixed=None):
    """For (0,) alone one can cap or fix the first target edge."""
    def extend(s, t):
        for a in src:
            if not a or a[:-1] != s or max(len(a), *a) > m:
                continue
            if not any(extend(a, b) for b in tgt if b and b[:-1] == t
                       and (a != (0,) or
                            ((bound is None or b[-1] < bound) and
                             (fixed is None or b[-1] == fixed)))):
                return False
        return True
    return extend((), ())


def params(H):
    return max(H+5, (H+1) << H)


def display(H, t, n, owner, u):
    """Values beyond the explicitly supplied word are padded by zero."""
    k, d = t[0], t[-1]
    W = (H+1) << (H+1-len(t))
    level = sum(a <= max(u[:H+1]) for a in t[1:])
    if owner and u[0] == n:
        return path(0)
    height = H+3-level
    if not owner and max(u[:W]) >= d:
        height = 2
    return (path(0, k, *([0]*(height-2))) |
            path(d, *([0]*(H+3+owner))))


def words(H, t, N):
    """Realize all combinations of first digit and maxima in the two windows."""
    r = H+1
    W = r << (H+1-len(t))
    for a in range(N+1):
        for b in (range(a, N+1) if r > 1 else [a]):
            for c in (range(b, N+1) if W > r else [b]):
                v = [0]*W
                v[0], v[r-1], v[-1] = a, b, c
                yield tuple(v)


def local(H, t, N):
    k, d = t[0], t[-1]
    for n in sorted({d, d+1, N} | ({0} if len(t) == 1 else set())):
        reps = {}
        for u in words(H, t, N):
            own = display(H, t, n, True, u)
            other = display(H, t, n, False, u)
            reps.setdefault((own, other, u[0] == n, u[0] < d), u)
            # An unrevealed continuation is indistinguishable at a low cut.
            for b in range(k, d):
                if max(u) > b:
                    continue
                # The continuation need not be decided at t[-2]. Compare
                # with the same history followed by a later activation.
                for owner, tree in ((True, own), (False, other)):
                    alt = display(H, t[:-1]+(d+1,), d+1, owner, u)
                    assert inspect(tree, b) == inspect(alt, b)
                    counts['early profile comparisons'] += 1
        for (own, other, match, small), u in reps.items():
            for (o2, z2, match2, _), w in reps.items():
                for m in range(k, N+1):
                    if m >= d:
                        assert arrow(own, z2, m) == match
                        counts['owner comparisons'] += 1
                    if match2:
                        assert not arrow(other, o2, m)
                        counts['cross comparisons'] += 1
                    if n >= d and u[0] < m <= n and max(w) >= d:
                        assert not arrow(own, z2, m, bound=m)
                        counts['capped last comparisons'] += 1


def exposure(H, t, N):
    """Test the contradiction when packet level q is short of full.
    Enumerate u and f(0) summaries. Additional high map digits are covered
    by allowing every larger q. w ranges over all possible tree profiles
    given the forced challenge digit.
    """
    s = len(t)-1
    if not s:
        return
    k, d = t[0], t[-1]
    n = d+1
    inputs = list(words(H, t, N))
    for owner in (False, True):
        for q in range(s):
            a = t[q+1]
            sources = {display(H, t, n, owner, u) for u in inputs
                       if max(u) < a and (not owner or u[0] != n)}
            targets = {display(H, t, n, not owner, w) for w in inputs
                       if max(w[:H+1]) >= a}
            for src, tgt, f0 in product(sources, targets, range(a)):
                assert not arrow(src, tgt, k, fixed=f0)
                counts['short-packet comparisons'] += 1
            # A packet first reaching q triggers the previous window.
            if q:
                assert ((H+1) << (H-q)) >= 2*((H+1) << (H-s))


def schedule(H, k, N):
    """Construct direct options and gates, independently of saturated F."""
    atoms = {}
    gates = {}
    def visit(t):
        d = t[-1]
        slots = 0
        if len(t) == 1:
            for a in range(k+1):
                atoms[a] = t
                slots += 1
        x = d
        for _ in range(d):
            if x >= N-1:
                break
            x += 1
            assert x not in atoms
            atoms[x] = t
            slots += 1
            if len(t) <= H and x < N-1:
                slots += 1
                gates[x] = t
                x = visit(t+(x,))
        assert slots <= 3*d+1 <= 2**(8*d-4)
        return x
    end = visit((k,))
    row = [min(N, 2*z) for z in range(N+1)]
    for _ in range(H):
        new = []
        for z in range(N+1):
            v = z
            for _ in range(z):
                v = row[min(N, v+1)]
                if v == N:
                    break
            new.append(v)
        row = new
    assert end == min(N-1, row[k])
    assert list(atoms) == list(range(end+1))
    forced_red = set()
    for j, t in atoms.items():
        for l, a in enumerate(t[1:], 1):
            assert a < j and atoms[a] == gates[a] == t[:l]
            assert a+1 in forced_red
        # Blue direct selection at j plus all Blue gate options.
        assert all(a in gates for a in t[1:])
        # On Red's turn, each diversion and B_j itself is excluded.
        for z in (*t[1:], j):
            assert z == 0 or z in forced_red
            if z:
                assert all(a+1 in forced_red for a in atoms[z-1][1:])
        forced_red.add(j+1)
        counts['direct options'] += 1
    assert (N in forced_red) == (row[k] >= N-1)
    counts['schedules'] += 1


def compatible_pairs():
    cycle = [(0, 0), (1, 0), (1, 1), (0, 1)]
    for first, second in zip(cycle, cycle[1:]+cycle[:1]):
        owner = first[0] ^ first[1]
        assert owner != second[0] ^ second[1]
        assert next(j for j in (0, 1) if first[j] != second[j]) == owner
        counts['first disagreements'] += 1
    for b in range(2, 1001):
        assert 4 + b + b+1 <= 4*b*b
        assert 4 + b*(b+1)+1 <= 4*b*b
        counts['public stage budgets'] += 1


def canonical(s):
    return ''.join('1'*a+'0' for a in s)


def veto(proposal, S):
    prefix, digit = (), 0
    for bit in proposal:
        if bit == '1':
            digit += 1
        elif prefix+(digit,) in S:
            prefix += (digit,)
            digit = 0
        else:
            break
    return prefix


def probe_checks():
    for height in range(5):
        S = {w for n in range(height+1) for w in product(range(3), repeat=n)
             if sum(w) <= height}
        for s in S:
            assert veto(canonical(s)+'111', S) == s
            counts['canonical probes'] += 1
        for bits in product('01', repeat=10):
            assert veto(bits, S) in S
            counts['vetoed or accepted proposals'] += 1
        for a in product(range(3), repeat=5):
            s = max((s for s in S if a[:len(s)] == s), key=len)
            l = next(l for l in range(2, 7) if l > len(s) or s[:l] != a[:l])
            assert l > len(s)
            for m in range(2, len(s)+1):
                assert not arrow(path(0), path(l, 0), m, bound=m)
            counts['longest-prefix checks'] += 1


def finite_separation():
    # Independently search endpoint maps for the four-cycle induction.
    for k in range(2, 6):
        for N in range(k+1, 16):
            root, one, two = path(), path(0), path(k, 0)
            for m in range(k, N+1):
                assert arrow(root, root, m, bound=m)
                for n in range(N+1):
                    for a in range(N+1):
                        # At a wrong-color center a clipped challenge either
                        # hits n, or the earlier feeder has already failed.
                        if n and arrow(root if a == n-1 else two, one, m):
                            assert min(n, a+1) == n
                        assert not arrow(one, root, m)
                        if a < m:
                            assert not arrow(root if a == N else two, one,
                                             m, bound=m)
                        counts['finite separation cases'] += 1
            for pair in product(range(2), repeat=2):
                for n in range(N+1):
                    raw = '1'*n+'0'*(N-n)
                    assert len(raw)-len(raw.lstrip('1')) == n
                    for a in range(N+1):
                        coded = raw[:a+1] == ('1'*a+('0' if a < N else ''))
                        assert coded == (a == n)
                        assert 2+a+1 <= 4*max(k, a)**2


def main():
    assert __debug__, "run without -O"
    compatible_pairs()
    finite_separation()
    probe_checks()
    for H in range(4):
        k = params(H)
        t = (k,)
        N = k+2*H+3
        for _ in range(H+1):
            local(H, t, N)
            exposure(H, t, N)
            t += (t[-1]+2,)
    for H in range(6):
        k = params(H)
        for N in [*range(k+1, k+26), k+80, k+500, k+600, k+900]:
            schedule(H, k, N)
    for name, value in sorted(counts.items()):
        print(name, value)


if __name__ == "__main__":
    main()
