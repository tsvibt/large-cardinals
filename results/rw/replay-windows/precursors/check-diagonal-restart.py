# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/check-diagonal-restart.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Bounded checks for diagonal-restart.md. Python 3.10+, assertions enabled.
The large clocks and word windows are handled with sparse words. Only the
local obstructions and the public schedule are tested, not all strategies.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

counts = Counter()
BLUE, RED = 0, 1


def marker_index(a):
    # Zero-based address rank of the one-letter string (a).
    return sum(a**i for i in range(1, a))


def window(h):
    return max(h+1, marker_index(h+4)+1)


def height_level(L):
    h = 0
    while h+8 <= L and (window(h+1) << (h+1)) <= L:
        h += 1
    return h


def words(*pairs):
    return tuple((i, v) for i, v in pairs if v)


def path(*ls):
    return frozenset(ls[:i] for i in range(len(ls)+1))


def display(k, h, t, n, owner, side, u):
    L, d, s = t[0], t[-1], len(t)-1
    r = window(h) if h else 1
    W = r << (h-s)
    digit = dict(u)
    u0 = digit.get(0, 0)
    if owner == side and u0 == n:
        return path(0)
    if u0 < L:
        length = h+6-side
        if side == RED and side != owner and digit.get(1, 0) >= d:
            length = 2
        low = path(0, k, *([0]*(length-2)))
    else:
        tier = sum(any(i < r and v >= a for i, v in u) for a in t[1:])
        short = side != owner and any(i < W and v >= d for i, v in u)
        low = (path(0, k) | path(h+4, k)) if short else (
               path(0, k, L) | path(h+4, k, L, *([0]*(h-tier))))
    size = h+7 if owner == side else h+4
    return low | path(d, *([0]*(size-1)))


@lru_cache(None)
def inspect(tree, m):
    return frozenset(x for x in tree if max(len(x), *x, 0) <= m)


@lru_cache(None)
def arrow(src, tgt, m, cap=None, marker=0):
    """Search edge maps with a strict upper bound at (marker,)."""
    src = inspect(src, m)
    def rec(x, y):
        return all(any(rec(a, b) for b in tgt if b and b[:-1] == y
                       and (a != (marker,) or cap is None or b[-1] < cap))
                   for a in src if a and a[:-1] == x)
    return rec((), ())


def local(k, h, t):
    L, d, s = t[0], t[-1], len(t)-1
    n = d+2
    r = window(h) if h else 1
    W = r << (h-s)
    vals = sorted({0, 1, k, L-1, d+1, n, *t})
    choices = {words((0, v), (j, a)) for v in vals
               for j in {1, max(1, r-1), r, max(1, W-1), W}
               for a in vals}
    cuts = sorted({k, L-1, d-1, d, n, *t} | set(range(k, min(L, h+9)+1)))
    for owner in (BLUE, RED):
        @lru_cache(None)
        def tree(side, u):
            return display(k, h, t, n, owner, side, u)
        # Keep different trees, the first digit, and the exceptional cases.
        reps = {}
        for u in choices:
            a0 = dict(u).get(0, 0)
            signal = max((v for i, v in u if i < W), default=0)
            reps[(tree(0,u), tree(1,u), a0,
                  max((v for i, v in u if i < r), default=0), signal,
                  dict(u).get(1,0) >= d)] = u
        inputs = list(reps.values())
        def starts(u):
            return dict(u).get(0, 0)
        def images(side, predicate):
            return {tree(side,u) for u in inputs if predicate(u)}
        def all_images(side):
            return images(side, lambda u: True)
        def reject(source, target, cut, tag, cap=None, marker=0):
            assert source and target
            for a, b in product(source, target):
                assert not arrow(a, b, cut, cap, marker), (tag, k,h,t,owner,cut,a,b)
                counts[tag] += 1
        other = 1-owner
        wrong = images(owner, lambda u: starts(u) != n)
        reject(wrong, all_images(other), d, 'wrong owner')
        reject(all_images(other), {path(0)}, k, 'nonowner against exception')
        if owner == BLUE:
            reject(images(BLUE, lambda u: starts(u) < L), {tree(RED, ())}, L,
                   'Blue low feeder')
        if owner == RED:
            high = lambda u: starts(u) >= L
            reject(images(RED, lambda u: not high(u)), images(BLUE, high), L,
                   'Red low center')
            reject(images(BLUE, lambda u: not high(u)), images(RED, high), L,
                   'Blue low center with bounded map', d)
        # Terminal uses the side that owns this endpoint. Test when m<d.
        for m in cuts:
            if m >= d:
                continue
            V = images(owner, lambda u: starts(u) < m)
            normal = images(other, lambda u: starts(u) >= L and
                            any(i < W and v >= d for i, v in u))
            reject(V, normal, m, 'high packet at anchor', m)
            if owner == BLUE:
                low = images(RED, lambda u: starts(u) < L and dict(u).get(1,0) >= d)
                reject(V, low, m, 'low packet at Blue anchor', m)
        if owner == RED:
            for q in range(s):
                threshold = t[q+1]
                for side in (BLUE, RED):
                    S = images(side, lambda u: L <= starts(u) < threshold and
                               all(i >= W or v < threshold for i, v in u))
                    T = images(1-side, lambda u: starts(u) >= L and
                               any(i < r and v >= threshold for i, v in u))
                    reject(S, T, L, 'marker comparisons', threshold, h+4)
        # Check late and early endpoints agree below the unrevealed activation.
        for u in choices:
            for b in cuts:
                if b >= d or max((v for _,v in u), default=0) > b:
                    continue
                for side in (BLUE, RED):
                    alt = display(k,h,t[:-1]+(d+3,), n+4, 1-owner, side,u)
                    if s == 0:  # Below L, all input digits are low.
                        assert max((v for _,v in u), default=0) < L
                    assert inspect(tree(side,u), b) == inspect(alt, b)
                    counts['early profile'] += 1


def schedule(k, N, layers):
    """Generate truncated intervals independently of saturated recursion."""
    flat, high, gates = set(range(min(k+1, N))), {}, set()
    L = k+1
    def visit(t,h,top):
        d = t[-1]
        x = d
        if top:
            high[x] = t
        options = int(top)
        for _ in range(d):
            if x >= N-1:
                break
            x += 1
            high[x] = t
            options += 1
            if h and x < N-1:
                gates.add(x)
                options += 1
                x = visit(t+(x,),h-1,False)
        assert options <= 2*d+1 <= 2**(8*d-5)
        return x
    def F(h,d):
        if h == 0:
            return min(N,2*d)
        x=d
        for _ in range(d):
            x=F(h-1,x+1)
            if x >= N:
                return N
        return x
    for _ in range(layers):
        if L >= N:
            break
        h=height_level(L)
        end = visit((L,),h,True)
        assert end == min(N-1, F(h,L))
        del high[end]  # use the flat repeat for the last direct choice
        flat.add(end)
        L=end+1
    assert len(flat)+layers <= 2**(4*k*k-2)
    reached = set()
    for j in range(min(L,N)):
        assert j == 0 or j in reached
        if j not in flat:
            t=high[j]
            assert t[0] in reached and t[0]-1 in flat
            assert all(z in gates and z+1 in reached and z<j for z in t[1:])
        if j and j-1 in high:
            assert all(z+1 in reached for z in high[j-1][1:])
        reached.add(j+1)
        counts['inductive choices'] += 1
    assert min(L,N)-1 in flat
    counts['schedules'] += 1


def flat_checks():
    for k in range(7,16):
        for n in range(20):
            good, bad, other = path(0), path(0,k,0), path(0,k)
            for b in range(1,k):
                assert inspect(good,b) == inspect(bad,b) == inspect(other,b)
            for m in range(k,k+6):
                assert arrow(good,other,m) and not arrow(bad,other,m)
                assert not arrow(other,good,m)
                for a in range(20):
                    if arrow(good if a==n else bad,other,m):
                        assert min(n+1,a+1) == n+1
                    counts['flat cases'] += 1
        # In each public block discard the opening pair if necessary and
        # reserve the last pair for selection. Both player orders fit.
        for scheduler in (BLUE,RED):
            for d in [k,k+1,2*k]:
                start = 2 if d==k else 4*(d-1)**2 + 1
                num = 9*k+1 if d==k else 2*d+1
                needed = (num-1).bit_length()
                assert needed <= 4*d*d-start
                assert (start+needed-1)*2+scheduler < 8*d*d + 1-scheduler
                assert {x%num for x in range(2**needed)} == set(range(num))
                counts['role and clock checks'] += 1


def search_checks():
    # c pairs allowed. Try every private threshold pair at full capacity.
    # The transcript, independent of the private thresholds, decodes the output.
    for c in range(1, 7):
        Q = 1 << (c-1)
        T = 2*Q
        N = Q*T
        for r,b in product(range(N),repeat=2):
            H, j = r//T, (b%T)//2
            assert H<Q and j<Q
            p = (r%T >= 2*j+1)
            blue = b//T < H or (b//T == H and p)
            if blue:
                n = H*T+2*j+2 if p else H*T
                assert b < n <= r+1
            else:
                n = (H+1)*T if p else H*T+2*j+1
                assert r < n <= b+1
            assert 0 <= n <= N
            counts['threshold protocol inputs'] += 1
    # Each pair below cannot share an orientation rectangle.
    for N in range(2,70):
        pairs = [(j,j+1) for j in range(0,N-1,2)]
        pairs += [(b,r) for r,b in pairs]
        if N%2:
            pairs.append((N-1,N-1))
        assert len(pairs)==N
        for i,(r,b) in enumerate(pairs):
            for x,y in pairs[:i]:
                diff = (r-b, x-y, r-y, x-b)
                assert min(diff) < 0 < max(diff)
                counts['rectangle obstructions'] += 1


def main():
    assert __debug__
    flat_checks()
    search_checks()
    for a in range(1,9):
        assert marker_index(a) == (0 if a==1 else (a**a-a)//(a-1))
        # All nonempty addresses of size strictly below a precede (a,).
        assert 2*marker_index(a)+1 < 2*(marker_index(a)+1)
    for h in range(4):
        L=max(11,window(h)<<h) if h else 11
        assert height_level(L)==h
        for j in range(h+1):
            local(8,h,tuple(L+3*i for i in range(j+1)))
    for k in range(7,16):
        for N in [*range(k+1,k+40),100,250,700,2500,6000,10000]:
            schedule(k,N,4*k)
    for L in [8, 100, 2000, 50000, 2000000]:
        print('L', L, 'level', height_level(L))
    for key,val in sorted(counts.items()):
        print(key, val)


if __name__ == '__main__':
    main()
