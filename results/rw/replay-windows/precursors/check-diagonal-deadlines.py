# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/check-diagonal-deadlines.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for diagonal-deadlines.md, Python 3.10+ with assertions.

The tests use small exhaustive instances and an independent minimax solver.
They do not verify the large-cardinal argument.
"""
from collections import Counter
from itertools import product, combinations_with_replacement
from functools import lru_cache
from random import Random

C = Counter()


def path(*t):
    return frozenset(t[:i] for i in range(len(t)+1))


def ht(t):
    return max(map(len, t))


def weight(s):
    return max((len(s), *s))


@lru_cache(None)
def maps(src, tgt, cut, cap=True):
    def visit(u, v):
        for a in src:
            if not a or a[:-1] != u or weight(a) > cut:
                continue
            if not any(visit(a,b) for b in tgt if b and b[:-1] == v
                       and (not cap or a != (0,) or b[-1] < cut)):
                return False
        return True
    return visit((), ())


def two_cuts():
    base = [(), (0,), (1,), (2,), (3,), (0,1), (1,2), (0,3,1), (1,1,0),
            (2,2,2), (3,0,0,0), (0,2,1,0), (0,3,3,0), (3,2,1), (1,0,0,0)]
    trees = {path(*s) | path(*t) for s,t in product(base,repeat=2)}
    for S,T in product(trees, repeat=2):
        for m in (2,3):
            S1 = frozenset(s for s in S if weight(s) <= m+1)
            T1 = frozenset(s for s in T if weight(s) <= m+1)
            assert any(maps(a,b,c) for a,b in ((S1,T1),(T1,S1)) for c in (m,m+1))
            C['two-cut cases'] += 1


def height_one():
    # k=2, N=3. The three columns are zero, other words starting with 0
    # and words starting with 1. Every such word can be represented by a
    # tree of the corresponding type. We check the proof's local choices.
    ts = [path(), path(0), path(3), path(0)|path(3)]
    for p in product(product(ts, repeat=3), repeat=2):
        chooser = None
        for test in (lambda t: not ht(t[0]), lambda t: min(map(ht,t)) == 0,
                     lambda t: any((0,) not in x for x in t)):
            chooser = next((i for i in (0,1) if test(p[i])), None)
            if chooser is not None:
                break
        i = chooser or 0
        own, opp = p[i],p[1-i]
        assert maps(own[0],opp[0],3,False)
        assert all(any(maps(s,t,3) for s in own) for t in opp)
        C['height-one profiles'] += 1


def antidiagonal():
    # Count Bad sets using all monotone survival boundaries.
    for M in range(1,7):
        for k in (2, M+1, M+4):
            L = max(k,M+1)+M
            m = [L-j for j in range(M+1)]
            for t in combinations_with_replacement(range(1,L+2), M+2):
                survive = [t[j]>m[j] for j in range(M+1)]
                stop = [t[j+1]<m[j] for j in range(M+1)]
                gaps = [j for j in range(M+1) if not (survive[j] or stop[j])]
                assert len(gaps)<=1
                for j in gaps:
                    assert all(survive[r] for r in range(j+1,M+1))
                    assert all(stop[r] for r in range(j))
                C['threshold sequences'] += 1


def game(vals, player, goal):
    # Work up from a power-of-two array of terminal values.
    v = list(map(goal,vals))
    while len(v) > 1:
        turn = (len(v).bit_length()-2) % 2
        combine = any if turn == player else all
        v = [combine(v[i:i+2]) for i in range(0,len(v),2)]
    return v[0]


def minimax(n=200):
    rng = Random(276)
    for _ in range(n):
        M,k=8,rng.randint(2,16)
        L=max(k,M+1)+M
        data=[]
        for p in range(M):
            role=rng.randrange(2)
            leaves=[sorted(rng.randint(1,L+1) for i in range(M+2)) for j in range(32)]
            data.append((role,leaves))
        # Five moves in each suffix. Who goes first there depends on prefix.
        for j in range(M+1):
            cut=L-j
            results=[]
            for role,leaves in data:
                s=game(leaves,1-role,lambda t:t[j]>cut)
                d=game(leaves,role,lambda t:t[j+1]<cut)
                results.append((s,d,role))
            if all(s or d for s,d,_ in results):
                first=game(results,0,lambda t:t[t[2]])
                second=game(results,1,lambda t:t[1-t[2]])
                assert first or second
                break
        else:
            raise AssertionError('No common scale')
        C['public game samples'] += 1


def threshold_protocol():
    # Four bit pairs. Alice has r, Bob has b.
    for r,b in product(range(128),repeat=2):
        H,j=r//16,(b%16)//2
        p=r%16 >= 2*j+1
        blue=b//16 < H or (b//16==H and p)
        assert H<8 and j<8
        if blue:
            d=16*H+2*j+2 if p else 16*H
            assert b<d<=r+1
        else:
            d=16*H+2*j+1 if not p else 16*(H+1)
            assert r<d<=b+1
        C['four-pair comparisons'] += 1


def pad(t,L):
    # Fixed L tail at every old node, followed by the wrapper.
    out = path(*([0]*L))
    for u in t:
        out |= path(1,*(a+1 for a in u),*([0]*L))
        if u:
            assert weight((1,)+tuple(a+1 for a in u)) >= weight(u)+1
    return out


def rank_check():
    nodes=[t for l in range(4) for t in product(range(3),repeat=l)]
    trees={path(*x)|path(*y) for x,y in product(nodes,repeat=2)}
    for L in (2,3,6):
        for t in trees:
            tree=pad(t,L)
            assert ht(tree)==L+ht(t)+1
            assert (0,)*L in tree
            C['padded trees'] += 1
    # The branch at label l grows to length l, but never further.
    for n in range(2,80):
        broom=path(0)
        for l in range(2,n+1):
            broom |= path(0,l,*([0]*(l-2)))
        assert ht(broom)==n and all(weight(s)<=n for s in broom)
        for b in range(1,n+1):
            assert ht([s for s in broom if weight(s)<=b])==b
            C['broom cuts'] += 1


def hidden_digit():
    for M in range(1,34):
        L = M + max(3,M+1)
        for j,l in product(range(M+1),repeat=2):
            red_variable = j <= l
            t = min(j,l)+1
            def score(red, h):
                ordinary=2
                if red == red_variable:
                    exceptional=0 if h>=t else 2
                else:
                    exceptional=1
                return min(ordinary, exceptional, L-h)
            assert score(True,j)>score(False,j+1)
            assert score(False,l)>score(True,l+1)
            # Both colors answer using u=0 and an edge map whose
            # first transmitted map digit at (0,) is zero.
            z=path(2,0)
            assert maps(z,z,2)
            C['hidden-digit inputs']+=1


def main():
    assert __debug__
    two_cuts()
    height_one()
    antidiagonal()
    minimax()
    threshold_protocol()
    rank_check()
    hidden_digit()
    for k, v in C.items():
        print(k,v)


if __name__=='__main__':
    main()
