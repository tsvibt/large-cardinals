# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/check-extender-cells.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for extender-cells.md. Run with Python 3.10+ and assertions.
A letter is (block number, word). A word is a tuple of pairs of letters.
Block numbers can be inserted between old ones, so use rational labels.
"""
from fractions import Fraction as F
from itertools import product
from functools import cache

def base(i):
    return (i, ())

def head(r):
    return (r[0][0], (r,))

def act(r, x):
    i = r[0][0]
    j,w = x
    return x if j != i or (w and w[0] > r) else (i,(r,)+w)

def fill(A, caps):
    # All cells on the OLD alphabet. Each cap is the first inactive letter.
    return {(r,x): act(r,x) for a in A if caps[a[0]] is None or a < caps[a[0]]
            for b in A if b <= a for r in [(a,b)] for x in A}

def validate(table, caps):
    rows = sorted({r for r,x in table})
    for r in rows:
        a,b = r
        i = a[0]
        assert b <= a and (caps[i] is None or a < caps[i])
        assert table[r,base(i)] == head(r) > a
        entries = sorted((x,y) for (s,x),y in table.items() if r == s)
        vals = [y for x,y in entries]
        assert all(x < y for x,y in zip(vals,vals[1:]))
        for x,y in entries:
            assert y == act(r,x) and x <= y
            if x < base(i):
                assert x == y
        for j in caps:
            if i < j:
                assert act(r,base(j)) == base(j)
    for r,s in zip(rows,rows[1:]):
        assert head(r) < head(s)
    for r in rows:
        for s in rows:
            if r < s:
                assert act(r,head(s)) == head(s)
            for x in {base(r[0][0]),base(s[0][0]),head(r),head(s)}:
                if r[0][0] == s[0][0] and r < s:
                    assert act(r,x) <= act(s,x)
                if r[0][0] != s[0][0]:
                    assert act(r,act(s,x)) == act(s,act(r,x))

def split(A, caps, table, r):
    """Return new representation of every old letter and every copied letter."""
    i = r[0][0]
    j = (i+min(k for k in caps if k>i))/2 if any(k>i for k in caps) else i+1
    @cache
    def copied(x):
        k,w = x
        if k < i:
            return x
        return (j if k == i else k, tuple((copied(a),copied(b)) for a,b in w))
    def old(x):
        k,w = x
        if k != i:
            return copied(x)
        if not w or w[0]<r:
            return x
        if w[0]==r:
            return copied((i,w[1:]))
        return copied(x)
    full = A | {act(r,x) for x in A}
    assert sorted(map(old,full)) == list(map(old,sorted(full)))
    assert len(set(map(old,full))) == len(full)
    assert all(copied(x)==old(act(r,x)) for x in A)
    nc = {(j if k==i else k):(copied(v) if v is not None else None)
          for k,v in caps.items()}
    nc[i] = r[0]
    carried = {}
    for ((a,b),x),y in table.items():
        for fun in ([copied,old] if a<r[0] else [copied]):
            key = ((fun(a),fun(b)),fun(x))
            assert carried.setdefault(key,fun(y)) == fun(y)
    validate(carried,nc)
    return set(map(old,full)),nc,carried,copied,old

def concrete():
    # Size 2. Root has precisely seven letters after the first two fills.
    p = base(F(0))
    A = {p}
    caps = {F(0):None}
    table = {}
    for step in range(2):
        table = fill(A,caps)
        validate(table,caps)
        A |= set(table.values())
    assert len(A)==7
    q = head((p,p))
    u = head((q,p))
    r = (q,p)
    # The row has c(p)=u. The old row at (p,p) survives.
    bound = table[r,p]
    assert bound == u
    B,caps,old_table,e,old = split(A,caps,table,r)
    # First new fill creates several mixed heads.
    new = fill(B,caps)
    assert old_table.items() <= new.items()
    validate(new,caps)
    t = e(p)
    z = head((t,p))
    assert t < z < head((t,t))
    assert head((t,p)) < head((t,q)) < head((t,t))
    # Sparse probe of a later split at the earlier block. The old head at
    # (t,p) moves to (t,q), and a fresh (t,p) must fit strictly below it.
    # Keep just enough cells to test both transports.
    picked = {(a,x):y for (a,x),y in new.items() if
              a in [(p,p),(t,p),(t,q),(t,t)] and x in (p,t,q)}
    C, caps, cargo, g, old2 = split(B|set(picked.values()),caps,picked,(p,p))
    assert g(t)==t and g(p)==old2(q)
    assert head((t,p)) < old2(z) == head((t,old2(q)))
    print('Two initial fills yield',len(A),'letters. First split leaves',len(B),
          'letters. Next fill has',len(new),'cells. Both gap tests passed.')

def terms(d):
    # A Cantor expression is its nonincreasing tuple of exponent expressions.
    T = {()}
    for _ in range(d):
        T |= {(b,)+g for b,g in product(T,repeat=2) if not g or g[0]<=b}
    return sorted(T)

@cache
def interpret(i,t):
    if not t:
        return base(i)
    a = interpret(i,t[0])
    return act((a,a),interpret(i,t[1:]))

def term_tests():
    T=terms(4)
    L=[interpret(F(0),t) for t in T]
    U=[interpret(F(1),t) for t in T]
    assert all(a<b for a,b in zip(L,L[1:]))
    assert all(a<b for a,b in zip(U,U[1:]))
    P=[head((a,b)) for a,b in product(U,L)]
    assert all(a<b for a,b in zip(P,P[1:]))
    print('Compared',len(T),'Cantor terms in each block and',len(P),'paired positions.')

def reset_tests():
    # Thin samples of the exact algebra under a drop of the first index
    # and a drop of the second. The tests use already named letters.
    T=terms(3)
    p=base(F(0))
    low=[interpret(F(0),t) for t in T]
    top=[interpret(F(1),t) for t in T]
    cap=head((max(low),max(low)))
    caps={F(0):cap,F(1):None}
    A=set(low+top+[cap])
    count=0
    for a,b in zip(top,top[1:]):
        # Switch the inner register to a value larger than any held in
        # the previous inner block, by jumping at a sufficiently large row.
        v=top[-1]
        w=head((v,v))
        r=(w,w)
        x=head((b,p))
        z=head((a,v))
        B,_,_,e,old=split(A|{w,x,z},caps,{},r)
        assert head((e(a),old(v))) < e(x)
        assert old(v) < old(w) < e(base(F(1)))
        count+=1
    r=(p,p)
    for a in top:
        for b,c in zip(low,low[1:]):
            x = head((a,c))
            B,_,_,e,old=split(A|{x},caps,{},r)
            assert head((e(a),e(b))) < e(x)
            count+=1
    print('Tested',count,'strict drops, including resets into a new block.')

def factor_tests():
    # In one component, only the order of keys matters for these identities.
    # Represent decorated keys by (index, decoration).
    from itertools import combinations, combinations_with_replacement
    keys = range(5)
    tokens = list(product(keys, (-1,0,1)))
    words = sorted(tuple(reversed(t)) for n in range(4)
                   for t in combinations_with_replacement(tokens,n))
    def L(i,w):
        u = (i,0)
        return (u,) + w if not w or w[0] <= u else w
    def K(i,j,w):
        if not w or w[0] < (i,-1):
            return w
        if w[0] == (i,-1):
            return ((i,1),) + w[1:]
        return L(j, w[1:] if w[0] == (i,0) else w)
    for i,j in combinations(keys,2):
        assert K(i,j,((i,-1),)) == ((i,1),)
        moved = [K(i,j,w) for w in words]
        assert all(a<b for a,b in zip(moved,moved[1:]))
        for w in words:
            assert K(i,j,L(i,w)) == L(j,w)
            for z in range(i):
                assert L(z,K(i,j,w)) == K(i,j,L(z,w))
            for k in keys:
                if k>j:
                    assert K(j,k,K(i,j,w)) == K(i,k,w)
    print('Checked decorated factor identities on',len(words),'local words and 5 keys.')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    concrete()
    term_tests()
    reset_tests()
    factor_tests()
