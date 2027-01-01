# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/check-extender-completions.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Reconstruct and verify the depth-three completions. Python 3.10+, no packages.
Run with --csv DIR to export the two complete tables. Keep assertions enabled.
"""
import argparse
import csv
from functools import cache
from itertools import combinations, product
from pathlib import Path

HEX = """
0123456789ABCDEF
0023456799097209
0035703577075307
0045904599095409
0050505055050505
0167906789097618
0070707077070707
0090909099090909
0010101011010101
0000000000000000
0123456789097218
00A0A0A0AA0A0A0A
00BA90BA9909AB09
0A357035C70753AC
00D3456799097D09
00E0E0E0EE0E0E0E
"""
S = [[int(a, 16) for a in r] for r in HEX.split()]


def laver(n):
    m = 2**n
    t = [list(range(m))] + [[0]*m for _ in range(m-1)]
    for a in reversed(range(1, m)):
        t[a][1] = (a+1) % m
        for b in range(2, m):
            t[a][b] = t[t[a][b-1]][(a+1) % m]
    return t


A = laver(5)
PROBES = [(S, (13,15,9)), (A, (29,3,31))]


def verify_ld(t, base=None):
    D = list(range(len(t))) if base is None else list(base)
    assert 0 in D
    for a in D:
        assert t[0][a] == a and t[a][0] == 0
    for a,b in product(D,repeat=2):
        assert t[a][b] in D
    for a,b,c in product(D,repeat=3):
        assert t[a][t[b][c]] == t[t[a][b]][t[a][c]], (a,b,c)


def generated(seed, op):
    out = list(dict.fromkeys(seed))
    seen = set(out)
    for a in out:
        for b in out:
            for z in (op(a,b),op(b,a)):
                if z not in seen:
                    seen.add(z)
                    out.append(z)
    assert all(op(a,b) in seen for a,b in product(out,repeat=2))
    return out


def check_lifts():
    a = laver(3)
    q = generated([(1,5),(7,3)],lambda s,t:tuple(a[i][j] for i,j in zip(s,t)))
    q.sort()
    assert len(q) == 10
    base = [[q.index(tuple(a[i][j] for i,j in zip(s,t))) for t in q] for s in q]
    assert base == [r[:10] for r in S[:10]]
    pi = list(range(10))+[0,9,7,2,1,8]
    for i in range(1,16):
        f = S[i][:10]
        assert max(f)<i or i<10
        assert all(S[i][k] == f[pi[k]] for k in range(16))
        assert all(pi[f[k]] == base[pi[i]][k] for k in range(10))
        assert all(f[base[b][c]] == S[f[b]][f[c]] for b,c in product(range(10),repeat=2))


def verify_probes():
    for table,(l,r,o) in PROBES:
        verify_ld(table)
        vals = l,r,o
        D = generated(vals,lambda a,b:table[a][b])
        assert len(D) == (16 if table is S else 14)
        assert all(table[t][table[t][table[t][t]]]==0 for t in D)
        for i,j,k in product(vals,repeat=3):
            p = table[i][table[j][k]]
            goal = ({(l,l):5,(l,r):10} if table is S else {(r,l):24,(r,r):16})
            assert p == goal.get((i,j),0)
            for z in vals:
                assert table[z][p]==0
        for i,earlier in [(l,[o]),(r,[l,o]),(o,[l,r,o])]:
            for j,k in product(vals,repeat=2):
                for z in earlier:
                    assert table[table[i][j]][z] == z
                    assert table[table[i][table[j][k]]][z] == z


@cache
def product_word(x,y):
    # None for a blank, () for e. Here x,y are nonempty.
    u,v = x[:-1], y[:-1]
    pos = 0
    for r in u:
        while pos < len(v) and v[pos] < r:
            pos += 1
        if pos == len(v):
            return y if y[-1] < r else None
        if v[pos] > r:
            return None
        pos += 1
    return () if len(y)==3 else y[:pos]+x[-1:]+y[pos:]


def words(h):
    return [w for k in range(1,4) for w in product(range(1,h+1),repeat=k)]


def check_all_patterns(h=8):
    # At most six letters in a cell, plus two distinguished probe indices.
    W = words(h)
    pairs = list(combinations(range(1,h+1),2))
    for table,g in PROBES:
        vals = {}
        for w in W:
            vals[w] = []
            for n,(i,j) in enumerate(pairs):
                a = g[0] if w[0]==i else g[1] if w[0]==j else g[2]
                vals[w].append(a if len(w)==1 else table[a][vals[w[1:]][n]])
        vals[()] = [0]*len(pairs)
        for x,y in product(W,repeat=2):
            z = product_word(x,y)
            if z is not None:
                assert all(table[a][b]==c for a,b,c in zip(vals[x],vals[y],vals[z]))


def prod(a,b):
    return S[a[0]][b[0]], A[a[1]][b[1]]


def build(prefix):
    zero = (0,0)
    g1,g2 = (13,29),(15,3)
    if prefix:
        def op(p,q):
            if not p or not q:
                return q
            r = tuple(prod(p[-1],b) for b in q)
            assert zero not in r or all(b==zero for b in r)
            return () if r[-1]==zero else r
        elements = generated([(),(g1,),(g1,g2)],op)
    else:
        def op(p,q):
            z = prod(p[1],q[1])
            return (q[0] if z!=zero else 0,z)
        elements = generated([(0,zero),(1,g1),(2,g2)],op)
    idx = {p:i for i,p in enumerate(elements)}
    t = [[idx[op(p,q)] for q in elements] for p in elements]
    if prefix:
        for i,p in enumerate(elements):
            for j in range(1,len(p)+1):
                r = idx[p[:j]]
                for row in t:
                    assert row[r] == idx[elements[row[i]][:j]]
    return elements, t


def comparison(t):
    def reaches(a,b):
        for _ in t:
            b = t[a][b]
            if b==0:
                return True
        return False
    rows = [tuple(reaches(a,b) for b in range(len(t))) for a in range(len(t))]
    assert all(t[i][t[i][t[i][i]]] == 0 for i in range(len(t)))
    for a,b,c in product(range(len(t)), repeat=3):
        if rows[a][b] and rows[b][c]:
            assert rows[a][c]
    reps = [rows.index(r) for r in dict.fromkeys(rows)]
    assert len(reps)==8
    def incomparable(a,b):
        return not (rows[a][b] or rows[b][a])
    assert any(incomparable(a,b) for a,b in combinations(reps,2))
    assert not any(all(incomparable(a,b) for a,b in combinations(s,2))
                   for s in combinations(reps,3))


def verify_small(prefix, dest):
    elems,t=build(prefix)
    assert len(t)==(51 if prefix else 36)
    verify_ld(t)
    val={():0,(1,):1,(2,):2}
    for w in words(2):
        if len(w)>1:
            val[w]=t[w[0]][val[w[1:]]]
    assert len(set(val.values())) == len(val)==15
    for u,v in product(words(2),repeat=2):
        z=product_word(u,v)
        if z is not None:
            assert t[val[u]][val[v]]==val[z]
    comparison(t)
    # Equality of left-translation kernels for all original sibling pairs.
    for u in [()]+[w for w in words(2) if len(w)<3]:
        p,q = [t[val[u+(i,)]] for i in (1,2)]
        assert len(set(p))==len(set(q))==len(set(zip(p,q)))
    c=val[(2,1)]
    a,b = t[c][1], t[c][2]
    assert a==1 and t[a][val[(1,1)]] and not t[b][val[(1,1)]]
    labels = ['t'+str(i) for i in range(len(t))]
    for w,i in val.items():
        labels[i]=''.join(map(str,w)) if w else 'e'
    print(len(t),'elements, 8 levels, width 2. All identities checked.')
    if dest:
        dest.mkdir(parents=True,exist_ok=True)
        with (dest/('completion-'+str(len(t))+'.csv')).open('w',newline='') as f:
            csvout=csv.writer(f)
            csvout.writerow(['*'] + labels)
            for name,row in zip(labels,t):
                csvout.writerow([name] + [labels[k] for k in row])


# Independent combinatorial checks of the sampling and copying claims.
@cache
def tree(w):
    v = ()
    out = {v}
    for a in w:
        v = tuple(k for k in v if k >= a) + (a,)
        out.add(v)
    return frozenset(out)


def probe(w,s):
    p=0
    for a in w:
        if a>s[p]:
            return False
        if a==s[p]:
            p+=1
            if p==len(s):
                return True
    return False


@cache
def visible(w,m):
    return frozenset(s for s in tree(w) if len(s)<=m)


@cache
def combine(X,Y,m):
    a=max(X)
    Z=set(X)
    for t in Y:
        if t:
            z=tuple(b for b in a if b>=t[0])+t
            if len(z)<=m:
                Z.add(z)
    return frozenset(Z)


def lists(h,m):
    return [w for n in range(m+1) for w in product(range(1,h+1),repeat=n)
            if tuple(sorted(w,reverse=True))==w]


def check_sampling():
    for h,m in [(2,4),(3,3),(4,2)]:
        D=lists(h,m)
        W=[w for n in range(5) for w in product(range(1,h+1),repeat=n)]
        for w in W:
            assert visible(w,m)==frozenset([()]+[s for s in D[1:] if probe(w,s)])
        for w,z in product(W,repeat=2):
            assert visible(w+z,m)==combine(visible(w,m),visible(z,m),m)
        # Realize every rooted subtree by reading last letters in lexical order.
        for mask in range(1<<(len(D)-1)):
            X={()}|{s for i,s in enumerate(D[1:]) if (mask>>i)&1}
            if all(s[:-1] in X for s in X):
                assert visible(tuple(s[-1] for s in sorted(X) if s),m)==X


def raw_copy(x,y):
    p=0
    for a in x[:-1]:
        while p<len(y)-1 and y[p]<a:
            p+=1
        if p==len(y)-1:
            return y if y[-1]<a else None
        if y[p]>a:
            return None
        p+=1
    return y[:p]+x[-1:]+y[p:]


def twos(u,k):
    count=0
    for a in u:
        if a>2:
            return (count, True)
        if a==2:
            count+=1
            if count==k:
                break
    return (count, False)


def state(w,k):
    return twos(w[:-1],k),w[-1]


def update(sx,sy,k):
    (t,stopx),a=sx
    (b,stopy),z=sy
    if stopx or t==k or b<t or a==1:
        return sy
    if a>2:
        return (t,True),z
    return (min(k,b+1),stopy and b+1<k),z


def check_readouts():
    W=[w for n in range(1,5) for w in product(range(1,5),repeat=n)]
    for k in range(1,5):
        prefixes={}
        for w in W:
            assert ((2,)*k in tree(w)) == (twos(w,k)[0]==k)
        for x,y in product(W,repeat=2):
            z=raw_copy(x,y)
            if z is None:
                continue
            assert update(state(x,k),state(y,k),k)==state(z,k), (x,y,z,k,state(x,k),state(y,k),update(state(x,k),state(y,k),k),state(z,k))
            # Keep the first k letters and the overflow bit separately.
            a,b,c=((w[:k],len(w)>k) for w in (x,y,z))
            assert prefixes.setdefault((a,b),c)==c
    for s in lists(4,5)[1:]:
        if s[0]==s[-1] and s[0]<=2:
            continue
        for n in range(1,5):
            if s[0]!=s[-1]:
                i=s[-1]
                k=next(b for b in range(1,len(s)) if s[-b-1]!=i)
                j=s[-k-1]
                p=s[:-k-1]
                x=p+(i,)*(k*n)+(j,)
                y=p+(i,)*(k*(n+1))+(j,)
                assert not probe(raw_copy(x,x),s) and probe(raw_copy(x,y),s)
            else:
                p=s[:-1]
                x=p+(2,)*n+s[-1:]
                y=p+(2,)*(n+1)+s[-1:]
                z=p+(2,)*n+(1,)
                assert probe(raw_copy(x,z),s) and not probe(raw_copy(y,z),s)


def transition(s,w):
    ans=[]
    for p in range(len(s)+2):
        for a in w:
            if p>=len(s):
                break
            if a>s[p]:
                p=len(s)+1
            elif a==s[p]:
                p+=1
        ans.append(p)
    return tuple(ans)


def check_total():
    W=[w for n in range(1,5) for w in product(range(1,4),repeat=n)]
    for s in lists(2,4)[1:]:
        obs={w:(transition(s,w[:-1]),w[-1]) for w in W}
        for x,y in product(W,repeat=2):
            u,a=x[:-1],x[-1]
            v,b=y[:-1],y[-1]
            tu,tv=obs[x][0],obs[y][0]
            assert tuple(tv[i] for i in transition(s,x))==transition(s,x+v)
            if u==v or (len(u)>len(v) and u[:len(v)]==v and u[len(v)]>b):
                z=raw_copy(x,y)
                predicted=(transition(s,v+(a,)),b) if tu==tv else (tv,b)
                assert predicted==(transition(s,z[:-1]),z[-1])
    for s in lists(4,5)[1:]:
        a,r=s[0],s[1:]
        if a>=3:
            for n in range(1,5):
                x=(2,)*n+(a,)
                y=(2,)*(n+1)+(a,)
                z=(2,)*n+(1,)
                assert probe(raw_copy(x,z)+r,s)
                assert not probe(raw_copy(y,z)+r,s)


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled'
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--csv',type=Path)
    opts=args.parse_args()
    check_lifts()
    verify_probes()
    verify_small(False,opts.csv)
    verify_small(True,opts.csv)
    check_all_patterns()
    print('Verified all two-index patterns through 8 letters and all row lifts.')
    check_sampling()
    check_readouts()
    check_total()
    print('Verified sample tree products, finite readouts and separation examples.')
