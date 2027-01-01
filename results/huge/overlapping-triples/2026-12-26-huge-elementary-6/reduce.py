# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-6/reduce.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run with the file ending in .4 from extend.py. Requires NumPy."""
from extend import B, C, M, D, carry, generate, source, R
from itertools import combinations
import sys
import numpy as np

assert __debug__
data = np.fromfile(sys.argv[1], dtype=np.uint32)
n, e, top = map(int, data[:3])
assert (n,top)==(2226,17)
d = data[3:3+n]
m = data[3+n:].reshape(n,n)
labels = sorted(generate(generate(source,M),D), key=repr)
assert e==labels.index(0) and np.array_equal(d,[D.d(x) for x in labels])
gens = [labels.index(x) for x in
        (carry(B.X(0),(C,M,D)), carry(C.Y((1,2),0),(M,D)), D.Y(R,0))]
sub = np.array([e]+gens)
while True:
    nxt = np.unique(m[np.ix_(sub,sub)])
    if len(nxt)==len(sub):
        break
    sub = nxt
print("Generated subalgebra:",len(sub))
assert len(sub)==2050


def quotient(indices):
    table = m[np.ix_(indices,indices)]
    renumber = np.full(n,-1,np.int32)
    renumber[indices] = np.arange(len(indices))
    table = renumber[table]
    assert table.min() >= 0
    levels = d[indices]
    colors = levels
    count = len(set(levels))
    while True:
        values = colors[table]
        classes = {}
        reps = []
        refined = []
        for i in range(len(table)):
            key = (colors[i],values[i].tobytes(),values[:,i].tobytes())
            if key not in classes:
                classes[key] = len(classes)
                reps.append(i)
            refined.append(classes[key])
        colors = np.asarray(refined)
        if len(classes)==count:
            break
        count = len(classes)
    # Stable under left and right multiplication by every element.
    q = colors[table[np.ix_(reps,reps)]]
    assert np.array_equal(q[np.ix_(colors,colors)],colors[table])
    qd = levels[reps]
    assert np.array_equal(qd[colors],levels)
    a = np.arange(len(q))
    b = q[a,a]
    c = q[a,b]
    assert set(combinations((0,1,2,4,16),3)) <= set(zip(qd,qd[b],qd[c]))
    prefix = a[qd==3][0]
    cut = q[prefix,q[prefix,q[prefix]]]
    print("Reduced",len(indices),"to",len(q),"prefix size",len(np.unique(cut)))
    return q, qd, colors[renumber[gens]], len(np.unique(cut))


def probe(m,d,gens):
    at = lambda x,j: d[m[x,np.flatnonzero(d==j)[0]]].item()
    cut = lambda x,j: m[j,m[j,m[j,x]]]
    c,b,r=gens
    c = cut(c,np.flatnonzero(d==3)[0])
    x=m[r,b]
    v=m[m[c,c],c]
    z=cut(m[b,c],np.flatnonzero(d==3)[0])
    assert v!=z and np.array_equal(m[v],m[z])
    for k, expected in [(m[x,v],[8]), (m[x,z],[8,9,10,11]), (m[x,c],[4,5,6,7,8])]:
        assert [at(k,j) for j in range(17) if at(k,j)<17] == expected
    rows = np.arange(len(d))
    pairs = m[rows,rows]
    ends = m[rows,pairs]
    assert all(at(i,int(d[pairs[i]])+1)==17
               for i in rows if d[i]!=17 and d[pairs[i]]<16)
    for a,b,c in combinations([0,1,2,4,16],3):
        assert np.count_nonzero((d==a)&(d[pairs]==b)&(d[ends]==c))==1
    print('Strict domains, ten unique marked trajectories, and short-row probes verified.')


assert len(quotient(np.arange(n))[0])==1773
q,qd,g,prefix = quotient(sub)
assert len(q)==1766 and prefix==10
probe(m,d,gens)
probe(q,qd,g)

if len(sys.argv)>2:
    # Same binary format as extend.py. Identity is the sole label at the top.
    identity, = np.flatnonzero(qd==top)
    with open(sys.argv[2],"wb") as out:
        for values in ([len(q),identity,top],qd,q):
            np.asarray(values,dtype=np.uint32).tofile(out)
