# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-4/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Supply the path to the five-mark construction folder containing probes.py."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from probes import S, SEEDS, mask, level, op, T

assert __debug__
reps={level(x): x for x in S}
def cut(i,x):
    for _ in range(3):
        x=op(reps[i],x)
    return x
def at(x,i):
    return level(op(x,reps[i]))
def iterate(x,y,k):
    for _ in range(k):
        y=op(x,y)
    return y

c,b,d=SEEDS
Q=op(d,b)
B={1:b, 2:Q, 3:op(op(Q,b),Q)}
U={i:cut(2**(i+1),B[i]) for i in B}
W={i:op(U[i],c) for i in B}
for i in B:
    assert mask(W[i])==tuple(range(2**i,2**(i+1)))

def F(y):
    return op(W[3],y)
g=at(W[3],2)
t=at(W[3],at(W[1],1))
h=F(op(op(b,c),b))
x=F(op(W[2],c))
p=level(x)
q=at(x,p)
r=at(x,q)
assert (g,t,level(h),at(h,t),p,q,r)==(10,11,11,12,12,13,14)

# The innermost pair is clipped at t and just above t.
seed=cut(t+1,F(U[1]))
a,b0=op(seed,U[3]),op(cut(t,seed),U[3])
assert cut(t,a)==b0 and cut(t+1,a)==a
word=[c,c,F(b)]
def read(z):
    for y in word:
        assert z and at(z,g)==17
        z=op(z,y)
    return level(z)
def row(z):
    return (z,mask(z),read(z))
zs=[a,op(h,a)]
for _ in range(3):
    zs.append(op(x,zs[-1]))
assert zs[-1]==b0
assert [read(z) for z in zs]==[11,12,13,14,17]
for z in zs:
    assert mask(z)==(0,8)
    print(row(z))
print('test letters',word)

# Check all shorter probes by refining once after masks, using row periods.
periods={len(T[z]) for z in S}
residues={j:sorted({y % j for y in S}) for j in periods}
masks={z:mask(z) for z in S}
def signature(z):
    return masks[z],tuple(masks[T[z][i]] for i in residues[len(T[z])])
assert all(signature(z)==signature(b0) for z in zs)
print("All five states agree on every test through length two.")

# Check the endpoint rule on every crossing and every source prefix.
prefix={j:{cut(j,z) for z in S} for j in range(18)}
count=0
for u in S:
    i=level(u)
    j=at(u,i)
    k=at(u,j)
    if k==17:
        continue
    for v in prefix[i+1]:
        first=cut(j+1,op(u,v))
        second=cut(k+1,iterate(u,v,2))
        assert cut(j,first)==cut(k,second)==cut(i,v)
        assert op(cut(k+1,u),first)==second
        count+=1
print("Endpoint identities checked",count)

# In the displayed minimum-width example, the multipliers already equal
# the choices in the unrestricted corollary.
assert h == cut(p+1,h) and x == cut(r+1,x)
assert op(x,op(h,a)) == cut(q+1,op(x,op(h,a)))
assert (p,q,r) == (12,13,14)
