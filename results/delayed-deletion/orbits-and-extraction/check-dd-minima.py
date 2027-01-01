# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-dd-minima.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Python 3.10+, no dependencies. Finite checks for DD-minima.md."""
from itertools import combinations, product
from functools import cache
if not __debug__:
    raise SystemExit("Run without -O")

def cut(t): return tuple(range(t))
def at(a,x,s): return a[x] if x<len(a) else s
def crit(a): return next((i for i,x in enumerate(a) if x!=i),len(a))
def mul(a,b): return tuple(a[i] for i in b if i<len(a))
def meet(a,b):
    if len(a)<len(b): a,b=b,a
    return tuple(map(min,a,b))+a[len(b):]
def mask(a,s):
    return all(i<x<s for i,x in zip((-1,)+a,a))
def bits(a): return all(i&x==i for i,x in enumerate(a))
def answer(a,b,d,s):
    return crit(d)==at(a,crit(b),s) and mul(d,a)==mul(a,b)
def allm(s):
    return [a for r in range(s+1) for a in combinations(range(s),r)]

@cache
def base(s):
    if s==1: return {(),(0,)}
    t=s//2
    assert 2*t==s
    lo=base(t)
    br={tuple(t+x for x in a) for a in lo}
    return lo|br|{cut(t)+a for a in br}

def cone(x,y):
    # Largest possible earlier values for a bit-preserving mask hitting y at x.
    assert (x&y)==x
    return tuple(((y >> (x^i).bit_length()) << (x^i).bit_length()) |
                 (i & ((1 << (x^i).bit_length())-1)) for i in range(x+1))

def check_base(s):
    B=base(s)
    for a in B:
        assert mask(a,s) and bits(a)
        assert at(a,crit(a),s)>=len(a)
        possible={(crit(d),mul(d,a)) for d in B}
        for b in B:
            c=mul(a,b)
            assert c in B and (at(a,crit(b),s),c) in possible
    for x in range(s):
        for y in range(s):
            if x&y==x:
                assert cone(x,y) in B
    for a in B:
        for x,y in enumerate(a): assert a[:x+1]==cone(x,y)
    if s<=16:
        H=set()
        for a in allm(s):
            if bits(a):
                z=()
                for i,y in enumerate(a): z=meet(z,cone(i,y))
                assert z==a
                H.add(a)
        if s<=8:
            for a in B:
                possible={(crit(d),mul(d,a)) for d in H}
                for b in H: assert (at(a,crit(b),s),mul(a,b)) in possible
        print('width',s,'base',len(B),'minimum hull',len(H))

def marks(n,binary):
    if binary:
        return [RADIX**i-1 for i in range(n)]+[RADIX**(n-1)]
    return [0]+[1<<(i-1) for i in range(1,n)]+[(1<<(n-2))+1]

def U(i,x,C):
    t=RADIX**i
    if x>=C[i+1]: return C[-1]
    return min(C[-1],x+((RADIX-1)*t if x<=C[i] else MULT*RADIX*t))

def lift(a,C,binary):
    s=C[-1]
    out=[]
    for i,j in enumerate(a):
        for x in range(C[i],C[i+1]):
            if binary:
                for r in range(i,j): x=U(r,x,C)
            else:
                x+=C[j]-C[i]
            if x<s: out.append(x)
    return tuple(out)

def fill(A,B,s):
    # Ordinary consecutive filling until each next forced value.
    d=at(A,crit(B),s)
    out=list(range(d))
    for x,z in enumerate(mul(A,B)):
        y=A[x]
        if y<d:
            assert y==z
            continue
        while len(out)<y: out.append(out[-1]+1)
        assert len(out)==y
        out.append(z)
    return tuple(out)

def binary_answer(a,b,C):
    n=len(C)-1
    s=C[-1]
    d=at(a,crit(b),n)
    D=cut(C[d])
    if d==n: return D
    for i,l in enumerate(mul(a,b)):
        j=a[i]
        if l==j: continue
        w=[]
        for x in range(C[j+1]):
            for r in range(j,l): x=U(r,x,C)
            if x<s: w.append(x)
        assert bits(w) and mask(tuple(w),s)
        D=meet(D,tuple(w))
    return D

def check_lift(n,binary):
    C=marks(n,binary)
    s=C[-1]
    M=allm(n)
    F={a:lift(a,C,binary) for a in M}
    assert len(set(F.values()))==len(M)
    for a,A in F.items():
        assert mask(A,s) and (not binary or bits(A))
        assert crit(A)==C[crit(a)]
        for i in range(n+1): assert at(A,C[i],s)==C[at(a,i,n)]
    for a,b in product(M,repeat=2):
        A,B=F[a],F[b]
        assert F[mul(a,b)]==mul(A,B)
        assert F[meet(a,b)]==meet(A,B)
        D=binary_answer(a,b,C) if binary else fill(A,B,s)
        assert mask(D,s) and answer(A,B,D,s)
        if binary: assert bits(D)
    if n>=5 and binary:
        h=F[tuple(range(1,n))]
        _,a,b,c,e=C[:5]
        assert all(h[x]==MULT*(c+1)+x for x in range(b+1,c))
        assert all((h[v]&c)!=c for v in range(b+1,c))
        if MULT==1: assert max(h[b+1:c-b+a+1])<2*c
        else: assert min(h[b+1:c])>2*c
    print('binary' if binary else 'optimal',n,'width',s,'pairs',len(M)**2)

def check_min_failure():
    # A complete background, then a new minimum with a gap obstruction.
    B=base(8)
    H={meet(x,y) for x,y in product(B,repeat=2)}-B
    for a,b in product(sorted(H),sorted(B)):
        c=mul(a,b)
        for i in range(1,len(c)):
            if a[i]-a[i-1]>c[i]-c[i-1]:
                x,y=next((x,y) for x,y in product(sorted(B),repeat=2) if meet(x,y)==a)
                print('gap example:',x,y,'minimum',a,'right',b,'product',c,'at',i)
                return
    raise AssertionError("No example at this width")

def universal(A,Y,s):
    d=at(A,crit(Y),s)
    if d==s: return cut(s)
    D=meet(mul(A,Y),cut(d))
    for x,z in enumerate(mul(A,Y)):
        if x<crit(Y) or x<crit(A): continue
        y=A[x]
        assert not y&(y+1) and not z&(z+1) and z>y
        D=meet(D,tuple(range(z-y,z+1)))
    return D

def check_universal(s):
    H=[a for a in allm(s) if bits(a)]
    F=[a for a in H if all(x==i or (x&(x+1))==0 for i,x in enumerate(a))]
    for A,Y in product(F,H):
        D=universal(A,Y,s)
        assert mask(D,s) and bits(D) and answer(A,Y,D,s)
    print('universal left',s,len(F),'times',len(H))
    if s==16:
        A=(0,3,7,15)
        Y=(2,3)
        assert A in F and Y in base(s)
        choices=[d for d in H if answer(A,Y,d,s)]
        assert choices and all(d[0]==7 and d[3]==15 for d in choices)
        assert all(any(d[x]&7!=7 for x in range(1,4)) for d in choices)
        for d in choices:
            x=next(x for x in range(1,4) if d[x]&7!=7)
            b=cone(0,x)
            assert b in base(s) and not any(answer(d,b,e,s) for e in H)
        print('incompatible answers',len(choices))

def passes(a):
    if crit(a): return 0
    x=k=0
    while x<len(a):
        x=a[x]
        k+=1
    return k

def level(s,E):
    def survives(a):
        T={(crit(d),mul(d,a)) for d in E}
        return all((at(a,crit(b),s),mul(a,b)) in T for b in E)
    return {a for a in E if survives(a)}

def table_check(t):
    T=base(t)
    s=t*2
    def v(a):return tuple(t+x for x in a)
    def u(a):return cut(t)+v(a)
    for a,b in product(T,repeat=2):
        d=next(z for z in T if answer(a,b,z,t))
        D=[[d if d!=cut(t) else cut(s),cut(s),cut(at(a,0,s))],
           [b if b!=cut(t) else cut(at(u(a),t,s)),u(d),v(mul(a,b))],
           [u(d),cut(s),cut(at(v(a),0,s))]]
        for i,A in enumerate((a,u(a),v(a))):
            for j,B in enumerate((b,u(b),v(b))):
                assert D[i][j] in base(s) and answer(A,B,D[i][j],s),(a,b,i,j,d,D[i][j])

def spacing(r,u,cap=16):
    if r==1: return (1<<(2*u+1).bit_length())-1
    x=u
    for _ in range(u+1):
        if x>=cap: return cap
        x=spacing(r-1,x,cap)
    return x

def check_extension(s,r,E,H):
    prefixes={w[:j] for w in E for j in range(len(w)+1)}
    for a in H:
        for j in range(len(a)+1):
            if a[:j] not in prefixes: continue
            if all((a[i]&(a[i]+1))==0 and a[i]>=spacing(r,a[i-1] if i else 0,s)
                   for i in range(j,len(a))):
                assert a in E
                break

def check_layers():
    s=16
    E={a for a in allm(s) if bits(a)}
    H=E
    seq=[]
    while True:
        seq.append((len(E),max(map(passes,E))))
        F=level(s,E)
        check_extension(s,len(seq),F,H)
        if F==E:break
        E=F
    assert seq==[(1164,4),(368,3),(357,2),(355,2)]
    print('width 16 (size, best passes):',seq)
    # First make a complete family on five points by direct interpolation.
    L={(1,2,4)}
    while True:
        D={fill(a,b,5) for a,b in product(L,repeat=2)}
        if D<=L:break
        L.update(D)
    assert all(mask(a,5) for a in L)
    assert level(5,L)==L
    C=[0,1,3,7,15,16]
    p=(1,3,6,7,12,13,14,15)
    def expanded(a):
        z=[]
        for i,j in enumerate(a):
            for x in range(C[i],C[i+1]):
                for _ in range(i,j): x=at(p,x,s)
                if x<s: z.append(x)
        return tuple(z)
    B={expanded(a) for a in L}
    assert all(mask(a,s) and bits(a) for a in B)
    assert all(expanded(mul(a,b))==mul(expanded(a),expanded(b)) for a,b in product(L,repeat=2))
    assert (1,3,6,15) in B and level(s,B)==B
    assert max(map(passes,B))==3
    print('alternative complete family of size',len(B),'with starter',expanded((1,2,4)))

if __name__=='__main__':
    for s in [1,2,4,8,16,32]: check_base(s)
    for n in range(2,9): check_lift(n,False)
    RADIX,MULT=4,1
    for n in range(2,7): check_lift(n,True)
    RADIX,MULT=8,2
    check_lift(5,True)
    check_min_failure()
    for s in (4,8,16): check_universal(s)
    for t in [1,2,4,8,16]: table_check(t)
    check_layers()
