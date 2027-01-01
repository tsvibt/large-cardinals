# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/check-replay-windows.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local checks for replay-windows.md. Run python3 with assertions enabled.

Exact minimax on the subfamily which reads only the FIRST bit of each
input track. Output rows are unrestricted, and clocks count all N bits.
The example game has only first-bit dependence. Functions with later
input dependence are not run through this minimax solver.
"""
from functools import cache
from itertools import product

def hit(row,a,b):    # position i is bit i-1
    return bool((row >> a) & ((1 << (b-a))-1))

def solve(F,d,k,N,*,feedback=True,save=True,trace=False):
    # A is 0, B is 1. A strategy at the first pair is one bit for A
    # or a pair of bits indexed by x for B. All later bits are irrelevant.
    # A header is (state first bit, owner, tuple of first responses).
    # A partial continuation is (header, bits after public play).
    bits=(0,1)
    def choices(a):
        return tuple((a,i,s) for i in bits for s in product(bits,repeat=1+i))
    def public(h):
        a,i,s=h
        return [(s[0],b) if i==0 else (b,s[b]) for b in bits]
    @cache
    def play(r,c,root,starts,rows):
        if r==k: return True
        def extend(h,prefix):
            a,i,s=h
            if len(prefix)==2+d:
                row=F(a,*prefix)
                assert 0<=row<2**N
                # Previous rows alone are tested. A newly issued row is
                # recorded for ALL future intervals.
                newrows=rows | {(i,row)}
                newstarts=starts
                if save:
                    newstarts=newstarts | {(h,prefix[:j]) for j in range(2,2+d)}
                for t in range(c+1,N-(k-r-1)+1):
                    if not all(hit(y,c,t)==(o==0) for o,y in rows): continue
                    if r+1==k: return True
                    opts=choices(row&1) if feedback else (root,)
                    if any(play(r+1,t,root,newstarts|{(v,())},newrows) for v in opts):
                        return True
                return False
            if not prefix:
                return all(extend(h,p) for p in public(h))
            move=(len(prefix)-2)%2
            quant=any if move==i else all
            return quant(extend(h,prefix+(b,)) for b in bits)
        return all(extend(h,p) for h,p in starts)
    ok=any(play(0,k,h,frozenset({(h,())}),frozenset()) for h in choices(0))
    if trace: print('winner exists:',ok,'cached positions',play.cache_info().currsize)
    return ok

def constant_formula(row,k,N):
    # If all rows are identical, the root can always be replayed. From
    # c1 onward we need k-1 intervals all with hits or all without.
    return N>=2*k and ((row>>(k+1)).bit_count()>=k-1 or
                      any(not hit(row,t,t+k-1) for t in range(k+1,N-k+2)))

def check_menus():
    cases=0
    for k,N in [(1,2),(2,4),(2,5),(3,6),(3,7),(3,8),(4,8),(4,9)]:
        for row in range(1<<N):
            assert solve(lambda a,x,y:row,0,k,N)==constant_formula(row,k,N)
            cases+=1
    print('constant-row minimax comparisons:',cases)
    # A public strategy can realize one color for every possible Boolean
    # target depending on the first tuple. A later word may depend on the
    # earlier one. All state bits and public moves are allowed.
    for d in (0,1):
        for mask in range(1<<(2**(d+2))):
            def F(a,*p):
                address=sum(b<<j for j,b in enumerate(p))
                return 63*((mask>>address)&1)
            assert solve(F,d,3,6)
    print('all Boolean tables independent of state, d=0,1:',16+256)
    assert solve(lambda a,x,y,z:63*int(a==0 and x==z),1,3,6,trace=True)
    # Under the required output feedback, input 1 leads to one late hit.
    def gate(a,x,y): return 255 if a==0 else 1<<6
    assert not solve(gate,0,4,8,trace=True)
    assert solve(gate,0,4,8,feedback=False)
    # This table needs an actual tail response copying the previous word.
    assert solve(lambda a,x,y,z,w:63*int(z==w),2,3,6)
    print('examples passed')

def check_clock():
    # The late bit is the truth value of the comparison t>=i.
    tests=0
    for c in range(1,11):
        for i in range(1<<c):
            for h in (0,1):
                for t in (c+1,max(c+1,i-1),max(c+1,i),max(c+1,i+1)):
                    row=int(h==int(i<=t))
                    assert row==int((h==1 and t>=i) or (h==0 and t<i))
                    tests+=1
    print('clock comparisons:',tests)

def check_decoder():
    # Positive slot numbers use binary numeral 1 followed by the zipped
    # input prefixes. Slot j appears at time 2*j+1.
    checks=0
    for arity in range(2,6):
        for n in range(1,4):
            for bits in product((0,1),repeat=arity*n):
                j=1
                for b in bits: j=2*j+b
                t=2*j+1
                assert t>=n and ((t-1)//2).bit_length()==arity*n+1
                assert tuple(map(int,bin((t-1)//2)[3:]))==bits
                assert j<1<<(arity*n+1)
                checks+=1
    print('prefix decoding checks:',checks)

def bits_value(bits):
    v=0
    for b in bits: v=2*v+b
    return v

def column_at(tracks,t):
    return tuple(track[t-1] for track in tracks)

def direct(s,tracks,q=0):
    """Specification. q=0 uses section 3, q>=1 section 5."""
    N=len(s)
    m=next(a for a in range(1,N+1) if a**q>=N) if q else N+1
    x,y=tracks[:2]
    p=next((j for j in range(3,N+1,2) if s[j-1]),N+1)
    out=[y[0]]
    for t in range(2,N+1):
        if not s[1]:
            b=1 if t%2==0 else y[t-1]
        elif s[0]:
            b=0
            if t>=p:
                v=bits_value(y[:p-1])
                if q:
                    power=m**(((p-1)//2)%q)
                    B=m*power
                    v=(p//B)*B+min(v,m-1)*power
                b=int(x[p-1]==int(v<=t))
        else:
            j=(t-1)//2
            prefix=bin(j)[3:]
            n,rem=divmod(len(prefix),len(tracks))
            b=0
            if t%2 and n and not rem and j<m:
                play=''.join(str(bit) for col in zip(*tracks) for bit in col)
                b=s[t-1]*int(play.startswith(prefix))
        out.append(b)
    return out

def scan(s,tracks,q=0):
    """Width-bounded left to right implementation, without reading old columns."""
    N=len(s)
    m=next(a for a in range(1,N+1) if a**q>=N) if q else N+1
    cap=m-1 if q else N+1
    L=(m if q else N).bit_length()-1
    mask=(1<<L)-1
    mode=None
    val=0
    frozen=False
    hit_target=False
    out=[]
    for t,mark in enumerate(s,1):
        col=column_at(tracks,t)
        x,y=col[:2]
        if t==1: mode='clock' if mark else 'table'
        if t==2 and not mark: mode='seed'
        if mode=='seed':
            bit=y if t%2 else 1
        elif mode=='clock':
            if not frozen and t>=3 and t%2 and mark:
                frozen=True
                h=x
                u=((t-1)//2)%q if q else 0
            if not frozen:
                val=min(cap,2*val+y)
                bit=0
            else:
                step=m**u
                time=t%(m*step) if q else t
                hit_target |= time>=val*step
                bit=int(h==int(hit_target))
        else:
            for j,b in enumerate(col):
                pos=(t-1)*len(col)+j
                if pos<L: val |= b<<(L-1-pos)
            assert val<=mask
            bit=0
            if t%2 and t>=3:
                slot=(t-1)//2
                size=slot.bit_length()-1
                if slot<m and size and not size%len(col):
                    bit=mark*int((val>>(L-size))==slot-(1<<size))
        out.append(y if t==1 else bit)
    return out

def check_scans():
    from random import Random
    rng=Random(765)
    tests=0
    for N in (2,3,8,9,17,33,64,80,129,257):
        for d in (0,1,2,5):
            for q in (0,1,2,3,4):
                for j in range(12):
                    s=[rng.randrange(2) for a in range(N)]
                    tracks=[[rng.randrange(2) for a in range(N)] for a in range(d+2)]
                    if j<6:
                        s[0]=s[1]=1
                        for a in range(2,N,2): s[a]=0
                        if N>=3:
                            p=rng.randrange(2,N,2)
                            s[p]=1
                            value=rng.randrange(min(N+2,1<<p))
                            tracks[1][:p]=[int(b) for b in format(value,f'0{p}b')]
                    elif j<10:
                        s[0],s[1]=0,1
                    else:
                        s[1]=0
                    assert direct(s,tracks,q)==scan(s,tracks,q),(N,q,d,s)
                    tests+=1
    print('full word scan comparisons:',tests)

def check_blocks():
    # Here cuts have an actual last point. Each successive digit must
    # locate the smaller block containing that point.
    tests=0
    for q in range(1,5):
        for m in range(2,15):
            for end in range(m**q):
                a=0
                for u in reversed(range(q)):
                    step=m**u
                    h=max(i for i in range(m) if a+i*step<=end)
                    a+=h*step
                    assert a<=end<a+step
                assert a==end
                tests+=1
    print('finite endpoint descents:',tests)


if __name__=='__main__':
    assert __debug__
    check_menus()
    check_clock()
    check_decoder()

    check_scans()
    check_blocks()
