# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-moving-digits.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite tests of moving-digits.md. Python 3.10+, standard library."""
from functools import cache, cmp_to_key
from random import Random
rng = Random(85291)

# k=None means hereditary notation. A finite word is stored as its integer.
def parts(n,b):
    out=[]
    while n:
        n,d=divmod(n,b)
        out.append(d)
    return [(i,d) for i,d in reversed(list(enumerate(out))) if d]

def shift(n,b,gap,hered):
    return sum((d+(d>=gap)) * (b+1)**(shift(i,b,gap,True) if hered else i)
               for i,d in parts(n,b))

def insert(board,g,hered,relaxed=None):
    assert 2<=g<len(board) and board[g]>0
    v = board[g]-1 if relaxed is None else relaxed
    assert 0<=v<board[g]
    return board[:g]+[v]+[shift(board[j],j,g,hered) for j in range(g,len(board))]

def start(n,k):
    return [0,0]+[n if k is None else b**k-1 for b in range(2,n)]

def turns(board,mark,hered):
    for i in range(2,len(board)):
        if not board[i]: continue
        x = insert(board,i,hered)
        m = mark+(i<=mark)
        for j in range(2,m+1):
            if x[j]:
                yield insert(x,j,hered),j

# Terms are lists of principal summands theta(A), stored as tuples of A's.
# A is a sparse hereditary Omega expression of (exponent,coefficient) pairs.
Z=()
ONE=((),)
def nat(i): return ((),)*i
def low(x): return (((),x),) if x else ()
def big(a,b): return ((low(ONE),a),)+low(b) if a else low(b)
def cmpi(x,y): return (x>y)-(x<y)
@cache
def support(A):
    return frozenset(c for e,d in A for c in (support(e) | {d}))
@cache
def poly(A,B):
    for (e,d),(f,c) in zip(A,B):
        r=poly(e,f) or compare(d,c)
        if r: return r
    return cmpi(len(A),len(B))
@cache
def principal(A,B):
    r=poly(A,B)
    if not r: return 0
    if r>0: return -principal(B,A)
    return -1 if all(compare(d,(B,))<0 for d in support(A)) else 1
@cache
def compare(x,y):
    for A,B in zip(x,y):
        r=principal(A,B)
        if r: return r
    return cmpi(len(x),len(y))
key=cmp_to_key(compare)
def plus(x,A):
    return tuple(B for B in x if principal(B,A)>=0)+(A,)

def name(n,b,ranks,hered):
    return tuple((name(i,b,ranks,True) if hered else low(nat(i)),ranks[d])
                 for i,d in parts(n,b))

def split(A):
    if A and not A[-1][0]: return A[:-1],A[-1][1]
    return A,Z

@cache
def pieces(x):
    out=set()
    for A in x:
        out.add(A)
        for c in support(A): out.update(pieces(c))
    return frozenset(out)

def rankof(left,p):
    header,b=split(p)
    floor=max(support(header)|{Z},key=key)
    v=Z
    for A in pieces(left):
        h,d=split(A)
        if h==header: v=max(v,d,key=key)
        elif poly(h,header)>0 and compare((A,),floor)>0:
            v=max(v,(A,),key=key)
    tail=plus(v,low(b+ONE))
    return (header+low(tail),)

def check_rank(n,k,steps,history=None):
    board=start(n,k)
    ranks=[Z,ONE]
    for j in range(2,n):
        ranks.append(rankof(ranks[-1],name(board[j],j,ranks,k is None)))
    for _ in range(steps):
        for j in range(2,len(board)):
            p=name(board[j],j,ranks,k is None)
            assert split(p)[0]==split(ranks[j][0])[0]
            assert compare(ranks[j-1],ranks[j])<0
        g=history[_] if history else rng.choice([j for j in range(2,len(board)) if board[j]])
        before=[name(board[j],j,ranks,k is None) for j in range(g,len(board))]
        rank=rankof(ranks[g-1],name(board[g]-1,g,ranks,k is None))
        assert compare(ranks[g-1],rank)<0 and compare(rank,ranks[g])<0
        board=insert(board,g,k is None)
        ranks.insert(g,rank)
        assert before==[name(board[j],j,ranks,k is None) for j in range(g+1,len(board))]
    compare.cache_clear(); principal.cache_clear(); poly.cache_clear(); support.cache_clear(); pieces.cache_clear()

def tag(x):
    A=x[-1]
    if A and not A[0][0]: return low(A[0][1]+ONE)
    if len(x)>1 and A: return low((A,))
    return A
def deps(x):
    if not x: return set()
    return ({x[:-1],(x[-1],)} | set(support(x[-1])) | set(support(tag(x)))) - {x}
def closure(x):
    pending=[x]
    seen=set()
    while pending:
        y=pending.pop()
        if y not in seen:
            seen.add(y); pending.extend(deps(y)-seen)
    return seen

def installation(trials):
    # Test missing terms under arbitrary closed sets of earlier insertions.
    total=0
    for _ in range(trials):
        pool=[Z,ONE]
        for _ in range(25):
            a,b=rng.choices(pool,k=2)
            A=rng.choice([low(b),big(a,b),((big(ONE,a),a or ONE),)+low(b)])
            pool.append(plus(rng.choice(pool),A))
        universe=set().union(*(closure(x) for x in pool))
        order=sorted(universe,key=key)
        assert all(compare(x,y)<0 for i,y in enumerate(order) for x in order[:i])
        seen=closure(order[-1]) | {Z,ONE}
        while len(seen)<len(order):
            x=rng.choice([v for v in order if v not in seen and deps(v)<=seen])
            y=next(v for v in order if v in seen and compare(x,v)<0)
            assert poly(tag(x),tag(y))<0
            seen.add(x); total+=1
        compare.cache_clear(); principal.cache_clear(); poly.cache_clear(); support.cache_clear(); pieces.cache_clear()
    print('Missing-term insertions checked:',total)

def replay(k):
    # Descend through epsilon numbers, sums, powers, and finite tails.
    eps=[(big(ONE,nat(i)),) for i in range(4)]
    chain=[]
    for i in range(3,-1,-1):
        chain.extend([eps[i]+(low(nat(2)),),eps[i]+nat(2),eps[i]])
    chain.extend([(low(nat(2)),),(low(ONE),)*2,(low(ONE),),nat(3),nat(2)])
    assert all(compare(y,x)<0 for x,y in zip(chain,chain[1:]))
    # Actual labels are template numbers in base equal to their slot.
    # Start with dummy positions 2,3,4,5. Slot 5 is reusable for padding.
    seen=closure(chain[0])|{Z,ONE}
    line=[Z,ONE,None,None,None,None]+sorted(seen-{Z,ONE},key=key)
    def number(A,g):
        return sum(line.index(d)*g**number(e,g) for e,d in A)
    b=[0,0,0,0,0,1]+[number(tag(x),i) for i,x in enumerate(line) if i>=6]
    # The two-digit case uses literal exponents 0 and 1, as does this test.
    pad=5
    anchor=len(b); spares=5
    b+=[line.index(chain[0])]+[4]*spares
    line+=[None]*(1+spares)
    n=len(b) if k else max(len(b),max(b))
    actual=start(n,k)
    last=len(b)
    rounds=0
    for goal in chain[1:]:
        required=closure(goal)-seen
        todo=sorted(required,key=key)
        # Use a constant bank here since these sample transitions are tiny.
        assert len(todo)+1+spares<=4*spares
        actions=[('term',x) for x in todo]+[('anchor',goal)]+[('spare',None)]*spares
        actions+=[('pad',None)]*(4*spares-len(actions))
        for idx,(kind,x) in enumerate(actions):
            if kind=='term':
                j=next(i for i,y in enumerate(line) if y is not None and compare(x,y)<0)
                v=number(tag(x),j); seen.add(x)
            elif kind=='anchor':
                j=anchor; v=line.index(x); next_anchor=j; x=None
            elif kind=='spare':
                j=anchor; v=4
            else:
                j=pad; pad+=1; v=0; next_anchor+=1
            b=insert(b,j,k is None,v); line.insert(j,x)
            actual=insert(actual,j,k is None)
            anchor+=1; last+=1
            g=anchor+spares-idx//4
            # Earlier work in the same gap put marks before its spare.
            assert g<=last and b[g]==4-idx%4
            b=insert(b,g,k is None,b[g]-1); line.insert(g,None)
            actual=insert(actual,g,k is None)
            assert all(v<=w for v,w in zip(b,actual))
            last=g; rounds+=1
        anchor=next_anchor
        assert b[anchor]==line.index(goal)
    print('Replayed',rounds,'paired rounds, k =',k,'starting size',n)

if __name__=='__main__':
    for k in (1,2,3,None):
        for n in (3,4,5,6):
            check_rank(n,k,11)
    # Reproduce a failure of the simpler L+theta(P) rule and
    # replay the same history with the corrected ranking.
    target=[0,0,0,0,1,4,5,7,8,10]
    def find(board,ranks,hist):
        if len(board)==len(target):
            if board!=target: return None
            g=8
            trial=plus(ranks[g-1],name(board[g]-1,g,ranks,False))
            return hist+[g] if compare(trial,ranks[g])>=0 else None
        for g in range(2,len(board)):
            if board[g]>0:
                x=plus(ranks[g-1],name(board[g]-1,g,ranks,False))
                got=find(insert(board,g,False),ranks[:g]+[x]+ranks[g:],hist+[g])
                if got: return got
        return None
    b=start(3,2)
    old=[Z,ONE,plus(ONE,name(3,2,[Z,ONE],False))]
    bad=find(b,old,[])
    assert bad
    check_rank(3,2,len(bad),bad)
    print("Regression history for the naive rank:",bad)
    print('Rank and digit transport checks passed')
    installation(120)
    for k in (2,None): replay(k)
    for k in (1,2,None):
        for n in (3,4):
            states=[(start(n,k),n-1)]
            counts=[]
            for _ in range(4):
                states=[s for board,m in states for s in turns(board,m,k is None)]
                counts.append(len(states))
            print('k =',k, 'n =',n, 'histories of 1 to 4 rounds:',counts)
