# Provenance. Imported 2026-12-31. Source: branch cardinals/star-histories, commit 5d222c142e0f, path jobs/2026-12-26-star-histories/check-mixed-star.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Direct greedy control for section 7 of free-patterns-general.md."""
from itertools import combinations,product
from functools import lru_cache

@lru_cache(None)
def role(w):
    a,b,c=w
    if a<b==c:return 'A'
    if b<a==c:return 'B'
    if a<b<c:return 'C'
    if a<c<b:return 'D'
    if c<a==b:return 'E'
    return '-'

def index(w):
    return max((i for i in w if i<max(w)),default=-1)

def allowed(w,z):
    if not index(z)<=index(w)<max(z)<max(w):return False
    p,q=index(w),index(z)
    i,j=role(w),role(z)
    if i in 'ABC' and j in 'ABC':return p==q
    if i=='D' and j=='E':return w[0]<q<p
    if i=='E' and j=='A':return q<p
    return False

def priority(x):
    return (max(x),len(set(x))>1,x)

def greedy(board):
    masters=[];parent={};winner={}
    for w in sorted(board,key=priority):
        for z in masters:
            if (z,max(w)) not in winner and allowed(w,z):
                parent[w]=z
                winner[z,max(w)]=w
                break
        else:masters.append(w)
    return parent,winner

def build(n,reverse):
    # All integers strictly between consecutive marks first serve as private
    # dates, then supply the fresh slot. Reversing this is the negative test.
    step=4*n+10
    marks=tuple(step*i for i in range(1,n+1))
    board=set(product(marks,repeat=3));planned={}
    def fresh(a):return a+(1 if reverse else step-1)
    def at(x,h):return tuple(h if a==top else a for a in x)
    top=marks[-1]+step
    for i,p in enumerate(marks[:-1]):
        eligible=sorted([(p,top,top),(top,p,top)]+[(a,p,top) for a in marks[:i]])
        strict=sorted((a,top,p) for a in marks[:i])
        hosts={}
        for j,x in enumerate(eligible+strict):
            date=p+2+j
            if x in eligible:
                z=at(x,date)
                for y in eligible[:j]:
                    protect=at(y,date)
                    board.add(protect)
                    planned[protect]=hosts[y]
            else:z=(date,date,fresh(x[0]))
            hosts[x]=z
            board.add(z)
            for h in marks[i+1:]:planned[at(x,h)]=z
    return marks,board,planned

def history(S,parent,winner):
    base=set(product(S,repeat=3))
    centers={parent.get(w,w) for w in base}
    dates=set(S)|{max(z) for z in centers}
    inverse={winner[z,h] for z in centers for h in dates if (z,h) in winner}
    words=base|centers|inverse
    alphabet=sorted(set().union(*words))
    rank={v:i for i,v in enumerate(alphabet)}
    def num(w):return tuple(rank[v] for v in w)
    return (num(S),frozenset(map(num,words)),
            frozenset((num(w),num(parent[w])) for w in words if w in parent)),alphabet,words

def verify(n):
    marks,board,planned=build(n,False)
    parent,winner=greedy(board)
    assert parent==planned
    assert history(marks,parent,winner)[2]==board
    checks=0
    for j in range(1,n+1):
        seen=[]
        for S in combinations(marks,j):
            diag,a,_=history(S,parent,winner)
            for T,d,b in seen:
                assert d==diag
                cut=min(set(S)^set(T))
                assert [x for x in a if x<cut]==[x for x in b if x<cut]
                checks+=1
            seen.append((S,diag,a))
    _,bad,prediction=build(n,True)
    actual,_=greedy(bad)
    errors=sum(prediction.get(w)!=actual.get(w) for w in bad)
    assert errors>0
    print(f'{n} marks, {len(board)} words, {len(parent)} matches, {checks} comparisons, {errors} changes with slots first')

if __name__=='__main__':
    for n in range(3,9):verify(n)
