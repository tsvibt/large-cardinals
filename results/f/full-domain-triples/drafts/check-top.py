# Provenance. Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/drafts/check-top.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Build the simultaneous highest-level extension in the note.
The script exhausts all profiles. It does not assume a preferred extension.
"""
from itertools import product

def check(A, lev, N):
    assert set(lev) == set(range(N+1)) and lev[0]==N
    for x, y in product(range(len(A)), repeat=2):
        assert A[0][y]==y and A[x][0]==0
        v=A[x][A[x][A[x][y]]]
        assert (v==0)==(lev[x]<=lev[y])
        for z in range(len(A)):
            assert A[x][A[y][z]] == A[A[x][y]][A[x][z]]

def extend(B, lev, N):
    I=range(len(B))
    rows=[None,None]
    proj=[0,0]
    old={0:0}
    fibers={0:[0,1]}
    pending=set(I)-{0}
    while pending:
        b=next(b for b in pending if all(z in fibers for z in B[b]))
        pending.remove(b)
        forced={0:0}
        for y in I:
            if lev[b]<=lev[y]:
                forced[B[b][B[b][y]]]=0
        # M(y) forces an entire set of coordinates unless M(y)=e.
        rules={}
        for y in I:
            for p in fibers[B[b][y]]:
                if p:
                    rules[y,p]=[(B[y][z], old[B[b][z]] if p==1 else rows[p][B[b][z]]) for z in I]
        def visit(f):
            if len(f)==len(B):
                if all(f[B[y][z]]==f[z] for y in I if f[y]==0 for z in I):
                    yield tuple(f[y] for y in I)
                return
            y=max((i for i in I if i not in f),key=lambda i:len(set(B[i])))
            for p in fibers[B[b][y]]:
                stack=[(y,p)]
                g=dict(f)
                while stack:
                    i,v=stack.pop()
                    if i in g:
                        if g[i]!=v:
                            break
                    else:
                        g[i]=v
                        if v: stack.extend(rules[i,v])
                else:
                    yield from visit(g)
        copies=[]
        for profile in visit(forced):
            copies.append(len(rows))
            if profile==tuple(old[z] for z in B[b]):old[b]=len(rows)
            rows.append(profile);proj.append(b)
        assert b in old
        fibers[b]=copies
    rows[1]=[old[y] for y in I]
    A=[list(range(len(rows)))]+[[r[b] for b in proj] for r in rows[1:]]
    return A,[N+1,N]+[lev[b] for b in proj[2:]],old,proj

def run():
    B,lev=[[0]],[0]
    for N in range(1,7):
        A,L,old,proj=extend(B,lev,N-1)
        print(N,len(A),flush=True)
        if len(A)<300:
            check(A,L,N)
        if N==3:
            B3,L3=A,L
        elif N==4:
            # Compare adding a level over the 8-label table with doing
            # the same over its first 7 labels, a closed subalgebra.
            D=[row[:7] for row in B3[:7]]
            check(D,L3[:7],3)
            C,V,inc,pr=extend(D,L3[:7],3)
            check(C,V,4)
            assert len(C)==15
            print("3->4: sizes over the 7- and 8-label bases",len(C),len(A))
            def can_read_top(table,levels,j,projection):
                return [x for x in range(len(table))
                        if projection[x]==5 and levels[table[x][j[1]]]==3]
            assert can_read_top(C,V,inc,pr)
            assert not can_read_top(A,L,old,proj)
            assert B3[7][7] in (4,5)
            print("Transition from row 5 exists only over the smaller base")
        B,lev=A,L

if __name__=="__main__":
    run()
