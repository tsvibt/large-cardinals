# Provenance. Imported 2026-12-31. Source: local working notes of the Codex sessions, file discovery/median.py.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check the explicit coloring and the worst-case search on the surviving odd sizes."""
from itertools import product

def count(t,j,side,n):
    if t==n: return 1
    if side=='L': return 3-int(t>=2*j-1)
    return 2-int(t>=2*j)

def validate():
    cases=0
    for n in range(6,54,2):
        for k in range(6,n+1):
            a=k//2+1
            for j in range(a,n//2+1):
                for s in ('L','R'):
                    counts=[3]*(k-1)+[count(t,j,s,n) for t in range(k,n+1)]
                    assert all(x>=y for x,y in zip(counts,counts[1:]))
                    for t in range(k,n):
                        i=(t+1)//2
                        # Only marker bits through t available.
                        assert count(t,j,s,n)==count(t,j if 2*j-2<=t else n//2,s,n)
                        if t%2:
                            assert (count(t,j,s,n)%2==1)==(i<j if s=='L' else i>j)
                        else:
                            assert (count(t,j,s,n)%2==0)==(i>=j if s=='L' else i<j)
                        cases+=1
    return cases

def time():
    cost=[0]
    for m in range(1,1025):
        cost.append(1+min(max(cost[i],cost[m-1-i]) for i in range(m)))
        assert cost[m]==m.bit_length()
    return cost[-1]

def whole():
    # Exhaust all 2^16 leaves of a 4x4 cyclic palette construction. Read
    # the t=2 layer as root, with count 3. The t=3 layer has count 2.
    seen={t:{} for t in range(2,5)}
    for x in range(1<<16):
        v=x&15
        w=(x>>4)&31
        z=x>>9
        c=(w%3+z%2)%3
        for t,prefix in [(2,v),(3,(v,w)),(4,x)]:
            seen[t].setdefault(prefix,set()).add(c)
    for t,d in seen.items():
        assert all(len(s)==5-t for s in d.values())
    return [len(x) for x in seen.values()]
print("marker parity and visibility cases",validate())
print("minimax steps at 1024",time(),"palette nodes",whole())
