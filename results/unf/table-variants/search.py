# Provenance. Imported 2026-12-31. Source: branch cardinals/unf-variants, commit a87919a0b174, path jobs/2026-12-29-unf-variants/search.py in the project's private working repository.
# Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
from itertools import combinations,product
def default(y):return list(range(y+1))
def value(rows,x,z):
    r=rows.get(x)
    if r is None: return min(x,z)
    return r[z] if z<len(r) else next(i for i,t in enumerate(r) if t!=i)
def check(rows):
    for y,r in rows.items():
        for x,v in enumerate(r[:-1]):
            for z,w in enumerate(r[:-1]):
                if r[value(rows,x,z)]!=value(rows,v,w):return False
    return True
def printrows(rows):
    return ' '.join(f'{y}:{tuple(v for i,v in enumerate(r) if i!=v)}' for y,r in sorted(rows.items()))
def crit(r):
    return next((i for i,v in enumerate(r) if i!=v),len(r)-1)
def expansions(r,g):
    k=r[crit(g)]
    d=r[len(g)-1]
    end=r[g[-1]]
    yield from fill(k,d,end, {r[x]:r[y] for x,y in enumerate(g)})
def fill(k,d,end,fixed):
    vals=list(range(k))
    if any((x<k and x!=y) or (x>=k and y<=d) for x,y in fixed.items()):return
    def rec(a):
        if a==d:
            yield tuple(vals)+(end,)
            return
        first=(vals[-1] if a>k else d)+1
        stop=end-(d-a)+1
        for v in ((fixed[a],) if a in fixed else range(first,stop)):
            if v<first or v>=stop:continue
            vals.append(v)
            yield from rec(a+1)
            vals.pop()
    yield from rec(k)
def compatible(rows,zeroes):
    for y,f in rows.items():
        if len(f)-1 in rows:return
        for x,v in enumerate(f[:-1]):
            if (x in rows and v in zeroes) or (v in rows and x in zeroes):return
            if x in rows and v in rows:
                h,g=rows[v],rows[x]
                if f[crit(g)]!=crit(h) or len(h)-1!=f[len(g)-1]:return
                if any(h[f[i]]!=f[j] for i,j in enumerate(g)):return
    return True
def close(rows,zeros,req,N):
    zeros=set(zeros)|{len(g)-1 for g in rows.values()}
    if set(rows)&zeros:return
    while True:
        nxt=set(zeros)
        for f in rows.values():
            for x,v in enumerate(f[:-1]):
                if x in zeros or v in zeros:nxt.update([x,v])
        if nxt==zeros:break
        zeros=nxt
    if not compatible(rows,zeros):return
    for y,f in rows.items():
        for x,v in enumerate(f[:-1]):
            if x in rows and v not in rows:
                for h in expansions(f,rows[x]):
                    yield from close({**rows,v:h},zeros,req,N)
                return
    if not req:
        if not check(rows):return
        colors=list(range(N+1))
        for f in rows.values():
            for a,b in enumerate(f):
                p,q=colors[a],colors[b]
                colors=[min(p,q) if v==max(p,q) else v for v in colors]
        if len({colors[i] for i in marks})==4:
            yield rows,colors
        return
    k,d,t=req[0]
    for y in range(d+1+(d-k),t):
        if y in zeros or y in rows:continue
        for f in fill(k,d,y,{}):
            yield from close({**rows,y:f},zeros,req[1:],N)
def run():
    global marks
    for t in range(13,23):
        print('testing',t,flush=True)
        for b in range(1,t):
            for d in range(2*b+2,t):
                if t<2*d+2:continue
                marks=[0,b,d,t]
                req=[(k,b,d) for k in range(b)]+[(k,d,t) for k in [b]+[i for i in range(d) if i!=b]]
                found=next(close({},marks,req,t),None)
                if found:
                    rows,c=found
                    print(marks,printrows(rows),c)
                    return
if __name__=='__main__':run()
