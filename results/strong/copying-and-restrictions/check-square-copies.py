# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/check-square-copies.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local checks for square-copies.md. Python 3.10+. Use assertions.
Sparse arrays default to zero. The example passes one round, with extra
marks to exercise the restriction of a map of restrictions.
"""
from dataclasses import dataclass,field
from itertools import product
from copy import deepcopy

@dataclass
class Table:
    end:int
    rows:dict=field(default_factory=dict)
    K:dict=field(default_factory=dict)
    S:dict=field(default_factory=dict)
    def row(self,f):
        return self.rows.get(f,{})
    def get(self,f,x):
        return self.row(f).get(x,0)
    def valid(self):
        assert self.end>2 and self.row(0)=={} and self.row(1)=={0:1}
        for f,row in self.rows.items():
            assert 0<=f<self.end
            assert all(0<=x<f and 0<y<=f for x,y in row.items()), (f,row)
        for col in (self.K,self.S):
            assert all(0<=b<self.end and 0<=h<self.end for b,h in col.items())

def clip(g,t):
    return {x:y for x,y in g.items() if x<t and y<t}

def inq(g,t):
    return all(x<t and y<t for x,y in g.items())

def verify(T,k,a,d,s,levels):
    """s is the copy column on the initial segment below s(k)."""
    T.valid()
    r=s(k)
    assert 2<k<a<r<T.end and 0<=d<r
    assert {0,1,2,k,a,d,r}<=levels[0]
    assert all(0<=z<T.end for z in levels[-1])
    assert len(levels)>1
    assert {s(d),T.get(s(d),a)}<=levels[1]
    assert T.get(T.get(s(d),a),d)==d, 'copy at the gap'
    counts={'column':0,'restrictions':0,'copy':0}
    for before,after in zip(levels,levels[1:]):
        assert before<=after
        def mark(y):
            assert y in after, ('missing mark',y)
            return y
        def get(f,x):
            return mark(T.get(f,x))
        old={x for x in before if x<r}
        for f in before:
            assert f+1<T.end
            mark(f+1)
            if f in old: assert f+1<r
            if T.row(f): mark(min(T.row(f)))
            for C in (T.K,T.S):
                z=mark(C.get(f,0))
                if f in old: assert z<r
            assert 0<=get(d,f)<a
            if f>=a: assert get(d,f)==0
            for x in before:
                get(f,x)
                if x!=f:
                    assert any(T.get(x,z)!=T.get(f,z) for z in after)
        for b,f,g,x in product(before,repeat=4):
            for col in (T.K,T.S):
                h=col.get(b,0)
                if col is T.K:
                    rhs=f if f<b and g<b and x<g else 0
                else:
                    rhs=get(get(f,x),get(g,x)) if max(f,g,x)<b else 0
                assert get(get(get(h,f),g),x)==rhs, ('column',b,f,g,x)
                counts['column']+=1
        for f in old:
            assert 0<=mark(s(f))<T.end
            if f<k: assert s(f)==f
            for C in (T.K,T.S):
                assert mark(s(C.get(f,0)))==mark(C.get(s(f),0))
            for x in old:
                if x<f: assert s(x)<s(f)
                assert mark(s(get(f,x)))==get(s(f),s(x)), ('copy',f,x)
                counts['copy']+=1
        for t in old:
            if t>=a: continue
            for f in old:
                h=get(get(d,t),f)
                if not inq(T.row(f),t):
                    assert h==0
                    assert any(x in after and y in after and max(x,y)>=t
                               for x,y in T.row(f).items())
                else:
                    assert T.row(h)==clip(T.row(s(f)),t), ('bad restriction',t,f)
                    counts['restrictions']+=1
    return counts

def example():
    k,a,u,c,v,t=8,500,16,10,30,80
    h=18
    d=a
    def s(x): return x if x<k else 10000+x
    r=s(k)
    first={0,1,2,k,a,u,c,v,t,r}
    old=first-{r}
    T=Table(40000)
    T.rows={1:{0:1},2:{1:1},3:{1:2},c:{i:1 for i in range(k)},
            h:{i:1 for i in range(u)},v:{1:1,2:2,c:h},a:{},
            s(c):{i:1 for i in range(r)},
            s(v):{**{x:x for x in range(1,r)},s(c):s(h)}}
    for j in (k,u,t):
        T.rows[j]={0:j}
        T.rows[s(j)]={0:s(j)}
    names=iter(range(115,490))
    def name(g):
        if not g: return 0
        for x,row in T.rows.items():
            if x<a and row==g: return x
        j=next(names)
        T.rows[j]=g
        return j
    for b in sorted(old-{a}):
        op={}
        for f in sorted(old-{a}):
            if inq(T.row(f),b):
                z=name(clip(T.row(s(f)),b))
                if z: op[f]=z
        ix=name(op)
        if ix: T.rows[d][b]=ix
    assert T.get(d,u)==v
    T.rows[s(a)]={s(x):s(y) for x,y in T.row(a).items()}
    T.rows[s(a)][a]=800
    T.rows[800]={a:a}
    # On the fixed part, K_2[1]=2 and S_2[1]=1.
    T.K[2]=3
    T.S[2]=2
    low=iter(range(2000,r))
    high=iter(range(11000,12000))
    for b in sorted(first):
        if b<k: continue
        def fresh(row):
            i=next(low if b<r else high)
            T.rows[i]=row
            return i
        for col in (T.K,T.S):
            outer={}
            for f in sorted(first):
                mid={}
                for g in sorted(first):
                    values={}
                    for x in sorted(first):
                        if col is T.K:
                            y=f if f<b and g<b and x<g else 0
                        else:
                            y=T.get(T.get(f,x),T.get(g,x)) if max(f,g,x)<b else 0
                        if y: values[x]=y
                    if values: mid[g]=fresh(values)
                if mid: outer[f]=fresh(mid)
            if b==r:
                # The copied column at s(k) is also checked as a column.
                ix=s(col[k])
                T.rows[ix]=outer
                col[b]=ix
            else:
                col[b]=fresh(outer)
                col[s(b)]=s(col[b])
    levels=[first,set(range(T.end))]
    return (T,k,a,d,s,levels),(u,c,v,t)

def main():
    args,(u,c,v,t)=example()
    T,k,a,d,s,levels=args
    print('One round with extra marks:',verify(*args))
    full=lambda b:{i:1 for i in range(b)}
    assert T.row(c)==full(k)
    assert T.row(T.get(v,c))==full(u)
    z=T.get(T.get(d,t),v)
    assert T.row(z)=={i:i for i in range(1,t)}
    print('Constant length',k,'becomes',u,'and copying that operator gives identity below',t)
    for case in (1,2):
        T2=deepcopy(T)
        if case==1:
            T2.rows[800][d]=d-1
        else:
            # Change only a skipped-position value. Ordinary copies on
            # transported inputs still work, but the square restriction fails.
            T2.rows[s(c)][k]=2
        try:
            verify(T2,k,a,d,s,levels)
        except AssertionError as err:
            assert ('copy at the gap' if case==1 else 'bad restriction') in str(err)
            print('Rejected:',err)
        else:
            raise AssertionError('mutation went undetected')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    main()
