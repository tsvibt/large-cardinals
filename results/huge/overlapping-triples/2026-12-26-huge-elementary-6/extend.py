# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-6/extend.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite variant for stages 3 and 4, built on the unaltered check.py."""
from functools import cache
from itertools import combinations
from check import Layer, build
from endpoint import lift, source
import sys

assert __debug__

# Three new row families. These tuples are names, not digit substitutions.
Q, R, W = (0,2,3), (0,2,4), (0,3,4)
Z = (0,1,3,4)
arrows, star = build(4)
arrows[3].add(Q)
arrows[4].update({R,W})
star[Z,Q] = W
layers = []


class Extended(Layer):
    def row(self, f):
        if self.i == 3 and f == (0,2):
            return self.Y(Q,0)
        return super().row(f)

    @cache
    def mul(self,x,y):
        if self.i and x and x[0]=='Y' and x[1] in (Q,R,W):
            return self.mul(self.J(x[2]), action(x[1],self.rho(y)))
        return super().mul(x,y)


for i in range(5):
    layers.append(Extended(i,layers,arrows,star))
_, B, C, M, D = layers


@cache
def action(f,x):
    if f==Q:
        return D.rho(lift(x))
    if f==R:
        return lift(M.rho(x))
    assert f==W
    return D.hom(Z,action(Q,M.rho(x)))


def generate(previous,T):
    result = set()
    for v in previous:
        result.update((T.J(v),T.X(v)))
        result.update(T.I(T.B.K(j),v) for j in range(T.B.top+2))
        result.update(T.Y(f,v) for f in arrows[T.i])
    return result


def carry(x,stages):
    for T in stages:
        x = T.I(T.B.K(0),x)
    return x


def triple(x):
    a = D.mul(x,x)
    return D.d(x),D.d(a),D.d(D.mul(x,a))


def closure(seeds):
    done, queue = {0}, list(seeds)
    while queue:
        x = queue.pop()
        if x in done:
            continue
        done.add(x)
        for y in done:
            for z in (D.mul(x,y),D.mul(y,x)):
                if z not in done:
                    queue.append(z)
    return done


def full(T,rows,filename):
    # Emit the complete table for a separate, streaming C++ verifier.
    from array import array
    table = sorted(rows,key=repr)
    ix = {x:i for i,x in enumerate(table)}
    with open(filename,'wb') as out:
        header = array('I',[len(rows),ix[0],T.top+1])
        assert header.itemsize==4
        header.tofile(out)
        array('I',(T.d(x) for x in table)).tofile(out)
        for x in table:
            array('I',(ix[T.mul(x,y)] for y in table)).tofile(out)


if __name__=='__main__':
    middle = generate(source,M)
    target = generate(middle,D)
    assert (len(middle),len(target)) == (220,2226)
    for f,T,prev,curr in [(Q,M,source,middle),(R,D,middle,target),(W,D,middle,target)]:
        old = T.B
        images = {x:action(f,x) for x in prev}
        assert set(images.values()) <= curr
        for x in prev:
            assert T.rho(images[x]) == old.mul(old.row(f[:-1]),x)
            for y in prev:
                assert images[old.mul(x,y)] == T.mul(images[x],images[y])
    generators = [carry(B.X(0),(C,M,D)),carry(C.Y((1,2),0),(M,D)),D.Y(R,0)]
    marks = (0,1,2,4,16)
    print('Generators',list(map(triple,generators)))
    small = closure(generators)
    print('Generated',len(small),'of',len(target))
    assert small<=target
    assert set(combinations(marks,3)) <= set(map(triple,small))
    assert set(map(D.d,small)) == set(range(18))
    if len(sys.argv)>1:
        full(M,middle,sys.argv[1]+'.3')
        full(D,target,sys.argv[1]+'.4')
