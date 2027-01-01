# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-strategy-integration.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Small independent tests for integrating-strategies.md. Python 3.10+."""
from functools import cache
from itertools import combinations
from random import Random

rng = Random(241226)

def subsets(n, k):
    return tuple(map(frozenset, combinations(range(n), k)))

def submasks(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y-1) & x

def last_gap(d, s, h):
    # Each placement is represented by its s occupied gaps, after padding.
    placements = subsets(d, min(s,d))
    demand = [sum(1<<j for j,p in enumerate(placements) if i in p)
              for i in range(d)]
    @cache
    def wins(remaining, steps):
        if not steps:
            return all(remaining & mask for mask in demand)
        return all(wins(a, steps-1) or wins(remaining ^ a, steps-1)
                   for a in submasks(remaining))
    return wins((1 << len(placements))-1, h)

def capacity(tree, gaps=1):
    needs = [0]*gaps
    for i, child in tree.items():
        c = capacity(child, gaps+1)
        c[i:i+2] = [c[i]+1+c[i+1]]
        needs = list(map(max,needs,c))
    return needs

def exact(tree, n):
    # Brute-force both sides of every possible test after each insertion.
    def win(node, possible):
        for gap, child in node.items():
            nxt = [a[:gap]+(x,)+a[gap:] for a in possible
                   for x in range(a[gap-1]+1 if gap else 0,
                                  a[gap] if gap<len(a) else n)]
            if not nxt:
                return False
            if not child:
                continue
            full = (1<<len(nxt))-1
            @cache
            def after(mask):
                return bool(mask) and win(child, [x for i,x in enumerate(nxt)
                                                  if mask>>i & 1])
            for left in range((full+1)//2):
                if not (after(left) or after(full^left)):
                    return False
        return True
    return win(tree, [()])

def records(tree):
    # For minima, each edge to a new record needs the largest final
    # distance from the new record to its predecessor, including the top.
    def distance(node, index, start=0):
        return max([index-start] + [distance(child,index+int(i<=index),start+int(i<=start))
                              for i,child in node.items()])
    costs = [0]
    for i,child in tree.items():
        cost = records(child)
        if not i:
            cost += distance(child,1)
        costs.append(cost)
    return max(costs)

def leftmost_exact(tree,n):
    # Query each subset of the alphabet, updating the allowed labels for
    # each record minimum. All inserted points are included at leaf check.
    full = (1<<n)-1
    def win(node,masks):
        if not node:
            top = -1
            for mask in masks:
                valid = mask & ~((1<<(top+1))-1)
                if not valid:
                    return False
                top = (valid & -valid).bit_length()-1
            return True
        for i,child in node.items():
            row = masks[:i]+(full,)+masks[i:]
            @cache
            def ok(y):
                return bool(y) and win(child,(y,)+row[1:])
            if any(not(ok(y) or ok(row[0]^y)) for y in submasks(row[0])):
                return False
        return True
    return win(tree,())

def trees(depth, gaps=1):
    if not depth:
        yield {}
        return
    # Independent choices of no child or an arbitrary subtree in each gap.
    from itertools import product
    for row in product([None, *trees(depth-1, gaps+1)], repeat=gaps):
        yield {i:c for i,c in enumerate(row) if c is not None}

def compress(d, u, reps, colors):
    vertices = subsets(d,u)
    def lookup(a,b):
        union = a|b
        return reps[union | frozenset(sorted(set(range(d))-union)[:2*u-len(union)])]
    def edge(a,b):
        return colors[lookup(a,b)]
    left, right = set(vertices), set(vertices)
    centers = [[],[]]
    if len(set(reps.values()))==1:
        x = next(iter(reps.values()))
        assert all(v<=x for v in vertices)
        return {v:x for v in vertices},colors[x]
    while left and right:
        # Try rows and columns alternately until one covers half.
        from itertools import zip_longest
        for a,b in zip_longest(right,left):
            if a is not None and 2*sum(edge(a,w)==0 for w in left)>=len(left):
                centers[0].append(a)
                left = {w for w in left if edge(a,w)!=0}
                break
            if b is not None and 2*sum(edge(b,w)==1 for w in right)>=len(right):
                centers[1].append(b)
                right = {w for w in right if edge(b,w)!=1}
                break
        else:
            raise AssertionError("no center")
    answer = int(bool(left))
    chosen = centers[answer]
    ids = {v:next(i for i,a in enumerate(chosen) if edge(v,a)==answer)
           for v in vertices}
    assert sum(i+1 for i in ids.values())<=2*len(vertices)
    assert len(chosen)<=len(vertices).bit_length()
    # Decoding uses only indices, centers, and the previous representatives.
    new = {v:lookup(v,chosen[i]) for v,i in ids.items()}
    assert all(v<=p and colors[p]==answer for v,p in new.items())
    return new,answer

if __name__ == '__main__':
    # Direct minimax on shared responder states. Each mask in histories is
    # the surviving board for one possible prior history. The responder
    # must give the same answer to every history in the state.
    for h in (2,3):
        m = 2**(h-1)
        size = 2*m+1
        full = (1<<size)-1
        @cache
        def shared(histories,steps):
            if min(a.bit_count() for a in histories)<2:
                return False
            if not steps:
                return True
            # Points outside the union never affect any history.
            possible = 0
            for a in histories:
                possible |= a
            for cut in submasks(possible):
                if not any(shared(tuple(a & b for a in histories),steps-1)
                           for b in (cut,possible^cut)):
                    return False
            return True
        # At minimum size all pairs are isomorphic up to overlap.
        first = (1<<(m+1))-1
        for shift in range(m+1):
            second = first << shift
            assert shared((first,second),h-1)==(shift==0)
        print('Checked every overlap of two minimum first sides at horizon',h)
        shared.cache_clear()
    count = 0
    for d in range(1,6):
        for s in range(d+1):
            for h in range(5):
                assert last_gap(d,s,h) == (s>=min(d,2**h))
                count += 1
    print('Last-gap minimax tests:',count)
    count = 0
    for tree in trees(3):
        for n in range(6):
            assert exact(tree,n)==(n>=capacity(tree)[0])
            count += 1
    print('Insertion tree / label-count pairs:',count)
    count = 0
    for tree in trees(3):
        for n in range(7):
            assert leftmost_exact(tree,n)==(n>=records(tree))
            count += 1
    print('Leftmost-only tree / label-count pairs:',count)
    def all_orders(gaps,depth):
        if not depth:
            return {}
        child = all_orders(gaps+1,depth-1)
        return dict.fromkeys(range(gaps),child)
    for depth in range(1,8):
        t = all_orders(1,depth)
        assert records(t) == depth*(depth+1)//2
        assert capacity(t)[0] == 2**depth-1
    print('Both recurrences agree with closed forms through depth 7')
    p = subsets(6,4)
    for mask in range(1<<len(p)):
        compress(6,2,{x:x for x in p},{x:(mask>>i)&1 for i,x in enumerate(p)})
    print('First cuts for 6 gaps and 4 spares:',1<<len(p))
    for d,h in [(7,2),(11,3),(13,3),(16,4)]:
        p = subsets(d,2**h)
        for _ in range(10):
            reps = {x:x for x in p}
            survivors = set(p)
            for i in reversed(range(h)):
                colors = {x:rng.randrange(2) for x in p}
                reps,bit = compress(d,2**i,reps,colors)
                survivors = {x for x in survivors if colors[x]==bit}
                assert set(reps.values())<=survivors
            assert set.union(*map(set,survivors))==set(range(d))
        print('10 multistage runs passed for',d,'gaps and',h,'tests')
