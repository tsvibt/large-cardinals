# Provenance. Imported 2026-12-31. Source: branch cardinals/woodin-replies, commit ec684dfba33f, path jobs/2026-12-26-cardinals-woodin/check-woodin-relay.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for the reply-table relay. Run with Python 3.10 or later."""
from itertools import product


def attacks(tree,k,m,seat):
    """Minimax. Attacker seat 0 is Blue, 1 is Red. A node maps labels to children."""
    def play(t,turn,amount,nreplies):
        if nreplies==m:
            return False
        if turn==seat:
            return any(play(c,1-turn,max(amount,a,nreplies+1-seat),nreplies)
                       for a,c in t.items() if a<=m)
        return all(play(c,1-turn,amount,nreplies+1)
                   for a,c in t.items() if amount>k or a<m)
    return play(tree,0,0,0)


def uv(k,d):
    a,b=0,1
    for _ in range(d):
        a,b=1+b+(k-1)*a,1+k*a
    return a,b


def example(k,d,start,kind):
    width=uv(k,d)[kind]
    assert width>0
    last=start+width-1
    tree={last:{}}
    pos=start
    if d:
        for i in range(1,k+1):
            sub=int(kind==0 and i==1)
            w=uv(k,d-1)[sub]
            if w:
                tree[i]=example(k,d-1,pos,sub)
                pos+=w
    assert pos==last
    return tree


def restrict(tree,N):
    return {a:restrict(c,N) for a,c in tree.items() if a<=N}


def check_two_boards():
    # The two leaves of the public game use different blocks of cuts.
    for k in (2,3):
        u,v=uv(k,2*k)
        trees=[example(k,2*k,k+1,1),example(k,2*k,k+1+v,0)]
        N=k+u+v
        for m in range(k+1,N+1):
            # For every play Red cannot defend.
            assert all(attacks(t,k,m,0) for t in trees)
            # At this cut Blue cannot defend at least one of the plays.
            assert attacks(trees[(m-k-1)//v],k,m,1)
            # On its own, each of the two boards can be defended by Blue.
            assert not attacks(trees[1-(m-k-1)//v],k,m,1)
        one=example(k,2*k,k+1,1)
        for m in range(k+1,k+v+1):
            assert all(attacks(one,k,m,seat) for seat in (0,1))
        print('k',k, 'last bad single board', k+v, 'bad pair through',N)
        if k==2:
            for n in range(k+1,N+1):
                t0,t1=(restrict(t,n) for t in trees)
                for m in range(k+1,n+1):
                    assert attacks(t0,k,m,0) and attacks(t1,k,m,0)
                    assert attacks(t0,k,m,1) or attacks(t1,k,m,1)


def check_output():
    # Check a concrete cap, with the first board allowing one long finite path
    # for every possible opening. Its opponent can only play 1.
    count=0
    k=2
    for m in range(3,11):
        N=m+2
        # Only the attack 1 is legal, so only these tape coordinates matter.
        history=[(1,)*j for j in range(m)]
        for first in range(1,m):
            path=(first,)+(1,)*(first+1)
            for suffix in product((1,2),repeat=m-1):
                word=(first,)+suffix
                if len(path)<m or word!=path[:m]:
                    continue
                f=dict(zip(history,word))
                new={(2,)+s:y for s,y in f.items()}
                # At stage d+1 the receiver reads exactly the d answers.
                def legal(d):
                    p=tuple(new[(2,)+s] for s in history[:d])
                    return p!=path[:d]
                assert not any(legal(d) for d in range(1,m))
                assert m<N
                count+=1
    print('successful first plays checked against all receiver openings:',count)


def check_tree_feedback():
    # An exhaustive family of binary subtrees of height <=3 (root always present).
    def trees(h):
        if h==0:
            yield {()}
            return
        subs=[set()]+list(trees(h-1))
        for left,right in product(subs,repeat=2):
            yield {()} | {(1,)+p for p in left} | {(2,)+p for p in right}
    num=0
    for T in trees(3):
        for word in product((1,2),repeat=4):
            bad=next(j for j in range(1,5) if word[:j] not in T)
            for m in (3,4):
                offered={(2,)+(1,)*i:word[i] for i in range(m)}
                prefix=lambda d: tuple(offered[(2,)+(1,)*i] for i in range(d))
                possible=any(prefix(d) not in T for d in range(1,m))
                assert possible==(bad<m)
                if word[:m] in T:
                    assert not possible
                num+=1
    print('receiver tests on finite trees:',num)



def selector_board(k):
    """The rule at key (2,2). Return all the nodes and the last bad cap."""
    u,v=uv(k,2*k)
    assert u+1==v
    nodes={}
    def make(start,h):
        width=(u+1)*k**h-1
        end=start+width-1
        num=len(nodes)+1
        assert num<start
        nodes[num]=None
        kids={}
        if not h:
            tree=example(k,2*k,start,0)
        else:
            stride=(u+1)*k**(h-1)
            tree={}
            for i in range(1,k+1):
                a=start+(i-1)*stride
                c=make(a,h-1)
                b=nodes[c][1]
                assert 2<=c<a and b==a+stride-2
                kids[i]=c
                tree[i]={1:{a-1:{},1:{start:{}}},
                         2:{c:{},1:{start:{}}}}
                if i<k:
                    tree[i][b+1]={}
        nodes[num]=(start,end,kids,tree)
        return num
    assert make(k+1,k-1)==1
    return nodes,k+v*k**(k-1)-1


def next_ids(tree,k,m,query=2):
    """Enumerate possible replies to query under a successful Blue defense."""
    result=set()
    for i,red in tree.items():
        assert i<m and query in red
        for val,tail in red[query].items():
            trial={i:{**red,query:{val:tail}}}
            if not attacks(trial,k,m,1):
                result.add(val)
    return result


def check_selector():
    for k in (2,3):
        nodes,N=selector_board(k)
        for s in range(1,k+1):
            assert not attacks(nodes[s][3],k,N,1)  # reset at every link
        for a,b,kids,tree in nodes.values():
            # Red cannot defend, also when the private choice selects
            # a node outside the block of the current cut.
            for m in range(k+1,N+1):
                assert attacks(tree,k,m,0)
                if kids and a<=m<=b:
                    expected={c for c in kids.values()
                              if nodes[c][0]<=m<=nodes[c][1]}
                    assert next_ids(tree,k,m)==expected
                    swap={i:{**r,1:r[2],2:r[1]} for i,r in tree.items()}
                    assert next_ids(swap,k,m,query=1)==expected
        # Test the full chain of forced states for every possible cut.
        gaps=leaves=0
        for m in range(k+1,N+1):
            state=1
            for _ in range(k):
                a,b,kids,tree=nodes[state]
                assert a<=m<=b
                if not kids:
                    assert attacks(tree,k,m,1)
                    leaves+=1
                    break
                ids=next_ids(tree,k,m)
                if not ids:
                    assert attacks(tree,k,m,1)
                    gaps+=1
                    break
                assert len(ids)==1
                state=next(iter(ids))
            else:
                raise AssertionError("a defense passed the full chain")
        assert leaves+gaps==N-k and gaps==k**(k-1)-1
        print('k',k,'bad cap',N,'states',len(nodes),'leaf failures',leaves,
              'gap failures',gaps)



def check_word_timing():
    """Compare the writer, path game and delayed check in the word version.

    Prefix membership is scheduled at rounds 2*n+1, input at 2*n+2.
    Only a finite sample of the enumeration needs to be tested here.
    """
    from random import Random
    rng=Random(517)
    tested=0
    rejected=0
    for m in range(4,16):
        for _ in range(400):
            # Bits numbered starting from 1, with a dummy slot 0.
            a=[0]+[rng.randrange(2) for _ in range(m)]
            # Writer's move t becomes letter t-1, indexed here from 1.
            writer=[None]+[1+(a[(t-2)//2] if t>=4 and t%2==0 else 0)
                          for t in range(2,m+1)]
            # Unconstrained later entries can have any value.
            writer.extend([7,8,9])
            path=[None]+[rng.randrange(1,4) for _ in range(m-1)]
            sent=path+[9,8,7]
            # Choose nested nodes on the proposed path, with occasional
            # alterations and permuted disclosure times.
            lengths=list(range(1,(m-2)//2+1))
            rng.shuffle(lengths)
            bits={}
            for n,ell in enumerate(lengths,1):
                target=a[1:ell+1]
                if rng.randrange(3)==0:
                    target[-1]^=1
                branch=path[1:ell+1]
                if rng.randrange(3)==0:
                    branch[-1]+=1
                bits[2*n+1]=(ell,target,branch,rng.randrange(2))
            # Path game's first rejection time using the actual writer word.
            first=m+1
            for t in range(2,m+1):
                for time,(ell,x,y,ok) in bits.items():
                    if ok or time>t or 2*ell+2>t:
                        continue
                    read=[int(writer[2*i+1]==2) for i in range(1,ell+1)]
                    if x==read and y==path[1:ell+1]:
                        first=min(first,t)
            # Receiver tests the FULL set of legal error claims. It has
            # access to the public bits, not the actual writer's word.
            for d in range(1,m):
                has_error=False
                for time,(ell,x,y,ok) in bits.items():
                    if time<=d and 2*ell+2<=d and not ok:
                        has_error |= x==a[1:ell+1] and y==sent[1:ell+1]
                assert has_error==(first<=d)
                if first>m:
                    assert not has_error
                rejected+=int(has_error)
                tested+=1
    assert rejected>0
    print('word checks at cuts 4 to 15:',tested,'true error claims:',rejected)


if __name__=='__main__':
    check_word_timing()
    check_selector()
    check_two_boards()
    check_output()
    check_tree_feedback()
    for k in range(2,7):
        u,v=uv(k,2*k)
        print(k, k+v+1, k+u+v+1, k+v*k**(k-1))
