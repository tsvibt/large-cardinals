# Provenance. Imported 2026-12-31. Source: branch cardinals/woodin-replies, commit ec684dfba33f, path jobs/2026-12-26-cardinals-woodin/check-woodin-duels.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Independent finite checks for the Woodin duels research note. Python 3.10+."""
from itertools import combinations, product
from random import Random

# A node is a dictionary of edge label -> child.  {} is a leaf.
def can_attack(tree, attacker, schedule):
    """Can the designated attacker force failure?  Player 0 moves first."""
    def solve(node, turn, used, norm):
        if turn == attacker:
            if used >= schedule[-2]:
                return False
            return any(a <= schedule[-2] and
                       solve(child, 1-turn, used+1, max(norm, used+1, a))
                       for a, child in node.items())
        # Universal quantifier over allowed replies. No legal reply loses.
        cap = next(b for a,b in zip(schedule, schedule[1:]) if norm <= a)
        return all(solve(child, 1-turn, used, norm)
                   for a, child in node.items() if a < cap)
    return solve(tree, 0, 0, 0)


def counts(k, depth):
    # (W, U, V), where U needs the mover to attack below the interval,
    # and V needs the other player to attack below the interval.
    w,u,v = 1,0,1
    for _ in range(depth):
        u,v = 1+v+(k-1)*u, 1+k*u
        w = max(u,v)
    return w,u,v


def extremal(k, d, start, kind):
    """Realize the interval of the specified size. Never call on an empty U."""
    _,u,v = counts(k,d)
    length = u if kind == 'U' else v
    assert length >= 1
    top = start+length-1
    node = {top:{}}
    pos = start
    if d:
        for a in range(1,k+1):
            child_kind = 'V' if kind == 'U' and a == 1 else 'U'
            size = counts(k,d-1)[1 if child_kind == 'U' else 2]
            if size:
                node[a] = extremal(k,d-1,pos,child_kind)
                pos += size
    assert pos == top
    return node


def all_profiles(k, number, depth):
    """Exact enumeration up to domination, using all terminal large thresholds.
    A mask records the cuts won by an attacker. No capacity recurrence used.
    """
    universe = (1 << number)-1
    thresholds = [((universe << i) & universe, (1<<(i+1))-1)
                  for i in range(number)] + [(0,universe)]
    profiles = set(thresholds)
    def maximal(profiles):
        result = []
        for l,r in sorted(profiles,key=lambda p:p[0].bit_count()+p[1].bit_count(),reverse=True):
            if not any(l & ~a == 0 and r & ~b == 0 for a,b in result):
                result.append((l,r))
        return set(result)
    profiles = maximal(profiles)
    for _ in range(depth):
        extended = set(thresholds)
        for _ in range(k):
            extended = maximal(extended | {(a | r,b & l)
                                for a,b in extended for l,r in profiles})
        profiles = extended
    return profiles


def check_profiles():
    tested = 0
    for k in range(1,5):
        for depth in range(min(2*k,4)+1):
            w,u,v = counts(k,depth)
            for n in range(1,min(9,w+2)+1):
                profiles = all_profiles(k,n,depth)
                full = (1<<n)-1
                assert ((full,full) in profiles) == (n <= w)
                assert any(a==full and b& (full-1) == full-1 for a,b in profiles) == (n-1 <= u)
                assert any(b==full and a& (full-1) == full-1 for a,b in profiles) == (n-1 <= v)
                tested += 1
    return tested


def check_trees():
    tested=0
    for k in range(1,4):
        w = counts(k,2*k)[0]
        tree = extremal(k,2*k,k+1,'V')
        N = k+w+1
        for m in range(k+1,N):
            assert all(can_attack(tree,who,(k,m,N)) for who in (0,1))
            tested += 1
        print('k =', k, 'last bad N =',N,'first good N =',N+1)
    return tested


def check_independent():
    # On a fixed tree verify the same test by searching for a full response
    # table on strings of attacker moves. Keep the least cut obtained so far.
    rng = Random(7)
    def random_node(N,depth):
        if not depth:
            return {}
        return {a: random_node(N,depth-1)
                for a in rng.sample(range(1,N),rng.randrange(0,min(4,N)))}
    def defends(tree,defender,s):
        def reply(node, history):
            size=max((len(history),)+history)
            cap=min(b for a,b in zip(s,s[1:]) if a>=size)
            return any(label<cap and ask(child,history) for label,child in node.items())
        def ask(node,history):
            if len(history)==s[-2]:
                return True
            return all(reply(child,history+(label,)) for label,child in node.items()
                       if label<=s[-2])
        return (reply if defender==0 else ask)(tree,())
    total=0
    for N in range(3,9):
        for _ in range(30):
            tree=random_node(N,2*N-2)
            for k in range(1,N):
                for h in range(1,min(4,N-k)+1):
                    for cuts in combinations(range(k+1,N),h-1):
                        s = (k,)+cuts+(N,)
                        for a in (0,1):
                            assert can_attack(tree,a,s) != defends(tree,1-a,s)
                            total+=1
    return total


def check_public():
    # Paths (1) and (b,1) versus a path (b).
    # Blue moves first on the first path. Red moves second on the second.
    for N in range(4,25):
        for m in range(2,N):
            for b in range(2,N):
                tree = {1:{b:{}}, b:{b:{1:{}}}}
                s=(1,m,N)
                assert can_attack(tree,0,s)
                assert can_attack(tree,1,s)==(b==m)
    # Check pointwise quantifier duality on arbitrary tiny tables.
    cases=0
    for n in range(1,4):
        for cells in product((1,2,3),repeat=n*n):
            red=all(any(cells[i*n+j]&1 for i in range(n)) for j in range(n))
            blue=all(any(cells[i*n+j]&2 for j in range(n)) for i in range(n))
            assert red or blue
            cases+=1
    return cases


def check_table_coloring():
    """Check the four-block coloring on small sequences of table codes."""
    def color(block):
        values = list(block)
        out = []
        for _ in range(3):
            signs = [(u>v)-(u<v) for u,v in zip(values,values[1:])]
            out.append(tuple(signs))
            if not signs[0] or len(set(signs))>1:
                break
            values = [(u^v).bit_length()-1 for u,v in zip(values,values[1:])]
            if len(values)==1:
                out.append(values[0])
        return tuple(out)
    colors = {t:color(t) for t in product(range(10),repeat=4)}
    for a in product(range(10),repeat=5):
        assert (colors[a[:4]]==colors[a[1:]]) == (len(set(a))==1)
    return 10**5


if __name__=='__main__':
    print('Intervals checked on explicit games:',check_trees())
    print('Small profile spaces checked:',check_profiles())
    print('Direct minimax / reply-table comparisons:',check_independent())
    print('Pointwise tables checked:',check_public())
    print('Two-pass thresholds:',[k+2+counts(k,2*k)[0] for k in range(1,8)])
    print('Five-block color comparisons:',check_table_coloring())
