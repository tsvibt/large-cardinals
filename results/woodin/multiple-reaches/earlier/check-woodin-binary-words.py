# Provenance. Imported 2026-12-31. Source: branch cardinals/woodin-multiple-reaches, commit ec225533b749, path jobs/2026-12-26-woodin-multiple-reaches/earlier/check-woodin-binary-words.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite tests for woodin-binary-words.md. Python 3.10+, standard library only."""
from itertools import combinations, product
from functools import cache
from math import comb
from random import Random


@cache
def position_map(n, block, bit):
    return tuple(i - i % block + (2 * i + bit) % block for i in range(n))


def restrict(x, addresses):
    return bytes(x[i] for i in addresses)


def child(x, bit, block):
    return restrict(x, position_map(len(x), block, bit))


def word_iter(width):
    return map(bytes, product((0, 1), repeat=width))


def embeddings(source, target):
    if source <= target:
        for rest in combinations(range(2, target), source - 2):
            yield (0, 1) + rest


def check_full():
    """Test all increasing anchored injections for the intertwining criterion."""
    cases = 0
    for B, D in product((2, 4, 8), repeat=2):
        for a in range(1, 12 // B + 1):
            for c in range(1, 12 // D + 1):
                valid = 0
                for e in embeddings(a*B, c*D):
                    cases += 1
                    if all(e[position_map(a*B, B, b)[i]] ==
                           position_map(c*D, D, b)[e[i]]
                           for b in (0, 1) for i in range(len(e))):
                        assert all(e[j*B+t] == e[j*B]+t for j in range(a)
                                   for t in range(B))
                        valid += 1
                assert valid == (comb(c-1, a-1) if B == D else 0)
    # Check the connectedness argument on actual word graphs.
    graphs = 0
    for B in (2, 4, 8):
        for c in range(1, 12 // B + 1):
            edges = {w: set() for w in word_iter(c*B)}
            for w in edges:
                for b in (0, 1):
                    u = child(w, b, B)
                    edges[w].add(u)
                    edges[u].add(w)
            seen = set()
            todo = [bytes(c*B)]
            while todo:
                x = todo.pop()
                if x not in seen:
                    seen.add(x)
                    todo.extend(edges[x]-seen)
            assert len(seen) == 2**(c*B)
            graphs += 1
    return cases, graphs


def check_one_child():
    """Check the example, then count all covering possibilities via head patterns."""
    e = lambda w: (0, 1, 4, 5) if w[0] else (0, 1, 2, 3)
    image = set()
    for w in word_iter(6):
        image.update(e(w))
        v = child(w, 0, 2)
        assert e(v) == e(w)
        assert child(restrict(w, e(w)), 0, 2) == restrict(v, e(v))
        for i in range(4):
            assert restrict(w, e(w))[i] == w[e(w)[i]]
    assert len(image) == 6
    w = bytes([0,1,0,0,0,0])
    assert (e(w)[2], e(child(w,1,2))[2]) == (2,4)
    # At B=2 the even-child image repeats each head, so e is constant
    # throughout each head pattern. Use masks to count choices with coverage.
    counts = {0: 1}
    for h in word_iter(3):
        words = [x for x in word_iter(6) if x[::2] == h]
        next_counts = {}
        for emb in embeddings(4, 6):
            if all(restrict(child(w, 0, 2), emb) ==
                   child(restrict(w, emb), 0, 2) for w in words):
                mask = sum(1 << i for i in emb)
                for prev, count in counts.items():
                    key = prev | mask
                    next_counts[key] = next_counts.get(key, 0) + count
        counts = next_counts
    assert counts[63] >= 2**8 - 2
    return sum(counts.values()), counts[63]


@cache
def orbit(B):
    # Each path is represented by the column map it induces within a block.
    nodes = [tuple(range(B))]
    for path in nodes:
        for b in (0,1):
            u = tuple(path[(2*t+b) % B] for t in range(B))
            if u not in nodes:
                nodes.append(u)
    assert len(nodes) == 2*B-1
    return nodes, [[nodes.index(tuple(s[t] for t in u)) for u in nodes]
                   for s in nodes]


def probes(x, B, k, kind):
    if kind == "ones":
        hits = [j + x[j:j+B].index(1) for j in range(0, len(x), B)
                if any(x[j:j+B])]
        return (hits + [0]*k)[:k]
    assert kind == "patterns"
    result = []
    for pattern in word_iter(B):
        hits = [j for j in range(0,len(x),B) if x[j:j+B] == pattern]
        for n in range(k):
            result.extend((hits[n]+t if n < len(hits) else 0)
                          for t in range(B))
    return result


def profile(x, B, k, kind):
    """Complete observable local diagram. Every recorded bit is term-testable.

    The order of S_t p answers at the root is directly observable via C.
    S_s R(S_t p) observes the bit of x_s at p(x_st).
    These and the constant reads determine all terms by induction.
    """
    paths, compose = orbit(B)
    words = [bytes(x[j+t] for j in range(0,len(x),B) for t in s)
             for s in paths]
    choices = [[0,1] + probes(w, B, k, kind) for w in words]
    ranks = {v:i for i,v in enumerate(sorted(set().union(*map(set, choices))))}
    order = bytes(ranks[v] for row in choices for v in row)
    bits = bytes(w[v] for w, row in zip(words, compose)
                 for t in row for v in choices[t])
    return order + bits


def should_lift(a,c,B,k,kind):
    if kind == "ones":
        return a >= min(c,1+k*B)
    if a < c:
        return a >= k*2**B
    return a == c or c > (k-1)*2**B


def check_profiles():
    total = pairs = 0
    for B, k, kind, largest in [
        (2,1,"ones",6), (2,2,"ones",6), (2,3,"ones",7),
        (2,1,"patterns",6), (2,2,"patterns",6),
        (4,1,"ones",3), (4,2,"ones",3), (4,1,"patterns",2)]:
        profiles = {}
        for a in range(1, largest+1):
            profiles[a] = {profile(w,B,k,kind) for w in word_iter(a*B)}
            total += 2**(a*B)
        for a,c in product(profiles, repeat=2):
            # No target observation may be missing from the source.
            actual = profiles[c].issubset(profiles[a])
            assert actual == should_lift(a,c,B,k,kind), (a,c,B,k,kind,actual)
            pairs += 1
    return total, pairs


def compress(x,B,k,kind):
    keep = {0}
    hits = {}
    for i in range(len(x)//B):
        block = x[B*i:B*i+B]
        keys = [block] if kind == "patterns" else [t for t in range(B) if block[t]]
        for token in keys:
            hits[token] = hits.get(token,0)+1
            if hits[token] <= k:
                keep.add(i)
    assert len(keep) <= (1+k*B if kind == "ones" else k*2**B)
    return b''.join(x[B*i:B*i+B] for i in sorted(keep))


def check_compressions():
    rng = Random(411)
    count = 0
    for B, k, kind in product((2,4,8), (1,2,3), ("ones","patterns")):
        # Keep the larger pattern test below 8 bits for runtime.
        if B == 8 and kind == 'patterns':
            continue
        limit = (1+k*B if kind == 'ones' else k*2**B)
        for _ in range(100):
            size = rng.randrange(limit+1, 3*limit+10)
            x = bytes(rng.randrange(2) for _ in range(B*size))
            y = compress(x,B,k,kind)
            assert profile(x,B,k,kind) == profile(y,B,k,kind)
            count += 1
    return count


def check_midpoint():
    @cache
    def worst(m,n):
        # Sizes of the current intervals. The left endpoint is already anchored.
        assert n > m
        if m == 1:
            return 0
        left = m // 2
        depths = []
        for split in range(1,n):
            if split > left:
                depths.append(worst(left,split))
            else:
                depths.append(worst(m-left,n-split))
        return 1 + max(depths)
    for n in range(2,129):
        for m in range(1,n):
            assert worst(m,n) <= (m-1).bit_length()
    return worst.cache_info().currsize


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    print("Anchored injections, connected word graphs:", check_full())
    print("Even-only example, all maps and covering maps:", check_one_child())
    print("Exhaustive word profiles, lift comparisons:", check_profiles())
    print("Seeded compressions:", check_compressions())
    print("Midpoint interval games:", check_midpoint())
