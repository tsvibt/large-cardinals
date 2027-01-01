# Provenance. Imported 2026-12-31. Source: branch cardinals/two-history-copying, commit ca70cfa997c5, path jobs/2026-12-27-two-history-copying/check-ABBA-delays.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for the ABBA delay calculation. Run Python 3.10+ with assertions on.

0 denotes a D draw, +i a high measure at the ith D draw, and -i a low
measure at that draw. In each tier indices increase in their natural order.
High and low draws do not supply any later indices in these examples.
No assertion in this program simulates a forcing extension or an ultrapower.
"""
from itertools import product, combinations

B = (0,)


def build(m, delays):
    assert m >= 1 and all(0 < k < m for k in delays)
    t = [0]*m
    saved = []
    for j in range(1, m+1):
        t.append(j)
        if m-j in delays:
            t.append(0)
            saved.append(m+len(saved)+1)
    return tuple(t + [-i for i in reversed(saved)])


def priority(t, labels):
    if not t:
        return (1, 0)
    return (0 if t < 0 else 2, labels[abs(t)])


def emit(token, labels, new):
    if not token:
        labels.append(new)
        return 0
    return labels[abs(token)] * (1 if token > 0 else -1)


def append_tail(out, seq, labels, clock):
    for token in seq:
        clock += token == 0
        out.append(emit(token, labels, clock))
    return clock


def merge(s, t, insert=None):
    """Comparison or copied point, independently of the delay formulas."""
    i = j = clock = 0
    out = []
    a, b = [None], [None]
    while i < len(s) and j < len(t):
        x = priority(s[i], a)
        y = priority(t[j], b)
        clock += min(x, y)[0] == 1
        if x <= y:
            sym = emit(s[i], a, clock)
            i += 1
        if y <= x:
            sym = emit(t[j], b, clock)
            j += 1
        out.append(sym)
    if insert is None:
        return (i < len(s)) - (j < len(t))
    if i == len(s):
        clock = append_tail(out, insert, [None], clock)
        append_tail(out, t[j:], b, clock)
    return tuple(out)


def moves(graph, original, point):
    return merge(merge(graph, point, original), point) > 0


def expand(word, a):
    out = []
    clock = 0
    for ch in word:
        clock = append_tail(out, a if ch == 'A' else B, [None], clock)
    return tuple(out)


def key(w):
    return (w.count('A'), *map(len, w.split('A')))


def signed_words(n,d=0):
    if n==0:
        yield ()
        return
    for j in range(-d,d+1):
        for tail in signed_words(n-1,d+int(j==0)):
            yield (j,)+tail


def all_shapes():
    total = with_high = probes = 0
    for n in range(1,8):
        for a in signed_words(n):
            total += 1
            assert merge(a, (0,)+expand_shift(a,1)) < 0
            if max(a) == 0:
                continue
            with_high += 1
            seen_zero = False
            hits = 0
            for k in range(1,n+3):
                p = moves((0,)*k, B, a)
                q = moves(a,B, (0,)*k+expand_shift(a,k))
                assert not (seen_zero and p), (a,k)
                seen_zero |= not p
                assert not (q and not p), (a,k)
                hits += int(q)
                probes += 2
            assert hits < sum(i>0 for i in a)
    print('arbitrary signed words',total,'with high steps',with_high,'bits',probes)


def delays_test():
    families = probes = runs = 0
    for m in range(1, 11):
        for mask in range(1 << (m-1)):
            selected = {j for j in range(1,m) if mask & (1 << (j-1))}
            a = build(m, selected)
            assert moves(B, B, a) == (m >= 2)
            for k in range(1, m+4):
                assert moves((0,)*k, B, a) == (k < m)
                runs += 1
                assert moves(a, B, (0,)*k + expand_shift(a,k)) == (k in selected), (m,mask,k)
                probes += 1
            families += 1
    print('families', families, 'delay bits', probes, 'run bits', runs)


def expand_shift(t, shift):
    return tuple((i+shift if i > 0 else i-shift if i < 0 else 0) for i in t)


def word_test():
    pairs = initial = 0
    words = [''.join(t) for n in range(6) for t in product('AB', repeat=n)]
    for m in range(1,7):
        for mask in range(1 << (m-1)):
            a = build(m,{j for j in range(1,m) if mask & (1 << (j-1))})
            codes = {w: expand(w, a) for w in words}
            for u, v in combinations(sorted(words, key=key), 2):
                assert merge(codes[u],codes[v]) < 0, (a,u,v)
                pairs += 1
            for q in words:
                assert moves(B, B, expand('A'+q,a)) == (m>=2)
                assert moves(B, a, expand('A'+q,a))
                assert moves(B, B, expand('B'+q,a))
                assert moves(B, a, expand('B'+q,a))
                initial += 4
    print('word comparisons', pairs, 'first-row bits', initial)


def synchronized(traces):
    """Greedy simultaneous run recording the actual times of high symbols."""
    step = [0]*len(traces)
    labels = [[None] for _ in traces]
    high = [[] for _ in traces]
    time = 0
    while True:
        ready = [(priority(t[step[h]],labels[h]),h)
                 for h,t in enumerate(traces) if step[h]<len(t)]
        if not ready:
            return high
        p = min(ready)[0]
        time += 1
        for q,h in ready:
            if q != p:
                continue
            if p[0] == 1:
                labels[h].append(time)
            if p[0] == 2:
                high[h].append(time)
            step[h] += 1


def packing_test():
    # For every r, the last high of each of the first r translates must
    # meet an earlier high of the final one in this extremal example.
    for r in range(1,101):
        a = build(r+1, set(range(1,r+1)))
        runs = synchronized([expand('B'*i+'A',a) for i in range(r+1)])
        assert [h[-1] for h in runs] == runs[-1]
    print('simultaneous sharpness checks', 100)


if __name__ == '__main__':
    assert __debug__
    delays_test()
    word_test()
    packing_test()
    all_shapes()
