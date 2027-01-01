# Provenance. Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/unf_tensor.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Verify the one-step construction on the two confluent examples, with labels."""
from comparisons import closure, critical


def check(generators, b):
    old, product, _ = closure(generators)
    nf = []
    for y in range(b+1):
        roots = {nf[x] for f in old for x,z in enumerate(f) if z == y and x < y}
        assert len(roots) <= 1
        nf.append(next(iter(roots)) if roots else y)
    assert all(critical(f) < len(f)-1 and f[-1] < b for f in old)
    n = b+1
    zero = [y for y in range(n) if nf[y] == 0]
    F = ('F',)
    rows = {F: tuple(n*i for i in range(n))}
    for r in old:
        for s in range(b):
            rows['V',s,r] = tuple(range(s*n)) + tuple(s*n+y for y in r)
        prefix = tuple(m*n+i for m in r[:-1] for i in range(n))
        for d in zero:
            rows['H',r,d] = prefix + (r[-1]*n+d,)

    def multiply(f,g):
        if f == F:
            assert g[:2] == ('V',0)
            return 'H',g[2],0
        assert g != F
        kind,a,z = f
        other,c,w = g
        if kind == 'H':
            if other == 'H':
                return 'H',product[a,c],w
            return 'V',a[c],w
        if other == 'V':
            return g if c < a else ('V',a,product[z,w])
        return g if c[-1] < a else ('H',c,z[w])

    color = [nf[i] or nf[m] for m in range(n) for i in range(n)]
    C = {f:critical(r) for f,r in rows.items()}
    A = {f:len(r)-1 for f,r in rows.items()}
    B = {f:r[-1] for f,r in rows.items()}
    mul = {f:{} for f in rows}
    for f,r in rows.items():
        assert all(x < y for x,y in zip(r,r[1:]))
        assert C[f] < A[f] < r[C[f]]
        assert all(color[x] == color[y] for x,y in enumerate(r))
        for g,s in rows.items():
            if B[g] >= A[f]:
                continue
            h = multiply(f,g)
            mul[f][g] = h
            assert (C[h],A[h],B[h]) == (r[C[g]],r[A[g]],r[B[g]])
            assert all(rows[h][r[i]] == r[y] for i,y in enumerate(s))
            if B[g] < C[f]:
                assert h == g
        assert len(set(mul[f].values())) == len(mul[f])

    triples = 0
    for f in rows:
        for g,h in mul[f].items():
            for k,t in mul[g].items():
                assert mul[f][t] == mul[h][mul[f][k]]
                triples += 1
    core = {F} | {('V',0,r) for r in old}
    while True:
        new = {h for f in core for g,h in mul[f].items() if g in core}
        if new <= core:
            break
        core.update(new)
    points = set(range(n))
    while True:
        images = {rows[f][x] for f in core for x in points if x <= A[f]}
        if images <= points:
            break
        points.update(images)
    roots = points - {rows[f][x] for f in core for x in points if C[f] <= x <= A[f]}
    assert roots == set(nf)
    assert all({A[f],B[f],C[f]} <= points for f in core)
    print(f'b={b}, {len(rows)} labels, {triples} triples, '
          f'{len(core)} generated labels, {len(points)} retained points, roots {sorted(roots)}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    check([(2,3),(6,7,8,9,10),(0,5,6,11,12),(0,1,8,9,10),(0,1,2,9,10)],13)
    check([(2,3),(0,1,2,5,6),(0,7,8,15,16),(8,9,10,11,12),(0,1,10,11,12)],17)
