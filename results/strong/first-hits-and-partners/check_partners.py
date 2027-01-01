# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check_partners.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite graph checker for first-hits-and-partners.md, section 1.
Python 3.10+, no dependencies. Ordered vertices are the column indices.
This is for small examples. The number of table expressions grows rapidly.
"""

def check(height, columns, levels, h, s):
    n = height
    V = set(range(len(columns)))
    X = list(map(set, levels))
    C = list(map(set, columns))
    if n < 1 or len(X) != 2*n+2 or X[-1] != V:
        raise ValueError("height")
    if not (h < s and {h, s} <= X[0] and all(A <= B for A,B in zip(X,X[1:]))):
        raise ValueError("marks or nested lists")
    if not all(c <= set(range(i)) for i,c in enumerate(C)):
        raise ValueError("order")
    if C[s] != set(range(s)):
        raise ValueError("source cut")
    chain = sorted(C[h])
    if any(x not in C[y] for y in chain for x in chain if x<y):
        raise ValueError("chain")
    last = 0
    for U in X:
        now = sorted(C[h] & U)
        if now != chain[:len(now)] or len(now) <= last:
            raise ValueError("prefix")
        last = len(now)

    N = [c | {i} for i,c in enumerate(C)]
    W = [{x for x in V if all(y<a for y in C[x])} for a in V]
    E = frozenset((x,y) for y in V for x in C[y])
    local = {E}
    reports = []

    # Recompute for each stage so every table is available at its first use.
    # Only merge tables of the same depth and local/nonlocal flag. Check
    # witnesses for every search before merging its output with another one.
    for i in range(n):
        old, new = X[i:i+2]
        for x in old:
            for y in old:
                if x != y and not (C[x]^C[y]) & new:
                    raise ValueError(("difference",i,x,y))
                if x not in W[y] and not any(t>=y for t in C[x] & new):
                    raise ValueError(("tail",i,x,y))
        bydepth = [{(E,True)}]
        for d in range(1,n+1):
            outputs = set()
            U, Z = X[2*n+1-d:2*n+3-d]
            for a in range(d):
                for b in range(d):
                    if max(a,b)+1 != d:
                        continue
                    for A,la in bydepth[a]:
                        for B,lb in bydepth[b]:
                            rev = frozenset((x,y) for x in U for y in U
                                            if (x,y) not in A or (y,x) not in B)
                            outputs.add((rev,la and lb))
                            for center in ["local","all",*sorted(old)]:
                                entries = set()
                                for x in U:
                                    for y in U:
                                        H = Z if center=="all" else Z & N[y if center=="local" else center]
                                        zset = {z for z in H if (x,z) in A and (z,y) in B}
                                        if zset:
                                            entries.add((x,y))
                                            if x in old and y in old and not (zset & new):
                                                raise ValueError(("search",i,d,x,y,center))
                                outputs.add((frozenset(entries),la and lb and center=="local"))
            bydepth.append(outputs)
        local.update(A for layer in bydepth for A,l in layer if l)
        tables = {A for layer in bydepth for A,_ in layer}
        chosen = set()
        for A in tables:
            first = {x:min(y for y in X[n+1] if (x,y) in A)
                     for x in X[n] if any((x,y) in A for y in X[n+1])}
            if any(first[x] not in new for x in old if x in first):
                raise ValueError(("first",i))
            for a in old:
                candidates = new.copy()
                for j in range(i,n):
                    hits = {first[x] for x in W[a] & X[j+1] if x in first}
                    candidates = {b for b in candidates if C[b] & X[j] == hits & X[j]}
                if not candidates:
                    raise ValueError(("collect",i,a,first))
                chosen.add(min(candidates))

        def move(p,u):
            for j in range(i,n):
                domain = {x for x in X[j] if x<=u}
                f = {}
                for x in domain:
                    if x<s:
                        f[x] = x
                    else:
                        partners = {y for z in N[p] & X[j+1] if x in C[z]
                                    for y in C[z] & X[j+1] if x!=y}
                        if len(partners)!=1:
                            return False
                        f[x] = next(iter(partners))
                if not domain <= C[f[s]]:
                    return False
                if any(((x,y) in A) != ((f[x],f[y]) in A)
                       for A in local for x in domain for y in domain):
                    return False
            return True

        moves = {}
        for u in sorted(x for x in old if x>=s):
            moves[u] = sorted(p for p in new if move(p,u))
            if not moves[u]:
                raise ValueError(("move",i,u))
        reports.append(dict(stage=i, available=len(tables), local=len(local),
                            collection_vertices=sorted(chosen), moves=moves))
    return reports


def example():
    columns = [set(range(k)) for k in range(10)] + [{8,9},{10}]
    levels = [{0,6,8}, set(range(12))-{3,4,5}, set(range(12))-{5}, set(range(12))]
    return 1, columns, levels, 6, 8


if __name__ == "__main__":
    print("Pass",check(*example()))
    for name in ("partner","late","source","chain"):
        height, columns, levels, h, s = example()
        if name == "partner":
            columns[10] = {8}
        elif name == "late":
            levels[1].remove(11)
        elif name == "source":
            columns[8].discard(3)
        else:
            columns[4].discard(2)
        try:
            check(height,columns,levels,h,s)
        except ValueError as err:
            print("Rejected",name,err)
        else:
            raise AssertionError(name)
