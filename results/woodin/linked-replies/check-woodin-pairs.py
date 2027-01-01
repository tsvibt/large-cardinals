# Provenance. Imported 2026-12-31. Source: branch cardinals/woodin-replies, commit ec684dfba33f, path jobs/2026-12-26-cardinals-woodin/check-woodin-pairs.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Checks for PAIRS.md. Run with Python 3.10+ and assertions enabled.

The finite tests do not verify descriptive set theory or forcing.
"""
from itertools import combinations_with_replacement, permutations, product


def check_implications():
    # Encode literal (x,i) by 2*x+i. Its negation is p^1.
    n = 3
    literals = range(2*n)
    possible = [(2*x+i, 2*y+i) for i in (0,1)
                for x,y in combinations_with_replacement(range(n),2)]
    assignments = [{2*x+bit for x,bit in enumerate(bits)}
                   for bits in product(range(2), repeat=n)]
    valid_instances = orders = 0
    for mask in range(1 << len(possible)):
        clauses = [pair for j,pair in enumerate(possible) if mask >> j & 1]
        models = [a for a in assignments
                  if all(p not in a or q not in a for p,q in clauses)]
        reach = [{p} for p in literals]
        for p,q in clauses:
            reach[p].add(q^1)
            reach[q].add(p^1)
        for t in literals:
            for p in literals:
                if t in reach[p]:
                    reach[p].update(reach[t])
        inconsistent = any((p^1) in reach[p] and p in reach[p^1]
                           for p in literals)
        assert inconsistent == (not models)
        if not models:
            continue
        valid_instances += 1

        def compatible(a):
            return not any((q^1) in reach[p] for p in a for q in a)

        # For these finite 2-clause instances check all sets of literals,
        # including sets assigning both colors at a point.
        for b in range(1 << (2*n)):
            subset = {p for p in literals if b >> p & 1}
            assert compatible(subset) == any(subset <= a for a in models)
            if compatible(subset):
                assert compatible(set().union(*(reach[p] for p in subset)))

        def select(upsets):
            chosen = set()
            for upset in upsets:
                assert compatible(upset)
                chosen.update(p for p in upset if (p^1) not in chosen)
            assert chosen in models

        # Test every priority order of the nonconflicting singletons.
        viable = [p for p in literals if compatible({p})]
        for order in permutations(viable):
            select([reach[p] for p in order])
            orders += 1
        # A cover by larger compatible pieces, as in the note.
        for i in (0,1):
            pieces = [a for a in models if all(p % 2 == i for p in a)]
            pieces += [reach[p] for p in viable]
            select(pieces)

    print(f"Pair systems: {1 << len(possible)}, satisfiable: {valid_instances}, "
          f"priority orders checked: {orders}")


def check_transfer():
    # We use two public symbols (a subalphabet of the four bit pairs).
    # The forbidden set depends only on the second column, so the first
    # column is inconclusive. Test every such ternary relation.
    k, h = 3, 3
    alphabet = (0,1)
    columns = list(product(alphabet, repeat=h))
    symbols = [s for d in range(1,h) for s in product(alphabet, repeat=d)]
    code = {s:k+1+j for j,s in enumerate(symbols)}
    decode = {v:s for s,v in code.items()}
    largest = max(code.values())

    def survives(plays, bad, m, start, through):
        # Forced outputs do not depend on the opening d. At each link
        # check all possible d and only propagate if there is a witness.
        w = [start] * (m-1)
        for x in plays[:through]:
            prior = [decode.get(letter, ()) for letter in w]
            messages = [s + (bit,) for s,bit in zip(prior,x)]
            answers = [code[t[-(h-1):]] for t in messages]
            if any(y >= m for y in answers[:k]):
                return False  # strict early bound
            def passed(d):
                if any(len(s)<h-1 for s in prior[:d]):
                    return True
                return d>=2 and messages[1] not in bad
            if not any(passed(d) for d in range(1,m)):
                return False
            w = answers
        return True

    checks = 0
    for mask in range(1 << len(columns)):
        bad = {t for j,t in enumerate(columns) if mask >> j & 1}
        for col in columns:
            plays = [[1-b, b] + [0]*largest for b in col]
            for start in range(1,k+1):
                assert survives(plays,bad,largest+1,start,h-1)
                for m in range(k+1,largest+2):
                    passed = survives(plays,bad,m,start,h)
                    if col in bad:
                        assert not passed
                    if m==largest+1:
                        assert passed == (col not in bad)
                    checks += 1
    print(f"Triple relations: {1 << len(columns)}, tests by tuple, start and cut: {checks}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Remove -O so the checks run")
    check_implications()
    check_transfer()
