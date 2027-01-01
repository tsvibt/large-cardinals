# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-2/probes.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run alongside check.py with Python 3.9+ and assertions enabled."""
from check import classical, N, M, NEW, SEEDS, generate, level

assert __debug__
T = classical(17)
old = T[NEW]
T[NEW] = [old[y % 16] % M + M * (y // 16) for y in range(32)]
S = sorted(generate(T))
assert len(S) == 2932 and set(map(level, S)) == set(range(18))


def op(x, y):
    return T[x][y % len(T[x])]


def mask(x):
    return tuple(level(op(x, 1 << j)) for j in range(len(T[x]).bit_length() - 1))


def classes(key):
    names, out = {}, {}
    for x in S:
        name = key(x)
        out[x] = names.setdefault(name, len(names))
    return out


def counts_and_pair(probes, left, right, word):
    # Equal current masks imply equal row periods by the checks in check.py.
    # One representative per available residue thus suffices for each row.
    periods = {len(T[x]) for x in S}
    residues = {p: sorted({y % p for y in probes}) for p in periods}
    current = classes(mask)
    counts = [len(set(current.values()))]
    for j in range(len(word)):
        assert current[left] == current[right]
        def signature(x):
            row = T[x]
            return current[x], tuple(current[row[i]] for i in residues[len(row)])
        current = classes(signature)
        counts.append(len(set(current.values())))
    assert counts[-1] == len(S)
    print('Class counts', counts)
    print('Initial pair', left, right)
    for y in word:
        assert y in probes and mask(left) == mask(right)
        left, right = op(left, y), op(right, y)
    assert mask(left) != mask(right)
    print('Final pair', left, right)
    print('Masks', mask(left), mask(right))
    return counts


if __name__ == '__main__':
    first = counts_and_pair(S, 44556, 77324, [131042, 131065, 65488, 64768])
    assert first == [906, 2140, 2790, 2926, 2932]
    letters = dict(zip('abc', SEEDS))
    word = 'cbbcbac' + 'cbbcbab' + 'cbbcbaa' + 'cbbcbaa'
    second = counts_and_pair(SEEDS, 24576, 90112, [letters[x] for x in word])
    assert len(second) == 29 and second[-2:] == [2929, 2932]
