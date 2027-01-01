# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-7/exponent.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: one word in the opening comment restated.
# Not peer reviewed.
"""Optional certificate regeneration from the previous note's P(5) table."""
from array import array
from pathlib import Path
import json
import sys


def read(filename):
    """Get M, K, levels, and the three consecutive witnesses, with identity 0."""
    raw = array("I")
    assert raw.itemsize == 4
    raw.frombytes(Path(filename).read_bytes())
    n, identity, top = raw[:3]
    assert (n, top) == (1766, 17) and len(raw) == 3 + n + n*n
    ids = [identity] + [x for x in range(n) if x != identity]
    renumber = dict(zip(ids, range(n)))
    levels = [raw[3+x] for x in ids]
    assert levels[0] == 17
    M = [[renumber[raw[3+n+n*x+y]] for y in ids] for x in ids]
    K = []
    for i in range(18):
        # Match the first idempotent translation at this level.
        K.append(next(x for x, row in enumerate(M)
                      if levels[x] == i and all(row[v] == v for v in row)))
    triples = [(levels[x], levels[row[x]], levels[row[row[x]]])
               for x, row in enumerate(M)]
    generators = [triples.index(t) for t in [(0, 1, 2), (1, 2, 4), (2, 4, 16)]]
    assert generators == [575, 536, 1283]
    return M, K, levels, generators


if __name__ == "__main__":
    from build import certify
    data = certify(*read(sys.argv[1]))
    text = json.dumps(data, separators=(",", ":"))
    Path(sys.argv[2]).write_text(text.replace('{"a":', '\n{"a":') + "\n")
