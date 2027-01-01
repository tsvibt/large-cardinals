> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-successor-contexts, commit 4bffeea187e7, path jobs/2026-12-31-dd-successor-contexts/Checks.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Reproduction and scope of the checks

Run with Python 3, standard library only, assertions enabled.

```sh
python3 check.py
python3 cycles.py
```

These checks concern finite instances. The proofs in the companion notes are paper arguments. There is no general decision procedure for the reversal here.

## Successor tests

[check.py](check.py) generates classical tables by descending on rows and using left distributivity for successive columns. The classical level-five board has 26 distinct masks and all of them are generated under the least-integer choice. The program checks all $26^3=17{,}576$ triples twice, comparing actual first moves at offsets 0 through 4, testing the exact fifth obstruction, and counting one-way failures there.

| Choice | Offset 5 failures | Among triples covered by Section 4 of [First-tests.md](First-tests.md) |
|---|---:|---:|
| Least integer | 4 | 4 |
| Repair from Section 4 | 0 | 0 |

The program also enumerates all pairs eligible for (G) in the classical mask families. There is at least one good choice for every tested pair. The right column counts pairs also permitting a bad choice.

| Level | Eligible | Some bad choice |
|---:|---:|---:|
| 5 | 10 | 8 |
| 6 | 21 | 15 |
| 7 | 45 | 28 |
| 8 | 77 | 45 |
| 9 | 154 | 79 |
| 10 | 255 | 121 |

The `split()` check constructs the two names from [Split.md](Split.md). For each $5\le n\le10$ it finds the cut at tag $N-16$, the long choice at $N-14$ and the short choice at $N-6$. It also verifies the sixth-test split for the two tags $N-7,N-15$. The repair eliminating all four failures on the 26-mask example precludes a return to the identity.

The `duplicate()` check finds a shortest return by breadth-first search on the 26 masks, adds just one new name for $(0,2)$, and implements the positive construction of [Split.md](Split.md). On all $27^3=19{,}683$ triples the one-way failure counts at offsets 0 through 7 are $0,0,0,0,0,0,30,0$. The first return is at index 16, counting the starter as index 1. The failure at six is necessary by the second split theorem.

## Histories

Start at width nine from $(1,2,4,8)$, extending the family by filling internal gaps as early as possible and then trimming. Check both DD equations for all $116^2$ pairs in the resulting board. This is the example from [the earlier path calculation](../orbits-and-extraction/DD-paths.md).

* At level 4 a sequence of 15 masks passes the zero tests against all previous entries and itself and takes each successor legally. The explicit list is in `histories()`. By [the history theorem](Sparse.md) the whole branching test with $B=9$ is impossible at this level.
* At level 5 use $J_i$ with the same visible entries and new marker 9, replacing tags 1 and 32 by the actual starter and identity. Every assignment belongs to the board. The program verifies every pair $1\le j\le i<32$, including self-challenges.
* For levels 4 through 9 search for a **single assignment per tag**. Require tag 1 to be the starter and tag $N$ to be the identity. Require the DD equations for $(1,1)$ and all $1\le j<i<N$. The search assigns rows in increasing order, intersecting each later domain with all masks answering the new constraints and undoing those intersections on backtracking. Column 1 always establishes the next domain. There is no time or node cutoff. Only level 5 succeeds in this range. This search imposes consistency across different histories. Its negative results at levels 6–9 do not decide the branching problem.

## A complete board with a nonreturning successor choice

At width four use all 16 masks except $(1,2,3)$ and $(0,2,3)$. Take the starter $h=(1,2)$. The following eight states form a cycle of legal successors, starting at $h$.
$$
\begin{aligned}
(1,2)&\to(0,2)\to(2,3)\to(0,1,3)\to(1,3)\\
&\to(0,3)\to(3)\to(0,1,2)\to(1,2).
\end{aligned}
$$
The program checks a complete answer operation on the 14 masks containing this cycle. Its step $(0,2)\to(2,3)$ uses an unnecessary final entry. This refutes automatic return for every selector. It does not obstruct other selections on the board.

## Trimming and a reduced cycle search

For a successor $b=a*h$ with $a$ nonempty, trimming means retaining only the fixed prefix below $a(0)$ and everything up to the last forced visible value of $b(a(i))=a(h(i))$, inclusive. [The trimming note](../laver-reversal-attempts/dd-trimming.md) explains how to make such answers available on a complete board.

Suppose there were a cycle of trimmed successors avoiding the identity. No member is empty since its successor would be the identity. The maximum visible output cannot increase under a trimmed step. Indeed a forced last output belongs to the previous list, and a fixed prefix alone ends strictly below its first entry. Hence all maxima in a cycle equal some $M$. Write $u$ for the final index of $a$, so $a(u)=M$. We must have $u<M$, since otherwise $a$ fixes the whole prefix through $M$ and its first move exceeds $M$, impossible for the successor of the preceding member. In particular $M\ge1$.

The last anchor of the successor must produce $M$, so $u=h(m)$ for some $m<u$ and the new last index is $a(m)$. These tests allow reducing to marker $M+1$. Keep the entries of $h$ below $M$ and append $M$. This changes no anchor through $m$ and every later anchor remains invisible, since $u<M$. Normalizing the marker in this way leaves the cyclic lists unchanged.

[cycles.py](cycles.py) enumerates all such starters and candidate lists ending in $M$. For each candidate it enumerates every increasing filling between successive prescribed anchors. Its depth-first search finds **no trimmed nonterminal cycle for $1\le M\le11$**. This search does not even require completeness for unrelated pairs. It proves the finite bound only, and leaves termination in arbitrary width open here.
