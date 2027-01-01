> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/CHECKS.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Reproducing the finite checks

[Research guide](README.md) · 26 December 2026

All ten programs ran successfully with CPython 3.12.16 and the standard library. From this directory run

```sh
set -e
for program in check-*.py
do
    printf '\n%s\n' "$program"
    python3 -I "$program"
done
```

Use Python with assertions enabled. The programs deliberately test some failed constructions. A printed failure for a negative example is expected. A failed assertion or nonzero exit status is an error.

| Program | What the run exercised |
|---|---|
| [Pair agreement](check-pair-agreement.py) | Full-extension obstruction on 15 points, 16,538 demands and 32,767 rows. The separate surviving-record example retains 25,856 three-input positions with no global pair solution. |
| [Lift tables](check-lift-tables.py) | 6,256 transformations distinguished on four slots, checks through 40,320 permutations on eight strands, and nine small table calculations. |
| [Copy trees](check-supercompact-copy-trees.py) | Enumeration at small heights and explicit distinguishing constructions through lengths 12, 7 and 5 for two, three and four letters. |
| [Moving points](check-supercompact-moving-points.py) | 5,460 coface-coordinate checks, 98,305 adjacent slides, 908 omission maps, and 3,410 scored rows with 122,335 witness tests. |
| [Width](check-mp-width.py) | 120 path evaluations in each of the flat and free cases. The nested example checked 100,386 squares. |
| [Arithmetic shifts](check-arithmetic-shifts.py) | Two-round examples and the rejection of the orbit $(1,2,3)$. |
| [Two jumps](check-two-jumps.py) | An 18-label control, all 625 partial maps on four points and all 65,536 binary relations there. These are component tests. |
| [Replay and restrictions](check-replay-restrictions.py) | Positive and altered one-round witnesses. The altered witness passes plain replay and fails closed replay as intended because row 3 lacks a preimage. |
| [Replay after stabilization](check-replay-stabilization.py) | Three examples on 55,296 partial inputs each. The 12-letter example passes its first step and fails its second. |
| [Matching histories](check-matching-histories.py) | All 513 marked boards of the two-letter example on three or four letters, six sharp constructions and small stable matching enumerations. With seven ordinary applicants the counts for zero, one and two extra places are 7, 8 and 1. |

The transcripts below record one run. Their scope is finite examples and identities. The set theory and uniform reductions still need mathematical review.

## check-arithmetic-shifts.py

```text
Path: 2,4,8 passes with 24 arrows. Both 1,2,3 and 1,2,4 fail.
Linear control checked for five rounds.
Derived power and zero checked on 0 through 16.
Uniform addition formula checked at bounds 0 and 1.
Addition with shorter admissible pads checked on 196 pairs.
Remainder including both zero cases checked on 65536 pairs.
n = 1 orbit (1, 2) j = [0, 2, 3, 6]
n = 2 orbit (1, 2, 4) j = [0, 2, 4, 6, 7, 18, 20, 21, 22, 66, 68, 70]
Orbit (1, 2, 3) correctly rejected at n = 2.
```

## check-lift-tables.py

```text
Maximum transients for m=2 through 15: [2, 3, 4, 6, 6, 12, 15, 20, 21, 30, 35, 42, 45, 56]
2 slots: distinct actions by probe length [2, 4, 4]
2 slots: half twist, full twist and lower-bound pair checked
3 slots: distinct actions by probe length [6, 47, 66, 66]
3 slots: half twist, full twist and lower-bound pair checked
4 slots: distinct actions by probe length [24, 1421, 5277, 6256, 6256]
4 slots: half twist, full twist and lower-bound pair checked
5 slots: half twist, full twist and lower-bound pair checked
6 slots: half twist, full twist and lower-bound pair checked
1 strands: checked 1 permutations, range 2..2
2 strands: checked 2 permutations, range 3..4
3 strands: checked 6 permutations, range 4..8
4 strands: checked 24 permutations, range 5..16
5 strands: checked 120 permutations, range 6..32
6 strands: checked 720 permutations, range 7..64
7 strands: checked 5,040 permutations, range 8..128
8 strands: checked 40,320 permutations, range 9..256
n= 1 h= 5  states=  6  maps=    32  diameter= 5
n= 2 h= 1  states=  3  maps=     3  diameter= 1
n= 2 h= 2  states=  6  maps=    15  diameter= 3
words: [(), (0,), (0, 0), (1,), (1, 0), (1, 1)]
maps by minimum number of moves: {0: 1, 1: 5, 2: 7, 3: 2}
generators: [(1, 2, 2, 3, 4, 5), (0, 2, 2, 3, 4, 5), (3, 4, 4, 5, 5, 5), (0, 1, 2, 4, 4, 5), (0, 1, 2, 5, 5, 5)]
n= 2 h= 3  states= 10  maps=   135  diameter= 6
n= 2 h= 4  states= 15  maps=  2295  diameter=10
n= 3 h= 2  states= 10  maps=    64  diameter= 4
n= 3 h= 3  states= 20  maps=  8704  diameter=10
n= 4 h= 2  states= 15  maps=   325  diameter= 5
n= 5 h= 2  states= 21  maps=  1956  diameter= 6
All finite checks passed.
```

## check-matching-histories.py

```text
Exhausted 3 letters: 1 marked boards, no solution
Exhausted 4 letters: 512 marked boards, no solution
Verified sharp construction 2 3 on 5 letters
Verified sharp construction 2 6 on 11 letters
Verified sharp construction 3 4 on 19 letters
Verified sharp construction 4 4 on 43 letters
Verified sharp construction 5 3 on 61 letters
Verified sharp construction 6 3 on 125 letters
Full boards failed for all triples tested
Unique full stable matching for the ray example at 1
Unique full stable matching for the ray example at 2
Unique full stable matching for the ray example at 3
Ladder, 1 ordinary applicants. Counts with 0, 1, 2 extra places: [1, 2, 1]
Ladder, 2 ordinary applicants. Counts with 0, 1, 2 extra places: [2, 3, 1]
Ladder, 3 ordinary applicants. Counts with 0, 1, 2 extra places: [3, 4, 1]
Ladder, 4 ordinary applicants. Counts with 0, 1, 2 extra places: [4, 5, 1]
Ladder, 5 ordinary applicants. Counts with 0, 1, 2 extra places: [5, 6, 1]
Ladder, 6 ordinary applicants. Counts with 0, 1, 2 extra places: [6, 7, 1]
Ladder, 7 ordinary applicants. Counts with 0, 1, 2 extra places: [7, 8, 1]
```

## check-mp-width.py

```text
flat (moves, levels, squares, paths) (21, 35, 420, 120)
free (moves, levels, squares, paths) (120, 254, 1654, 120)
nested (moves, levels, squares) (98, 232, 100386)
domains with marked triples, passing the two-row slide test (83233, 16612)
```

## check-pair-agreement.py

```text
Deleting interior pairs checked on paths of 3 through 50 pairs.
Ordered paths of size 2: 0 pair solutions, 0 exact covers.
Ordered paths of size 3: 0 pair solutions, 0 exact covers.
Ordered paths of size 4: 0 pair solutions, 0 exact covers.
Ordered paths of size 5: 0 pair solutions, 0 exact covers.
Ordered paths of size 6: 1 pair solutions, 0 exact covers.
Ordered paths of size 7: 3 pair solutions, 0 exact covers.
Ordered paths of size 8: 4 pair solutions, 0 exact covers.
Full extension: 15 points, 16,538 demands, 32,767 rows.
All 225 recorded arrows extend to every other input.
Pair supports require 15 distinct colors out of 14.
Four-player star checked. Private threshold 3, shared threshold 4.
All 32 guard/tag patterns checked. Only the last tag can win.
Data rows including empty sample: 65,535
Global pair solutions: 0
Data positions of size 0: 1 seen, 1 survive
Data positions of size 1: 64 seen, 64 survive
Data positions of size 2: 1,728 seen, 1,728 survive
Data positions of size 3: 25,856 seen, 25,856 survive
All checks passed.
```

## check-replay-restrictions.py

```text
original plain PASS 8704 column equations, 229 marks after round one
original closed PASS 8704 column equations, 229 marks after round one
changed plain PASS 8704 column equations, 229 marks after round one
changed closed FAIL as expected: row 3 is a restriction of r[4] = 4, with no replay preimage
```

## check-replay-stabilization.py

```text
Fully verified an example on 55296 partial input maps
Fully verified an example on 55296 partial input maps
Fully verified an example on 55296 partial input maps
Failure on step two: [((0, 1), (0, 2), 2, 1)]
Order law fails under squaring as predicted
12-letter domain: 60 keys, 82 universal first-step comparisons
The 12-letter example fails after two steps at (6,3) -> (9,3)
```

## check-supercompact-copy-trees.py

```text
through length 1: 3 comparison tables
through length 2: 7 comparison tables
through length 3: 15 comparison tables
through length 4: 23 comparison tables
through length 5: 39 comparison tables
through length 6: 47 comparison tables
through length 7: 71 comparison tables
through length 8: 87 comparison tables
alphabet=2 height=0: 1 trees, 1 word maps, shortest reset=0
alphabet=2 height=1: 4 trees, 4 word maps, shortest reset=2
alphabet=2 height=2: 25 trees, 16 word maps, shortest reset=4
Example, triples in lex order: [0, 1, 0, 0, 0, 0, 1, 0]
alphabet=2 height=3: 676 trees, 68 word maps, shortest reset=6
alphabet=3 height=1: 8 trees, 8 word maps, shortest reset=3
alphabet=3 height=2: 729 trees, 161 word maps, shortest reset=6
m = 2 minimum heights for k = 1..12: [2, 3, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16]
m = 3 minimum heights for k = 1..7: [2, 4, 5, 6, 7, 8, 10]
m = 4 minimum heights for k = 1..5: [2, 3, 5, 6, 7]
All finite checks passed.
```

## check-supercompact-moving-points.py

```text
coface coordinates and adjacent slides (5460, 98305)
candidate omission maps checked 908
scored rows and witness tests (3410, 122335)
```

## check-two-jumps.py

```text
Sparse control: all inputs pass. 18 labels, two gap values 3 and 2.
First inverse, domain, range and minimization: 625 partial maps.
Columns, comparison, existential projection: all 65536 binary relations.
```
