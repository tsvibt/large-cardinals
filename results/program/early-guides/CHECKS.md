> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/CHECKS.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 13 links remapped, 5 links to unpublished material reduced to text, references to unpublished process files cut. Not peer reviewed.

# Reproduction notes

All 11 saved Python checkers ran successfully with assertions enabled under Python 3.12.16. Two of three additional experiments passed. Each section gives the command and the observed output. File paths are those of the original working folder, so they differ from the paths here. The checks concern finite examples and small exhaustive runs. They provide no verification of the proposed uniform reflection arguments.

**Known failure.** The 24-vertex example in temp-check.py (not published) requests a column with trace `{5}`. The lookup raises a missing-key error, the checker returns false, and the assertion at line 139 fails. It is included unmodified for provenance. Use [measure-copy-check.py](../../measurable/copying/measure-copy-check.py) for the later 12-vertex example and its three negative controls.

## Saved checkers

### face_countdown.py · passed

[Source](../../other/edge-identities/face_countdown.py)

```sh
python3 -I -B originals/face_countdown.py --test
```

```text
Checked all 25 objects at height 0, bound 4.
Checked all 70 objects at height 1, bound 3.
Checked all 8 objects at height 2, bound 1.
Checked all 10 objects at height 3, bound 1.
Height 0 terminates after 6 terms.
```

### first_matches.py · passed

[Source](../../measurable/first-matches/first_matches.py)

```sh
python3 -I -B originals/first_matches.py
```

```text
Vertices: 291 supported: 90 full outputs: 228
Ordinary threshold: 15
Row matches: 90 90
Swapped positions: 90 91 first disagreement: 86
Row matches after swap: 90 91
Height one: passed before swap, failed afterwards.
Relaxed: 2 stage sizes [3, 11, 66] root: 56 survivors: {56}
Relaxed: 3 stage sizes [3, 11, 25, 122] root: 112 survivors: {112}
```

### first_witness.py · passed

[Source](../../measurable/delay-tests/first_witness.py)

```sh
python3 -I -B originals/first_witness.py
```

```text
Passed component checks on all 1,024 upper triangular 4 by 4 matrices.
```

### greedy_replies.py · passed

[Source](../../other/subtle-cardinals/greedy_replies.py)

```sh
python3 -I -B originals/greedy_replies.py --test
```

```text
Exhaustive pruning checks passed 648
100 additional pruning checks passed
Word length 2 and marks (0, 3, 5)
S_0 = [0, 3, 5]
S_1 = [0, 1, 3, 4, 5]
S_2 = [0, 1, 2, 3, 4, 5]
Kept 26 of 36 words
Word length 3 and marks (0, 4, 8, 10)
S_0 = [0, 4, 8, 10]
S_1 = [0, 1, 4, 5, 8, 9, 10]
S_2 = [0, 1, 2, 4, 5, 6, 8, 9, 10]
S_3 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
Kept 1286 of 1331 words
```

### measure-branching-check.py · passed

[Source](../../measurable/interacting-measures/measure-branching-check.py)

```sh
python3 -I -B originals/measure-branching-check.py
```

```text
height 1 number of profiles 1
height 2 number of profiles 3
height 3 number of profiles 13
height 4 number of profiles 62163
The two five-point orders agree on full count types and differ on overlap.
```

### measure-copy-check.py · passed

[Source](../../measurable/copying/measure-copy-check.py)

```sh
python3 -I -B originals/measure-copy-check.py
```

```text
vertices 12 stage sizes [2, 10, 10, 12]
stage 0 live pairs [(12, 0)]
top copies [10]
Example accepted. Three perturbed examples rejected.
```

### measure-forest-check.py · passed

[Source](../../measurable/interacting-measures/measure-forest-check.py)

```sh
python3 -I -B originals/measure-forest-check.py
```

```text
level 0: 1 marked values, 2 profiles seen, 26569 ordered pairs tested
level 1: 2 marked values, 3 profiles seen, 26569 ordered pairs tested
level 2: 5 marked values, 8 profiles seen, 26569 ordered pairs tested
level 3: 14 marked values, 23 profiles seen, 26569 ordered pairs tested
level 4: 46 marked values, 78 profiles seen, 26569 ordered pairs tested
level 5: 163 marked values, 163 profiles seen, 26569 ordered pairs tested
0 nodes or fewer: 1 distinct values
1 nodes or fewer: 2 distinct values
2 nodes or fewer: 5 distinct values
3 nodes or fewer: 14 distinct values
4 nodes or fewer: 46 distinct values
5 nodes or fewer: 163 distinct values
6 nodes or fewer: 626 distinct values
7 nodes or fewer: 2506 distinct values
8 nodes or fewer: 10409 distinct values
step 0 budget 2 index from 0 4
step 1 budget 3 index from 0 7
step 2 budget 4 index from 0 11
step 3 budget 5 index from 0 15
step 4 budget 6 index from 0 19
step 5 budget 7 index from 0 22
```

### mitchell_matches.py · passed

[Source](../../measurable/first-matches/mitchell_matches.py)

```sh
python3 -I -B originals/mitchell_matches.py
```

```text
Vertices: 146 supported: 52 full outputs: 115
Ceiling: 15
Row matches: 52 52
Swapped positions: 52 54 first disagreement: 0
Row matches after swap: 52 53
Number of tested positions unchanged: 115
Height one: passed before swap, failed afterwards.
```

### orbit_split.py · passed

[Source](../../delayed-deletion/commuting-squares/orbit_split.py)

```sh
python3 -I -B originals/orbit_split.py
```

```text
Split verified; four links with prefix (a,b) and ends c,d,w,z,e.
Last two doublings give 2^(2^2059).
All 961 squares checked. Pointwise comparison fails at input 3.
```

### square_checks.py · passed

[Source](../../delayed-deletion/commuting-squares/square_checks.py)

```sh
python3 -I -B originals/square_checks.py
```

```text
Certificate OK. 60 generated labels, 39 maps, extra masks 55 and 56.
Q 2 2 classical True
Q 3 4 classical True
Q 4 6 classical True
Q 5 12 classical True
Q 6 16 classical True
Q 7 23 classical True
Q 8 29 classical True
Q 9 48 classical True
Q 10 58 classical True
P 1 2 least=greatest True classical True
P 2 4 least=greatest True classical True
P 3 8 least=greatest True classical True
P 4 14 least=greatest True classical True
P 5 26 least=greatest True classical True
P 6 42 least=greatest True classical True
P 7 65 least=greatest True classical True
P 8 94 least=greatest True classical True
P 9 141 least=greatest True classical True
P 10 198 least=greatest True classical True
```

### unique_path_checks.py · passed

[Source](../../measurable/copying/unique_path_checks.py)

```sh
python3 -I -B originals/unique_path_checks.py
```

```text
NOR: 5120 comparisons passed, including the empty column
One comparison 114 vertices: pass | modified: copy fails for x=0, z=1, F=2, p=4, u=2
Full 4149 vertices: pass | modified: copy fails for x=0, z=1, F=2, p=4, u=2
Partial regressive maps: 40320 passed, both colors checked
Temporary records: 8192 checked, all four value pairs recovered
```

## Earlier experiments

### first-matches-test.py · passed

Source (not published)

```sh
python3 -I -B working/first-matches-test.py
```

```text
Vertices: 291 supported: 90 full outputs: 228
Ordinary threshold: 15
Row matches: 90 90
Swapped positions: 90 91 first disagreement: 86
Row matches after swap: 90 91
Height one: passed before swap, failed afterwards.
[{0, 16, 56}, {0, 1, 2, 3, 36, 16, 17, 18, 19, 56, 57}]
Relaxed: 2 stage sizes [3, 11, 66] root: 56 survivors: {56}
```

### temp-check.py · failed

Source (not published)

```sh
python3 -I -B working/temp-check.py
```

```text
vertices 24 stage sizes [2, 22, 22, 24]
frozenset({5})
reject 84
Traceback (most recent call last):
  File "working/temp-check.py", line 139, in <module>
    assert check(graph, stages, marker, report=True)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
AssertionError
```

### tests.py · passed

[Source](../../measurable/interacting-measures/working/tests.py)

```sh
python3 -I -B working/tests.py
```

```text
n  all  base  cumul
0 1 1 1
1 1 1 2
2 3 2 4
3 9 5 9
4 30 14 23
5 101 42 65
6 358 134 199
7 1279 441 640
8 4674 1496 2136
9 17259 5194 7330
start 1 (0)
2 0
start 2 ((0))
3 (0)(0)(0)
4 (0)(0)
5 (0)
start 3 ([(0)|0])
4 ((((0))))
5 (((0)(0)(0)))
6 (((0)(0))((0)))
start 4 ([((0))|0])
5 ([(0)(0)(0)|0])
6 ([(0)(0)|[(0)|0]])
7 ([(0)(0)|([(0)|0])])
start 5 ([([(0)|0])|0])
6 ([((((0))))|0])
7 ([(((0)(0)(0)))|0])
8 ([(((0)(0))((0)))|0])
start 6 ([([((0))|0])|0])
7 ([([(0)(0)(0)|0])|0])
8 ([([(0)(0)|[(0)|0]])|0])
9 ([([(0)(0)|([(0)|0])])|0])
```
