> **Provenance.** Imported 2026-12-31. Source: branch cardinals/two-history-copying, commit ca70cfa997c5, path jobs/2026-12-27-two-history-copying/CHECKS.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: one working word changed. Not peer reviewed.

# Reproducing the finite checks

[Research summary](README.md) · Run recorded on 27 December 2026 with CPython 3.12.16

All four programs exited successfully with assertions enabled. They use only the Python standard library and require Python 3.10 or later. Run from this directory. The flags ignore Python environment variables, including PYTHONOPTIMIZE, and suppress bytecode files. Leave optimization off.

```sh
python3 -E -B check-two-history.py
python3 -E -B check-ABBA-separation.py
python3 -E -B check-ABBA-copies.py
python3 -E -B check-ABBA-delays.py
```

The separation check reuses the signed scan in the delay checker. It computes both probes at every allowed prefix once, then looks them up at the longest common prefix of each pair. It compares adjacent words in key order. For the seven short witnesses it compares every pair of words through length three. The copies checker uses two implementations of the calculation. The counts below overlap and should be read separately.

These are bounded tests. They do not verify forcing, absorption, transfinite induction, the representation of arbitrary iterations or the claims about provability in PA.

## Recorded output

### [check-two-history.py](check-two-history.py)

Grid actions, profile counts and collisions through depth four.

```text
Raw word evaluations: 82863
Copied actions checked: 10368
Paired profile tests: 55
Distinct paired profiles on the three pure-word tests, n = 1..10: [3, 7, 15, 23, 39, 47, 71, 87, 111, 127]
Selector entries: 338350 distinct bit vectors: 1024
d=0, instructions=2, first=4, classes at first=14, commutation checks=32
d=1, instructions=6, first=6, classes at first=60, commutation checks=1296
d=2, instructions=12, first=8, classes at first=244, commutation checks=27648
d=3, instructions=20, first=10, classes at first=984, commutation checks=400000
d=4, instructions=30, first=12, classes at first=3956, commutation checks=4536000
```

### [check-ABBA-separation.py](check-ABBA-separation.py)

Prefix probes on all words through length nine, and the seven witnesses at $N=2$.

```text
1023 words, 8705 two-column probes, 522753 pairs separated
N=2 witnesses: 00/00 10/00 10/10 11/00 11/01 11/10 11/11
```

### [check-ABBA-copies.py](check-ABBA-copies.py)

Direct and recursive computations of copied points, substitutions and subset readback.

```text
schedules through 6 279 distinct ranks 97
general copy checks 155682
asymmetric copy checks 508416
binary table checks 522242
depth 1 steps checked 14 schedules 3 ranks 3
depth 2 steps checked 42 schedules 11 ranks 9
depth 3 steps checked 154 schedules 61 ranks 38
depth 4 steps checked 854 schedules 473 ranks 228
escape checks passed
substitution pairs 5625 eligible 305 copy checks 137250
level subsets 65812 readback bits 1050696
```

### [check-ABBA-delays.py](check-ABBA-delays.py)

Delay witnesses, simultaneous comparisons and signed strings through length seven.

```text
families 1023 delay bits 12286 run bits 12286
word comparisons 123039 first-row bits 15876
simultaneous sharpness checks 100
arbitrary signed words 12159 with high steps 11004 bits 194318
```
