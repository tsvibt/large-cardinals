> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/Checks.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, reference to an earlier commit restated. Not peer reviewed.

# Verification

The [arrow question](Arrows.md) is the short formulation. [Stopping and advancing](Stopping.md) supplies the shared proof. Read the [previous game definition](Proofs.md#the-starting-principle) and [the change of default side](Maxima.md#changing-the-default-side) for the base conventions. The [earlier two-map version](README.md) is in this folder. The checkpoint before this one is commit eb82e93 of the working repository.

## Local checks

Use Python 3.10 or later, assertions enabled. From this directory run

```sh
python3 check_arrows.py
python3 check_universal.py
python3 check_conflict.py
python3 check_complement.py
python3 check_maxima.py
python3 check.py
```

The run for this update included the following finite tests.

| File | Results |
|---|---|
| [check_arrows.py](check_arrows.py) | 47,002 alphabet and default tests, 30,720 joint-prefix tests, 17,608 tests of the two-ended reading. The last test exhausts compatible sets at $n=2,3$ and samples at $n=4,5$. |
| [check_universal.py](check_universal.py) | 147,328 default-value checks, 13,044 clock checks and 91,702 quiet-persistence checks |
| [check_conflict.py](check_conflict.py) | 16,208 tests of the root, 60 tests excluding the extra root after projection, 203,196 row subsets checked for mixed triangles, 6,130 assignments for the failure of arbitrary covers |
| [check_complement.py](check_complement.py) | 59,970 tests in the three complement encodings |
| [check_maxima.py](check_maxima.py) and [check.py](check.py) | Both earlier suites passed again. Counts are in [Maxima.md](Maxima.md#checks-and-handoff) and [README.md](README.md#checks-and-handoff). |

These are tests of individual steps. They do not enumerate all families at a nontrivial instance of the theorem, check the PA reductions mechanically or re-audit the earlier large-cardinal reflection arguments. No new Lean proof.

## Further questions

1. The projection condition uses all starts across the family. Dropping it gives an elementary answer. How few other members need to supply these starts? Requiring one **additional** member for each distinct advancing row suffices by definition. One additional member simultaneously for all rows would be a different requirement.
2. The single-string version reads the positions of the free parity backwards. Could an orientation-independent rule replace it? Any fixed coloring of strings by at least two desired values has a pure-strategy obstruction to witnessing all values on every homogeneous block. An argument using only a suitable subcollection of blocks would have to address this.
3. The proof goes from a full conflict family of width $w$ to $w^2$ successive tests. The use of one common lower cutoff in reverse brings that direction down to linearly many tests in the round count at fixed order. Sharpening the first direction is a separate combinatorial question.
