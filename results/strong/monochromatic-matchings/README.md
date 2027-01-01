> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-monochromatic-matchings, commit 20305c4e81d9, path jobs/2026-12-26-strong-monochromatic-matchings/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: refuted. Changes at import: 2 links remapped, 1 source folder path rewritten, one heading reworded. Not peer reviewed.

# Strong cardinals and matchings of the binary cube

26 December 2026 · [Project criteria](../../../method/criteria.md) · [Full argument](monochromatic-matchings.md) · [Finite checker](check-monochromatic-matchings.py)

**Decision — redirect the finite investigation.** The infinite characterization in §5 is the result to audit. The finite statement in §1 is false. No new arithmetic independence result is claimed.

## What the question asks

Imagine drawing a binary cube, coloring its vertices black or white and pairing each vertex with a neighbor of the same color. Can we draw a smaller version by retaining some coordinates in order and choosing one long word per short word? Both ends of every short edge must come from a single long edge.

The issue is sharing. Each coloring and each matching must have the same short version every time it appears. Each compatible pair gets its own projection and its own representatives. The question asks for arbitrarily large short dimensions $m$ with some $n>m$ where this works for **all** colorings and matchings of the $n$-cube.

| Finite version | Result for fixed $m\ge3$ |
|---|---|
| Each matching uses one direction | Works for all sufficiently large $n$ |
| Each matching may use two directions | Fails for every $n>m$ |
| Each pair can read the chosen coordinates forwards or backwards | Works for all sufficiently large $n$, with unrestricted matchings |
| Bound either family independently of $n$ | Works for all sufficiently large $n$, with the coordinates in order |

The proof in §2 turns separate pairwise choices into an injection of the interior words. The image must be closed under every bit flip, which is impossible by size. Section 3 shows that any obstruction at fixed $m$ requires exponentially many colorings and exponentially many matchings as $n$ grows.

## What survives at an inaccessible cardinal

The **draft theorem** in §5 replaces each assigned short object by an ultrafilter on its possible short versions. For each compatible pair, any two large sets must contain outcomes admitting a common lift at the same height. There is also a formulation using just pairs of matchings whose moves form squares. The proposed equivalence at $\kappa$ is with $(\kappa+2)$-strongness. If each matching uses fewer than $\kappa$ directions, the property reduces to measurability.

The key matching compares a word with a fixed tail $z$. On a disagreement it flips the bit immediately **after** the first difference. On exact agreement it flips a reserved head bit. A lift of the truncated $z$ must have the correct entire tail, since any other lift would flip an invisible bit. This is how the infinite proof recovers individual inputs.

The same move explains the difficulty of the finite problem. It works at limit cuts. At a successor cut, a word first disagreeing at the last retained bit moves only outside the cut. This already rules out literal finite prefix copying, independent of how the move is defined at the end of the long word. The two-direction obstruction is separate and also rules out the more flexible ordered projections in §1.

## Reproduce the finite check

From the repository root, with Python 3.10 or newer and no dependencies, run

```sh
python3 results/strong/monochromatic-matchings/check-monochromatic-matchings.py
```

Three matchings and three colorings on four bits suffice to prevent shortening to three bits. For their seven compatible pairs the script compares two implementations, one using projected edges and one enumerating all 1,024 sections across four cuts per pair. It then checks the larger examples tabulated in §4. It does not test the ultrafilter argument.

## Open next steps

1. **Audit §5 first.** Check the orbitwise lift inside the target model, the passage from separate ultrafilters to coherent countable observations, and the identification of the height with $\kappa$ in the direct limit. The argument uses ZFC as background. Priority and independent proof verification remain open.
2. **Keep the first-disagreement move as a lead.** Can a finite operation recover individual inputs without requiring a visible successor to the last retained bit? Check whether bounding its directions yields an elementary construction before trying to extract a lower bound.
3. **Set aside the present assignment problem.** It fails before the feature distinguishing strongness is needed. Estimating the minimum size of an obstruction more precisely is a separate combinatorics problem.

For earlier attempts involving extender restrictions, see the [strong-cardinal case studies](../copying-and-restrictions/README.md). The [research note](monochromatic-matchings.md) includes the definitions, proofs, small example, literature comparisons and limitations.
