> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-grid-and-path-windows, commit c7341864933b, path jobs/2026-12-28-measurable-grid/README.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: label in the date line restated. Not peer reviewed.

# A grid of bids and one extra square

28 December 2026 · Research overview · Paper arguments, no Lean verification

Start with [the definitions of G and G+](Grid-measurable-reflection.md#1-the-game). The only change in G+ is a freely chosen A table placed after all grid entries and before the permanent B entry.

## Reading order

1. [Grid and measurable reflection](Grid-measurable-reflection.md) gives the current proposed bounds. With $T=\mathrm{ZFC}+$ “there is a measurable cardinal” and $R$ uniform arithmetic $\Sigma^0_1$ reflection, the draft argues over PA that $G^+\Rightarrow R(T)\Rightarrow G$. One measurable suffices for $G$. One measurable with a Ramsey above it suffices for $G^+$. The further lower bound in §8 can be reviewed separately.
2. [Path Windows](Path-Windows.md) gives a graph formulation and proposed finite reductions both ways over PA, $P\leftrightarrow G$ and $P^+\leftrightarrow G^+$. Check the block endpoints and the spare inspection rounds in §5 when reviewing the reverse simulation.
3. [One extra square after a grid](One-extra-square-after-a-grid.md) is the earlier draft. It locates the games between the one-word and three-word versions of Replay Windows, $Q_1\Leftarrow G\Leftarrow G^+\Leftarrow Q_3$ over PA. Its open lower-bound question motivated the later reflection proof.

The main audit is whether the arithmetic cut in §2 of the reflection draft supports the coded boundedness iteration in §3 and the two game constructions in §§4–6, including uniform satisfaction for internal formula numbers. The strength claims remain subject to that audit.

## One-board variant

[Leftmost Paths](One-board-leftmost-paths.md#1-finite-question) uses a single strategy commitment and compares paths at the same entry by their first visible difference. For $T_d$ equal to ZFC with $d$ measurable cardinals, the proposed implications over PA are $L_{d+1}^+\Rightarrow R(T_d)\Rightarrow L_d$. The first measurable lower bound here uses two grids. Section 7 compares the rules to the literal one-board grid game, whose measurable lower bound remains open in these notes.

## Separate investigations

- [Superstrongness and first disagreements](superstrong/Superstrong-and-first-disagreements.md) gives the binary operation extension criterion and the finite cycle and period results. Run `python3 superstrong/First-disagreements-check.py` from this directory for the exhaustive small cases.
- [Vopěnka and simultaneous copies](vopenka/Vopenka-cubes.md) treats marked embeddings, allowable graph edits and triangular arrays.

Both investigations distinguish the infinite characterization from the obstructions found in the finite proposals.
