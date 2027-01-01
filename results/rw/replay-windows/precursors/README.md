> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped; working-process remarks restated or cut. Not peer reviewed.

# How the question changed

[Current finite statement](../README.md) · [Assessment](../research-status.md) · [Proof guide](../lean-handoff.md)

These are the nine earlier mathematical drafts from this investigation, with their nine companion checkers. Each preserves the assessment at the time of writing. Read this index for the later outcomes. The letter $F$ in the first note is local to that note. The separate full-domain triples project also uses $F$.

## Where this investigation started

Two earlier investigations already contain the background work. [Linked replies](../../../woodin/linked-replies/README.md) admits a ZFC proof for every finite list length. [Multiple reaches](../../../woodin/multiple-reaches/README.md) also admits a ZFC proof, even when several maps share a first moved point and all earlier entries must survive. The latter archive includes the preceding binary word, interval, deal and row-copy attempts.

Those failures motivated two questions. Could an ordinary algebra carry the required strength through its endomorphisms? Could one make a successful strategy answer challenges assembled from several different plays of that very strategy?

## Algebra and copying

1. [Copying Boolean matrices](woodin-matrix-copies.md) · [checks](check-woodin-matrix.py). The proposed PA calibration is consistency of Gödel–Bernays theory with global choice and the class semi-weak Vopěnka principle. The candidate forces larger and larger systems of representatives for predicates and their products. That is exactly the feature that makes the lower argument work and puts it too close to finite model construction. Keep the calculation and the comparison with Wilson. Stop this route under the project criterion.
2. [Endomorphisms preserving losing positions](kernel-shifts.md) · [checks](check-kernel-shifts.py). Use an elementary vocabulary of words and ask for shifts preserving the kernels of all downward binary term games. The proposed bounds use the finite subtle hierarchy. The proof classifies term games by order patterns and uses Friedman's reversal. The eight-letter example at length two is concrete, but the calibration does not isolate a Woodin feature. Removing the closure under replacement gives a separate open problem $K^-$. The draft describes the small-alphabet obstruction and the checker includes the final construction from the search.
3. [Two copies in the gaps of a monotone map](woodin-folds.md) · [checks](check-woodin-folds.py). Regressive monotone maps generate a Catalan monoid. Try to lift whole products simultaneously through a quotient and its endpoint section. The obstruction to one elementary lift originally suggested a need for reflection.
4. [The finite fold strategy](folds-zfc.md) · [checks](check-folds-zfc.py). This supersedes the earlier open question. The construction places successive actions in decreasing regions. The draft calibrates both versions by total superexponentiation over elementary arithmetic with explicit tree witnesses. Even the stronger copy requirements allow a direct finite solution. Retire both as independence candidates.

## From global colorings to actual plays

5. [The diagonal tree game](woodin-diagonal.md) · [checks](check-woodin-diagonal.py). A public strategy produces many possible plays. First digits of replies across those plays build a new challenge. The last play can depend on the answer to it. One Woodin gives the proposed upper bound for the finite assertion $P$. A much stronger conclusion is available for a **determined coloring** passing the associated compact-family tests. A single successful strategy need only cover its own range.
6. [Stages and a finite obstruction](diagonal-stages.md) · [checks](check-diagonal-stages.py). Section 3.7 gives a board at every admissible size with passing strategies for both players but no passing coloring even for compatible pairs and singletons. This rules out a direct conversion on the same board. For the infinite comparison, restricting the tests to countable compact families compatible with one strategy still leaves the proposed Woodin calibration. The finite growth construction already works in a ZFC-provable fragment.
7. [Restarting the inspection](diagonal-restart.md) · [checks](check-diagonal-restart.py). At $k\ge7$ the proposed lower bound is $N>A^{\circ k}(k)$ for the diagonal function defined there. Section 5 translates the missing-position problem into a two-party communication problem with deadlines. Iterating the growth construction cannot by itself settle the ZFC question.
8. [What public deadlines erase](diagonal-deadlines.md) · [checks](check-diagonal-deadlines.py). In a restricted class the same infinite comparison can retain the one-Woodin calibration even though $N=\max(k,257)+256$ suffices for the finite test. This separates two kinds of evidence that had looked similar. Section 7 also gives a measurable upper bound under a restriction on branching along paths.
9. [Two edges](diagonal-two-edges.md) · [checks](check-diagonal-two-edges.py). Even single paths of height at most two yield a nonelementary size obstruction on a simple subclass. The attempted upper proof identifies a necessary feature of any persistent obstruction. The gap concerns which reply digits a given strategy actually sends. The unrestricted two-edge problem and the original numerical problem remain open in these notes.

## What carried over

The tree approach repeatedly failed to turn local success into correctness on all the plays needed for a coloring. The next game lets Challenger revisit an **actual** prefix, fixing all answers already made there. The common inspections compare all resulting rows on one time domain. The lower proof can then use a single fair history instead of extracting a coloring of plays outside a strategy's range.

[Replay Windows](../replay-windows.md) is a change of question. No reduction of $P$ or its two-edge restriction to the new game, or conversely, is claimed. The [one-game ZFC proof](../one-game-investigation.md) subsequently showed that actual replay and common inspections alone still leave room for a weak solution. Which new games can arise matters too.

All notes are proof drafts. Run the checkers with Python 3.10 or later and assertions enabled. They use the standard library. The checks address finite examples and particular auxiliary calculations. They cannot certify claims about all sizes, independence, or the exact strength of a theory.

**Decision.** Keep the algebra and tree work as comparisons. The current verification target is [the numerical replay principle](../README.md).
