> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-proof-lengths, commit 98d4f597c2c3, path jobs/2026-12-27-f-proof-lengths/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Proof lengths for individual instances of F

[Research note](F-proof-lengths.md) · [Project criteria](../../../method/criteria.md) · [Finite definition](../full-domain-triples/README.md#the-finite-question)

How early can asking for one more marked level make a short existence proof impossible? The note keeps the full-domain triples principle unchanged and compares shortest proofs, allowing arbitrary lemmas in the chosen theory.

## Results to check

* Sections 1–3 give a paper argument that seven marks exceed a budget of $10^{100}$ symbols in the stated presentation of elementary arithmetic. Four marks fit under that budget when closed bounded calculations are allowed. Five and six remain open for this comparison.
* Section 4 gives a conditional argument for infinitely many jumps in ZFC proof length. It uses truth of F and the proposed reflection bound for ZFC with an inaccessible cardinal. It gives no specific hard index for ZFC.
* The 31-label example was checked directly against the entries in [Small.lean](../../../lean/cardinals/Cardinals/Triples/Small.lean). The new arguments have not been formalized or independently reviewed.

## Where to resume

First check the seven-mark chain construction, especially the use of full domain at the unmarked input $Y(d)$. Then audit the term-depth estimate after cut elimination, including eigenvariable scopes. The main open challenge is a proof-length lower bound at a specific small index for PA or ZFC. The note explains why the elementary arithmetic estimate stops short of that goal.
