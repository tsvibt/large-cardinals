# Summary of two reports: Deletion implies reflection for ZFC with any standard number of supercompact cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-deletion-lower-supercompact-a.md), [report b](2026-12-31-claude-deletion-lower-supercompact-b.md) and the files they read, at commit 955a9dd2d97b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for all files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: PA with the Deletion principle D proves uniform Π⁰₂ reflection for T, where T is ZFC with, for each standard d, "there are at least d supercompact cardinals", together with the scheme of rank embeddings of choice.md, section 1, parts 1 and 2.
verdict: holds as written

The verdict assumes the earlier drafts listed under "Status" below. No error and no gap stands. Ten minor points stand. They ask for clearer wording, a reference or a count, not for a changed argument.

The files:

- **N**: [README.md](../results/supercompact/increasing-lists-lower-bound/README.md), which states the claim
- **G**: [geometry.md](../results/supercompact/increasing-lists-lower-bound/geometry.md), the finite arrays
- **M**: [maps.md](../results/supercompact/increasing-lists-lower-bound/maps.md), the minimum lemma and a second proof of the supercompact part
- **V**: [cover.md](../results/supercompact/increasing-lists-lower-bound/cover.md), the covering step
- **C**: [choice.md](../results/supercompact/increasing-lists-lower-bound/choice.md), the forcing step that restores Choice
- **H**: [UNF-higher.md](../results/unf/copying-jumps/UNF-higher.md), the rank embeddings with unbounded critical images
- **E**: [UNF-embeddings.md](../results/unf/copying-jumps/UNF-embeddings.md), the small embeddings
- **S**: [UNF-sets.md](../results/unf/copying-jumps/UNF-sets.md), the interpretation of set theory
- **R**: [UNF-reflection.md](../results/unf/copying-jumps/UNF-reflection.md), the arrays and the arithmetic

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 6 | about 75 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 6 | about 75 percent |

Given the earlier notes, the readers put the new steps alone at about 88 and 90 percent. Both say that most of the doubt lies in the older base.

Both readers went through all of N, G, M, V and C, and H sections 1 to 4. They are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. They differ in how far they went into the base. Reader b went through E and S in full, and R, sections 1 to 7, where the new argument calls on them. Reader a read all three, followed the steps used here, and did not referee them afresh. That is why the assumptions are named in the status.

## Points that stand, all minor

1. **The final cut is not named: N, "Dependencies and verification", and V, section 4** (a1, b1). H proves its scheme at the cut of its column S, and needs further past columns after S. The cover and the d cardinals must be taken at that same cut, from columns before S. So the column called R in V is the column S of H. The notes never say this, and "the last one" in V can be misread. Repair: list the past columns once, in order: one for the cover, d for the cardinals, S, the intermediate ones, R, P.
2. **Two extra cardinals in the count: N, same section** (b2). C, section 3, applies the scheme of H with k + 2 further cardinals to get k. The count in N leaves this out. The scheme has an instance for every k, so nothing fails. Repair: add it.
3. **Sections of H missing from the list: N, same section** (a2). N names H, sections 1 to 4, and mentions section 5 for Weak Vopěnka. C also takes from section 6 the proof that small forcing keeps the property W. Repair: name "Small forcing and W" in the list.
4. **"Closes" with private blocks: G, section 5** (a3). R defines "closes" for plain arrays. Here an array also carries private blocks of a given length. Repair: restate the definition with that length as a parameter, fixed before the induction on proof lines.
5. **The transfer list: V, section 3** (a4, b6). The list is given by reference to E. The definition of the height κ from the two cuts is used on both sides, but is not listed by name. It is an assertion about given parameters, so it can travel with the counterexample. It needs no record of its own. Repair: write the short list out, with κ.
6. **Why b lies below the last entry of U: G, section 2** (a5). This uses q + 1 ≤ H. The condition is stated just above, but not where it is used. Repair: one clause.
7. **The forcing order is fixed: C, section 3** (a6). The text says that J fixes each condition p. The forcing formula also has the order P as a parameter. P lies in V_κ, so J(P) = P. Repair: say so.
8. **Room for the full witnesses: G, section 3, first paragraph** (b3). Their endpoints must lie below the domain end of J. The reason comes only in section 5. Repair: refer forward.
9. **The count of marks: G, section 5** (b4). The bound is right if Z counts as one of the l ordinary columns of a private block, which is the natural reading. Then the three extra intervals pay for K and the reserve at Y. Repair: say that Z is counted.
10. **The jump one passage later: V, section 3, item 3** (b5). E proves its transfer for J at the first common query. V uses it for g, one passage later. G, section 4, shows that whole signs move along. V cites that section only for the named parameters. Repair: cite it for the function h too.

## Points judged mistaken

None. Points 5, 6 and 9 are weaker than the reports put them, because the text has part of what they ask for.

## What I checked again

I followed these steps by hand. They carry the new argument, or a reader named them as able to change the verdict.

- **The cut b: G, sections 2 and 3.** Every witness f into T has c_T ≤ A(f). So its image under KJ has domain end at least K(J(c_T)), and J(c_T) is the critical point of K. That value is above A(K), hence above b. This is where the lowered critical point of K is needed. So b lies above X_h, below Y[0], and below every incoming domain at Y. The steps that normally use a minimum need only these three facts.
- **The two upper cuts: G, section 3.** P has critical point b and fixes X. So g = P·J ends exactly at P(b) = β. The point e(X,Y)c_X is above the domain end of a witness from X to Y, hence above b. So θ is above β.
- **The minimum lemma: M, section 2.** With no least eligible point, each child of the row z has a child that is again in z. So z is bad, although it has a child satisfying W. This contradicts the definition of W. No descending sequence is chosen, and the order of points is not assumed to be well-founded.
- **Both tests at upper cuts: M, section 3.** The new predicates stay formulas over the whole current structure. Only the outer quantifiers are bounded. So the two comparison words evaluate the same matrix at the same place.
- **The implication on fresh inputs: G, section 4.** For a further word N, the added letter ends at N(b), which is below N(Y[0]). So it is legal, and it carries the smaller source to the larger one.
- **No circle in the cover: V, section 2.** P is fixed first, then the test for P, then Q, then the family. P mentions neither Q nor the family. One endpoint gives at most one function.
- **The contradiction: V, section 3.** The jump g passes the test Q at β, and its graph on the product is a partial function that contains (a₀, a₁). The transported definition puts this function into the high family, which was said to omit a₁.
- **The scheme with a fixed source: H, sections 2 to 4.** The cut M* is the same under both transports, so ambient truth is compared with itself. The level s is chosen after the formula for the weaker requirement, so nothing refers to itself.
- **The forcing step: C, sections 2 and 3.** The cardinals with W exclude cofinal maps from lower ranks, before and after the forcing. Each of them is above the rank of the forcing. The further cardinals σ and ρ give room for all names.

I also ran a short script of my own. Of all families on indices 0 to 4 and 0 to 5, 272 and 2,647 satisfy the row law. This agrees with report a, and for 2,647 with report b and the source. Such families are far too small to contain an array.

## Not checked by anyone here

- A full formalization in PA. The transformation of proofs was checked as a plan, at the level of detail the notes give.
- The source paper by Hu, and standard facts such as the forcing theorem without Choice. They were taken on trust.
- [higher.md](../results/supercompact/increasing-lists-lower-bound/higher.md), [multiplicity.md](../results/supercompact/increasing-lists-lower-bound/multiplicity.md) and the upper bound for D. They are not part of the claim.

A machine check of G, sections 2 to 4, and of the base in S and E would remove most of the remaining doubt.

## Status

The status of this claim goes from draft to **checked by a second reader**, assuming earlier drafts. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- The assumed drafts are the step from D to jumps in [increasing-lists](../results/unf/increasing-lists/README.md), R sections 1 to 7, S, and H sections 1 to 4 with "Small forcing and W" in section 6. Both readers read these parts for this argument. All four files are still drafts, and this summary does not change their headers. A separate [summary](2026-12-31-claude-deletion-ji-upper-vopenka-summary.md) covers the claim that D implies UNF. The error it names is in an older upper bound argument, which is not used here.
- The argument also rests on E, which is checked by a second reader. If that status goes down, this one goes down too.
- Only the claim above is raised. The consequences that N adds (superstrong cardinals, Ord is Woodin, Weak Vopěnka, Ord is essentially subtle), the version with bounded multiplicity and the version for the weaker chain question stay draft.
- The header of N is changed. G, M, V and C keep their headers, because they hold further statements. The status is repeated on the [principle page](../principles/deletion.md) and the [page on UNF](../principles/unf.md), in the [list of principles](../principles/README.md), on the [definition page](../definitions/supercompact.md), on the [topic page](../results/supercompact/README.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/delayed-deletion-and-laver.md).
- The entry for the whole file in `history/sources.tsv` keeps its word, because the file holds the further statements named above. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take the ten points from here.
