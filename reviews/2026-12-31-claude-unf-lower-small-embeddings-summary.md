# Summary of two reports: small embeddings between ranks from UNF

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-unf-lower-small-embeddings-a.md), [report b](2026-12-31-claude-unf-lower-small-embeddings-b.md) and the three files they read, at commit 281dfd22b6dc. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for all three files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: PA with UNF proves uniform Π⁰₂ reflection for T₁ = ZF + "Ord is essentially subtle" + "at least k weakly supercompact cardinals" for every k, and for T₂ = ZFC + "Ord is essentially subtle" + "at least k measurable cardinals" for every k.
verdict: holds as written

No error and no gap stands. Eight minor points stand. They ask for clearer wording or an added count, not for a changed argument.

The files:

- **E**: [UNF-embeddings.md](../results/unf/copying-jumps/UNF-embeddings.md), which states the claim and holds the new step
- **S**: [UNF-sets.md](../results/unf/copying-jumps/UNF-sets.md), the interpretation of set theory
- **R**: [UNF-reflection.md](../results/unf/copying-jumps/UNF-reflection.md), sections 1 to 7, the arrays and the arithmetic

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 85 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 80 percent |

Both readers went through all of E and S, and R sections 1 to 7. They are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

Report a read the files at an earlier commit, a35e749c09d6. The three files are the same at both commits.

## Where the reports differ

They contradict each other on no step. Their minor points overlap in one place, the missing count in E, section 8.

## Points that stand, all minor

1. **"Any strict future slot": E, section 5, the paragraph on a given parameter x** (a1). The relation D asks for equality on every slot. The sentence can be read as asking for one. The argument gives all of them: on the points and labels below n, both J after KI and KJ act as J. Repair: say "every".
2. **No count for the whole proof: E, section 8** (a2, b4). R and S each give a number of columns and marks. E only says which waits and ranks to take into account. It also describes the case of k cardinals in a few sentences, where k may be a nonstandard number inside PA. Nothing in the plan fails: one derivation is repeated for each of the k past columns with the same last cut, and the results are joined by cuts. Repair: state the height, the number of columns and the induction on k.
3. **"Allowed" words: R, sections 2 to 4** (a3). The definition of K in section 4 uses the word "allowed". Its meaning, a word that fixes B pointwise, is given only under "Transport" in section 2. So it is there, but not as a definition. Repair: define it before K.
4. **Old classes and their images: E, section 7** (a4, first half). "h fixes every ordinal below κ" treats an old class and its image under inclusion as the same. Section 6 sets this up. Repair: one reminder.
5. **The formula for κ: E, section 7** (a4, second half). The text says to use the defining formula for κ, but does not put it in the list of formulas that both routes carry. Repair: add it to the list.
6. **The definition of weakly supercompact: E, introduction** (b1). The critical point κ̄ is used before it is introduced. That κ̄ lies below κ is not said. It follows, since κ̄ ≤ γ̄ < κ. Repair: say "with critical point κ̄ < κ".
7. **Which cut is used where: E, section 6** (b2). The text names the facts for m′ and n′, and says only in general terms that the same holds for m and n. Repair: list the four cuts once, each with the map that supplies it.
8. **The height of the source rank: E, section 8, first paragraph** (b3). "Choose γ large enough" does not by itself control γ̄. The remark just before it does: the target has a limit ordinal above κ, so the source has one above κ̄. Repair: refer back to that remark.

## Points judged mistaken

None. Points 3 and 7 are weaker than the reports put them, because the text has part of what they ask for.

## What I checked again

I followed these steps by hand. They are the ones that both reports call the most delicate, or that they name as able to change their verdict.

- **The equality Iu = Py: E, section 4.** P and D₀ fix all points and labels below n. So on the support of u the map I acts as P·W, and there P·W equals PW by the square. Both sides are taken at the time P(T₀), which is strictly later than T₀. So Py is the slot of u that D(W,u,y) names, and it is Iu.
- **The letters are legal: E, sections 4 and 5.** The letters of W end below the query of T, which lies in the domain of P. In section 5 the jump N·J ends at N(B(J)), below the new time. This uses B(J) < t, which the reserve jump K provides.
- **The transfer (1): E, section 5.** For arbitrary fresh inputs, a witness W, y for the larger record gives the witness W(N·J), y for the smaller one. The tuple y at which the formula is tested is the same. The word carries the smaller source to the larger one by the square. With both signs and the four exactness statements, (1) follows by propositional logic.
- **Slots and old records: E, section 2.** A slot for a word depends only on what the word does through the top of the label. Slots lead only to strictly later times, so the list of labels is not circular. An old record fills the new slots, because a word that acts through the top also acts at the earlier source time.
- **New parameters at the lower cut: E, section 6.** The small-row scheme is installed as a universal statement before the comparison. So it may be used afterwards with objects from the other side. The order m < n < m′ < n′ < t and κ < λ < κ′ hold.
- **The embedding as a set: E, section 7.** The graph is a definable part of one row, so the scheme at n′ codes it. The bound γ̄ < λ < κ′ and the critical point κ contradict the transported denial. Elementarity covers every internal formula code, because satisfaction is one formula in the finite list.
- **Choice: E, section 8.** The derived measure lies in the source rank. Its restriction to the sets hereditarily definable from ordinals and the finite list of measures belongs to that class. The scheme for Ord passes down with the list as an extra parameter.
- **The base: S, section 5, and R, sections 4 and 5.** I followed the two-record comparison, the compression rule and the numerical induction.

I ran no program. Both readers tested the product laws by script on the small examples of [Normal-forms.md](../results/unf/copying-jumps/Normal-forms.md). Those examples are far too small to contain an array.

## Not checked by anyone here

- A full formalization in PA. The transformation of proofs was checked as a plan, at the level of detail the notes give.
- The source paper by Hu. The readers checked the arguments as the notes give them.
- Standard facts of set theory, such as Gödel's constructible universe and definability from a finite list of parameters. They were taken on trust.
- The later notes that start from this step: higher images, measures, extenders, core model, two collapses. A correct first step does not make them correct.
- The further remark in E, section 8, that in ZF there are unboundedly many measurable cardinals below each weakly supercompact one of the list. It is not part of the claim.

A machine check of E, sections 1 to 5, would remove most of the remaining doubt. Both reports say so.

## Status

The status of this claim goes from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- The argument uses S and R, sections 1 to 7. Both are drafts. Both readers read them as parts of this argument. Their own claims have no report, so their headers stay as they are, and the status line of E says so.
- The header of E is changed. The status is repeated on the [principle page](../principles/unf.md), on the [definition page](../definitions/weakly-supercompact.md), on the [topic page](../results/unf/README.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/huge-extendible-supercompact-strong-vopenka.md).
- Every stronger bound for UNF stays draft.
- The entry for the whole file in `history/sources.tsv` keeps its word, because the file holds the further remark named above. The site has no record of E, and nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits E or R can take the eight points from here.
