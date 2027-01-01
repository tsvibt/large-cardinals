# Summary of two reports: F from weaker rank embeddings (the hypotheses D, S and J)

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-f-upper-rank-embeddings-a.md), [report b](2026-12-31-claude-f-upper-rank-embeddings-b.md), [the README of variable-prefixes](../results/f/variable-prefixes/README.md) ("the README"), [single-maps.md](../results/f/variable-prefixes/single-maps.md) and section 4 of [C-endpoint-upper.md](../results/f/columns-and-reflection/C-endpoint-upper.md) at commit f7fa3ba3827b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: ZFC + D proves F. Over PA, arithmetic Σ⁰₁ reflection for S proves F, and so does reflection for J, which asks for one map per marked triple. In reflection strength D, S and J lie below the earlier hypothesis B.
verdict: holds as written

The verdict is conditional. It assumes the tree algebra, the finite label system on which the tables are built. Its write-up is a draft: [F-upper-bound-audit.md](../results/f/full-domain-triples/reports/F-upper-bound-audit.md), parts U1 and U2. No error and no gap stands. Three minor points stand, all about wording. The status stays draft; the reasons are below.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written, assuming the tree algebra | 0 | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds as written, assuming the tree algebra | 0 | 0 | 3 |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. They differ in coverage, and only outside the claim.

- **README, section 7.2** (ultrahuge cardinals). Report a followed the argument and saw no wrong step. Report b read it as a sketch and did not verify it. The claim does not use it.
- **The intermediate hypothesis in README, section 6.1.** Report a read its definition in the cited review. Report b did not. The claim does not use it.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The letter J has two meanings** (a1, b1). In the README, sections 6.1 and 8, J is the hypothesis for the one-column principle, from C-endpoint-upper.md. In single-maps.md, and on the [principle page](../principles/f.md), J is the collection of the axioms I(n). Section 6.1 of the README also calls the first J "weaker" without saying than what. The comparison meant is with the other hypotheses of the one-column note. No implication between that J and D is claimed, as section 8 says. Repair: rename one of the two, and say what "weaker" is measured against.
2. **How a tree is coded as a set: single-maps.md, section 3.1** (a2, b2). The proof of display (5) bounds the ranks of raw codes, but does not say which code it uses. The audit that it cites does fix one in U1: finite paths, with masks and a separate identity tag as data, and the same symbol e at all widths. The proof of (5) reads as if the code were a mask together with the graph of the child rule. The bounds hold for both codes, because they are limit ordinals and each code adds only finitely many steps of rank. Repair: one sentence naming the code and the small symbol for the identity.
3. **"One map per triple" is a short form** (b3). The axiom I(n) also asks for two cuts at each mark, the inequalities (3) and the substructures in (4), all chosen together. Section 2 of single-maps.md says so. The title, the "Result" section and the row on the principle page do not. Repair: add "with simultaneous bounds at the marks".

## Points judged mistaken

- **Lists of at most two marks** (a3). Report a asks for a sentence on n ≤ 2, where there is no triple. Nothing is missing. The construction then has no row to choose, and the cuts and the identity remain. Section 5.3 of the README covers this case without change: it uses only laws that the cuts satisfy, and the cuts realize the marks. Single-maps.md restricts its rank-model statement to n ≥ 3 where that is needed.
- **From cofinal source heights to cofinal lengths: README, section 5.1** (a4). Report a says that this passage is not stated. It is. Section 5 allows every length l with b < l < r for each map. Section 5.1 then says that "the available lengths l are cofinal in c". The class is taken among these candidates, so its lengths are cofinal by regularity of c.

## What I checked again

I went through these steps by hand. I did not read the whole proof again as a third reader. They include the three steps that report a most wanted repeated. I did not repeat the legality tests in section 4 of C-endpoint-upper.md, which both readers checked at every prefix.

- **README, display (5).** The value ξ is fixed before the test height t₀. The map H is a legal test case for the transferred bound: its source height R₀ lies between λ and ν, its target height D₀ is above ν, and its graph lies in the rank at D₁. H and U are restrictions of the same j, so the contradiction is R₀ < R₀.
- **README, section 3.3.** The images of the two families of sets under U, with their parameters, are the tests stated in the text.
- **README, section 5.2.** The induction on terms, with a variable row on the left and any element on the right. The product depends only on the restriction of the right factor to b, which lies in the algebra fixed earlier.
- **Single-maps.md, display (5).** All four cases for a generator, above all b < d < c. When the length of the restricted mask is b, its image is c, and c is required to lie in the substructure. The second half of (5) uses only the first half at the smaller mark b, so there is no circle.
- **Single-maps.md, section 3.2.** The order of the choices of ℓ_d, of the finished maps, of h_d and of the next families.
- **The example of size 32.** A short script of my own confirms that the table without the label 1 is closed and left distributive and has the stated order. Rows 17, 13, 3, 2 witness the four triples, and row 17 passes the interval rule. This tests the example only.

## Not checked by anyone here

- The general proofs in the tree algebra, as part of this claim. They are covered by the two reports on another claim, [a](2026-12-31-claude-f-upper-almost-2-huge-a.md) and [b](2026-12-31-claude-f-upper-almost-2-huge-b.md). Both say "holds as written". Report b there puts most of its remaining doubt in this part, at infinite widths.
- Hu's Theorem A, used only for the comparison with the [Laver period principle](../principles/lt.md).
- The published definitions behind section 7.2 of the README.

## Status

The status stays **draft**. Both reports cover the whole argument for the claim and both say "holds as written". So [README.md](README.md) would allow a status such as "checked by a second reader, assuming the tree algebra, which is a draft". I did not set it, for two reasons.

1. Both readers took the tree algebra as given. Every step from the hypotheses to F uses it, and its own status is draft.
2. The header of each file gives one status for the whole file. The README also claims section 7.2, which report b did not verify. A raised status could be read as covering it.

What would settle it: a decision on the tree algebra from the reports on the almost 2-huge bound, and headers that name this claim separately. I changed no header, no principle page and no other report. There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take the three points from here.
