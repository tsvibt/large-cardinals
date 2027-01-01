# Summary of two reports: Exact, Cover and Crossed Matchings from finite degrees of subtlety

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-ec-xm-subtle-upper-a.md), [report b](2026-12-31-claude-ec-xm-subtle-upper-b.md) and the three files they read at commit 82e4558c5b5e: [Strength.md](../results/supercompact/exact-and-cover/Strength.md), [Rank-Exact-Cover.md](../results/supercompact/exact-and-cover/Rank-Exact-Cover.md) and [crossed-matchings.md](../results/supercompact/exact-and-cover/crossed-matchings.md). Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: One (n+1)-subtle cardinal gives the order-n instance of separated Rank Exact. One (2k+1)-ineffable cardinal gives Crossed Matchings with 2k+1 marks. Over ZFC, Σ⁰₁ soundness of the finite subtlety scheme T implies Exact and Cover, and each of these implies Con(T).
verdict: holds as written

T is ZFC with a separate axiom "there is a d-subtle cardinal" for each standard d. No error and no gap stands. Four minor points stand. The last implication, to Con(T), takes the later part of a published proof by Friedman on trust. For that reason only the upper bounds change status; see the end.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. They differ in coverage, and only on the lower bound.

- **Rank-Exact-Cover.md, section 3** (from the rank form to rows). Report a checked the encoding. Report b checked it in detail for rows of plain points, which is all the lower bound needs, and more lightly for the rest.
- **Friedman's paper.** Report a looked at Lemmas 5.84 to 5.91. Report b looked at Lemma 5.90 and Theorem 5.91 only. Neither read the proofs in between.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **Strength.md, section 7, "Crossed matchings"** (a1, b1). The section stops at a fixed k. It does not say that Σ⁰₁ soundness of T is enough for the whole principle. Repair: say that a (2k+2)-subtle cardinal gives a (2k+1)-ineffable one, and that the argument of section 6 then applies with k as the variable.
2. **The same section, with crossed-matchings.md, "Finite extraction" and the last section** (a2, b2). The proof is spread over three passages, and two were written for other embeddings. Nothing is missing for the conclusion. Repair: one self-contained proof. It should say that the full board on κ is both source and target, and that the extra map is not eligible at a word whose first letter is below a, because a lies in its domain.
3. **Strength.md, section 6, "Lower bound with attribution"** (a3, b3). The paragraph treats the original Cover. The bound for the rank forms also needs the reductions in section 1, which are drafts. Repair: name section 3 of Rank-Exact-Cover.md and section 4 of [Exact-Cover-simplified.md](../results/supercompact/exact-and-cover/Exact-Cover-simplified.md) there.
4. **The openings of crossed-matchings.md and Rank-Exact-Cover.md** (b5). Both still lead with strongly compact and supercompact cardinals. Neither file mentions Strength.md. Repair: a dated pointer at the top of each.

## Points judged mistaken, or not needed

- **"The domain of the extra map is bounded below the moved a" is left unsaid** (part of b2). It is said. The last section of crossed-matchings.md says that J sends a past all of its domain T. Step 4 of "Finite extraction" says that the domain lies below J(a), and draws the conclusion about eligibility.
- **The equations for Y in Strength.md, section 5, item 2, have no reason** (b4). The reason is one line from facts already given. Section 4 proves b < j(κ). So a point J(p) that is at most b has p < κ and is fixed. Item 1 says that an added face that is still old was fixed. A sentence would do no harm.
- **A short form of the claim leaves out a condition** (a4). The remark is right about the short form, but that form is not in the reviewed files. Strength.md, section 6, and the [principle page](../principles/ec.md) both state the condition, that ZFC with a measurable cardinal is consistent.

## What I checked again

By hand. I did not write a program; each reader did so separately for the finite conversion and for the worked example.

- **Shrinking the board (Strength.md, section 3).** A legal graph through the new top has fewer than κ pairs. Its preimage is a short list from the hull, so it lies in the hull. The cutoff is κ at every height from κ on, before and after the collapse. So the two boards agree in full. Report a names this as the decisive step.
- **The embedding (section 4).** The set j(e)''κ equals j''(b+1). It lies in N, and so do J and its inverse. N sees that b+1 has size κ, hence b < j(κ) and the cutoffs agree through b. The inverse prefixes meet every condition at the copied marks: size at most κ, inputs at least j(κ), outputs from κ up to b.
- **Low marks (section 2).** The value below the first mark depends only on the position of κ among the d marks. This gives at most d values.
- **The finite cut and the ranks (section 5).** The equations for Y, the gap rule, |T| = b+1 ≤ x_a, and separation.
- **Crossed Matchings.** A hull point β below a may lie above the earlier marks. So β and those marks must serve as parameters in a formula about the last k+1 marks. The indiscernibility allows this, since all of them are below a. I also checked that added letters create no new words, and that missing edges on displayed letters are kept as missing.
- **From T to the principles (section 6).** One ZFC proof with n as a variable, and one axiom of T for each numeral. The scheme and the single axiom are kept apart.

## Not checked by anyone here

- Friedman's proof after Lemma 5.13, as a whole. His theorem as printed starts from his Proposition A, and the source enters at Lemma 5.3. Both readers searched the text for another use of Proposition A and found none. That is not a reading of the proof.
- Baumgartner's theorems, as stated in Friedman's section 2, and the Erdős–Rado theorem. They are taken as published.
- The literal-copy variants, Team Prices and the other comparisons in Strength.md, sections 6 and 7.
- That soundness of T suffices over Peano arithmetic, and not only over ZFC.

## Status

These claims go from draft to **checked by a second reader**, assuming the published theorems of Baumgartner and of Erdős and Rado:

- one (n+1)-subtle cardinal suffices for the order-n instance of separated Rank Exact;
- so U proves Rank Exact and Rank Cover, and over ZFC Σ⁰₁ soundness of T implies them. U is ZFC with the single axiom that every positive d has a d-subtle cardinal;
- one (2k+1)-ineffable cardinal suffices for Crossed Matchings with 2k+1 marks.

[AGENTS.md](../AGENTS.md) and [README.md](README.md) allow this. Both readers went through the whole argument for these claims, neither wrote it, both come from the other vendor, and both say "holds as written". The argument uses sections 2, 4.1, 4.4 and 5 of Rank-Exact-Cover.md and parts of crossed-matchings.md. Both readers read those parts as steps of this argument.

These claims stay **draft**:

- Con(T) as a lower bound, for all the principles. The argument enters a published proof in the middle, and nobody here has read the rest of it.
- Crossed Matchings from Σ⁰₁ soundness of T. The source does not write the step out (point 1).
- The version over Peano arithmetic, and every other claim in the three files.

The header of Strength.md now names the checked claims. The headers of the other two files stay draft. The status is repeated on the principle pages [EC](../principles/ec.md) and [XM](../principles/xm.md), in the [list of principles](../principles/README.md), on the [topic page](../results/supercompact/README.md), in the [history table](../history/README.md), in a dated note in the [history entry](../history/lines/rw-unf.md), and on three definition pages: [n-subtle cardinals](../definitions/n-ineffable-and-n-subtle.md), [all subtle degrees](../definitions/all-subtle-degrees.md) and [the finite subtlety scheme](../definitions/finite-subtlety-scheme.md). The one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json` stay "draft", because the files hold other claims. Nothing under `site/` was changed, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take the four points from here.
