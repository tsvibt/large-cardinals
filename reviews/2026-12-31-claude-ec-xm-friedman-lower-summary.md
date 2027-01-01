# Summary of two reports: the lower bound shared by Exact, Cover and Crossed Matchings

Written by Claude (claude-opus-5-6) on 2027-01-01 from [report a](2026-12-31-claude-ec-xm-friedman-lower-a.md), [report b](2026-12-31-claude-ec-xm-friedman-lower-b.md) and the files they read at commit f06dc310cabe: [Strength.md](../results/supercompact/exact-and-cover/Strength.md), [Return-maps.md](../results/supercompact/exact-and-cover/Return-maps.md), [One-rank-expression.md](../results/supercompact/exact-and-cover/One-rank-expression.md), [crossed-matchings.md](../results/supercompact/exact-and-cover/crossed-matchings.md), [Rank-Exact-Cover.md](../results/supercompact/exact-and-cover/Rank-Exact-Cover.md) and [Exact-Cover-simplified.md](../results/supercompact/exact-and-cover/Exact-Cover-simplified.md). Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: Over PA, each of Rank Exact, Rank Cover and the two forms of Crossed Matchings implies the statement of Lemma 5.3 in Friedman's 1998 paper on finite functions. So over ZFC, granting the later part of his published proof, each implies Con(T). In the other direction, over PA, Σ⁰₁ soundness of T implies each of these principles.
verdict: holds with repairs named

T is ZFC with a separate axiom "there is a d-subtle cardinal" for each standard d. One error and one gap stand, and both have short repairs. Neither touches the lower bound. The error is in a side route, from Bids to the original question. The gap is in the upper direction, for Crossed Matchings only. The step from Lemma 5.3 to Con(T) takes a published proof on trust. The status stays draft.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 1 | 1 | 3 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 1 | 1 | 2 |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers. Both also say that they had seen part of an [earlier review](2026-12-31-claude-ec-xm-subtle-upper-summary.md) that touches the lower bound. Reader b read its summary before fixing a verdict. Reader a opened one of its reports while writing.

The reports contradict each other on no step. Both found the same error and the same gap. They differ only in the minor points.

## Points that stand

The number of each finding in its report is in brackets.

**Error**

1. **The test for a missing rank: One-rank-expression.md, section 5, "B ⇒ O", last sentence on tests** (a1, b1).

   In this note the rank of q in a set S is the number of members of S in [0, q), or −1 if q is not in S. The sign [p < q] stands for the rank of q in {p, q}. The text tests for a missing rank by "z < 0". But no number lies in [0, 0), so [z < 0] is 0 for every z, also for z = −1. More generally [−1 < q] is 0 for every q. A missing rank is never detected.

   The original question lets a test see "undefined" as a separate flag. So the implication from Bids to the original question is not proved as written, for tests that look at maps.

   **The repair works.** Exactly when z = −1, both [0 < z] and [z < 1] are 0. At z = 0 the second is 1, and at z ≥ 1 the first is 1. Call this test miss(z). It uses only the numbers 0 and 1, which every expression may use. The comparison "[p < q], or p is missing and q is not" is then right for all values from −1 up.

   **Effect.** None on the lower bound, for two reasons. The test needed for Lemma 5.3 looks at plain points only, where no rank is missing. And there is a direct route that does not use Bids: Rank-Exact-Cover.md, section 3, then Exact-Cover-simplified.md, section 4, then Return-maps.md, section 4.

**Gap**

2. **Crossed Matchings from Σ⁰₁ soundness of T: Strength.md, section 7, "Crossed matchings"** (a2, b2).

   Section 6 makes this step for Exact and Cover. Section 7 stops at one (2k+1)-ineffable cardinal for 2k+1 marks. T has no axiom about ineffable cardinals, and the step to T is written nowhere in the files.

   **The repair.** A (2k+2)-subtle cardinal gives a (2k+1)-ineffable one, by the theorem that section 2 already cites. The argument of section 7 uses one set-sized structure, so its satisfaction relation is definable, and one ZFC proof treats k, r, t and the two tests as variables. Each instance says that a finite board exists, so it is Σ⁰₁. Then the argument of section 6 applies.

   The [earlier summary](2026-12-31-claude-ec-xm-subtle-upper-summary.md) listed the same omission as a minor point, because its claim did not include this direction for Crossed Matchings. Here the claim includes it, so it counts as a gap.

**Minor**

3. **Which route carries the rank forms: Strength.md, section 6, "Lower bound with attribution"** (a3, b3). The paragraph treats the original Cover. The chain in section 1 goes through Bids, where point 1 sits. Repair: name the direct route given under point 1.
4. **Proposition A as a standing assumption: Strength.md, section 6, and Return-maps.md, section 4** (a5). Both files say that the printed theorem starts from Proposition A and that they enter the proof at Lemma 5.3. They do not say that Friedman assumes Proposition A throughout his Part 5, as report a found. So a later use of it must be excluded. Both readers searched the text and found none before the closing statements. Repair: one sentence that says this, and that a search is not a reading of the proof.

## Point judged mistaken

- **The extra lower word is only implied** (a4). It is stated. Return-maps.md, section 4, uses "an additional first word" to nominate, and runs the test on the rest. crossed-matchings.md reserves the first lower word and uses "the remaining lower words" as witnesses. Strength.md, section 6, says "one extra first lower word". The count follows at once.

## Point not decided

- **Slack in Friedman's Lemmas 5.10 and 5.12** (b4). Report b says that two formulas there evaluate the function at a tuple containing the largest displayed point, which his class does not allow. It proposes one more variable and one more point. This concerns the published paper and not the files here. I did not have the paper open, so I neither confirm nor reject it. It belongs to the part that the claim takes on trust. Anyone who reads that part in full should start there.

## What I checked again

By hand:

- **From the original question to Lemma 5.3 (Return-maps.md, section 4).** A point j of the field below the height has a constant plain word, by reselection, and that word is strictly lower. So every smaller output can be nominated. On words of low marks the cutoff min(a, min u) is min u, so the regularity rule is the one that Lemma 5.3 asks for, in the form both reports give.
- **Crossed Matchings (crossed-matchings.md, "Lower bound over ZFC").** The empty matching is eligible at every word and its family contains D. A test that ignores matchings and local scores gives the plain recursion on D. Only the source board is used, so Cover and Exact are treated alike.
- **From the rank form to rows (Rank-Exact-Cover.md, section 3).** The size of a code gives the order and repetitions of the row. At most 2r witnesses are needed, and a code has more than 2r+2 vertices. The comparison faces have r+1 vertices, so they are never codes. They contain a and have the minimum of the row, so the count allows at most r+1 small values.
- **From rows to the original question (Exact-Cover-simplified.md, section 4).** Padded rows and comparison rows are disjoint cases, since n ≥ r+2.
- **The upper direction for Exact and Cover (Strength.md, section 6).** PA can build the proof in T for each n from one fixed ZFC proof and one axiom of T. Σ⁰₁ soundness then gives the instance.

By a short script of my own: the failure in point 1, the formula miss(z), and the repaired comparison, for all values from −1 to 39. Both readers describe further small tests of the two encodings. I did not repeat those.

## Not checked by anyone here

- Friedman's Lemmas 5.14 to 5.83, as proofs.
- The theorems of Baumgartner and of Erdős and Rado.
- For this claim, the ZFC proofs from subtle and ineffable cardinals. They are taken from the [earlier review](2026-12-31-claude-ec-xm-subtle-upper-summary.md), which assumes those theorems.

## Status

Nothing is raised. "Checked by a second reader" needs the verdict "holds as written", and neither report gives it. The following stay **draft**:

- Con(T) as a lower bound, for all four principles;
- the upper direction over PA, for Exact and Cover. No finding touches it. But each report gives one verdict for the whole claim, so I do not raise a part of it here;
- Crossed Matchings from Σ⁰₁ soundness of T;
- the implication from Bids to the original question. Its proof fails as written at the test for missing ranks. I leave it at draft and do not call it open, because the repair is one formula and was checked.

The bounds that the earlier review raised do not use the faulty step, and keep their status.

I changed no proof and no status line. The findings are named in the review notes of the [principle page for Exact and Cover](../principles/ec.md#review-notes), and the repairs are asked for in the [ledger](../ledger/2026-12-31-claude-review-ec-xm-friedman-lower.md). The [page for Crossed Matchings](../principles/xm.md) already says that the step to soundness of T is not spelled out.

After the repairs, a second look can be limited to the changed sentence in One-rank-expression.md and the new paragraph in Strength.md, section 7. Con(T) would still rest on Friedman's published proof.
