# Report: the lower bound shared by Exact, Cover and Crossed Matchings

Written by Claude (claude-opus-5-6) on 2027-01-01 from `Strength.md`, `Return-maps.md`, `One-rank-expression.md`, `crossed-matchings.md` and `Rank-Exact-Cover.md` in `results/supercompact/exact-and-cover/`, at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source), all five files
reader: Claude (claude-opus-5-6), one of two readers who did not communicate
other vendor: yes
claim: Rank Exact, Rank Cover and both forms of Crossed Matchings each give the statement of Lemma 5.3 of Friedman 1998, hence over ZFC, granting the rest of his Part 5, Con(T); conversely, Σ⁰₁ soundness of T implies the principles already over PA
verdict: holds with repairs named

Short names: **S** is `Strength.md`, **M** is `Return-maps.md`, **B** is `One-rank-expression.md`, **X** is `crossed-matchings.md`, **R** is `Rank-Exact-Cover.md`, **E** is `Exact-Cover-simplified.md`, **Fr** is [Friedman 1998](https://arxiv.org/pdf/math/9811187).

## The claim as I understood it

*Friedman's Lemma 5.3.* Fix positive r and p, and a bounded existential test B(x, j) built from order comparisons. It may look at finitely many r-tuples of smaller maximum and at their values. For a finite set A of r-tuples closed under reusing coordinates, define f on A by recursion on the maximum. The value f(x) is the least letter j of A with B(x, j) true, or max x if there is no smaller one. The lemma says that some A contains the full cube on p letters, and f is regressively regular there. That means: for each order type, if one value is below the minimum of its tuple, then all values of that type are equal and below the minimum of their tuples.

*Lower bound.* Each of the four finite principles implies this lemma for all r, p and B. The implication is arithmetic, and is said to be provable in PA. Friedman derives Con(T) from Lemma 5.3 in ZFC, where T is ZFC with a separate axiom "there is a k-subtle cardinal" for each standard k. So each principle implies Con(T) over ZFC. No step gives Con(T) over PA, and the source says so.

*Upper direction.* T proves each numerical instance of a principle, and PA can verify this uniformly. So the single sentence "every Σ⁰₁ theorem of T is true" implies the principle over PA.

## Read and not read

Read in full: S §§1 and 6, and the crossed-matchings part of S §7; all of M, B and X; R §§1 to 3 and 5; E §§1 to 4. I read R §4 and S §§2 to 5 but did not check them again. In Fr I read the part from the definition of inductive systems to Lemma 5.13, and Lemmas 5.85 to 5.91.

R §5 is a finite conversion for the upper bound. The lower bound does not use it. The step that matters for the lower bound is R §3, or B §4.

Relied on without checking:

- Fr Lemmas 5.14 to 5.84.
- The ZFC proof of the Exact and Cover instances from one cardinal of finite degree (S §§2 to 5), and of Crossed Matchings (S §7). An [earlier summary](2026-12-31-claude-ec-xm-subtle-upper-summary.md) covers them.
- `pointed-faces.md` and `rank-games.md`. The argument does not need them.

While I was writing this report I opened one of the two earlier reports behind that summary. It contains a short check of the same lower bound. I had gone through the reduction by then, but this reading is not blind to that report.

## Checked

1. **M §4, Original to Lemma 5.3.** Use t+1 lower words for a test with t witnesses. The first word nominates, the others are the witnesses.
   - Each letter j below max x has a constant word in the plain family, by reselection. That word has height j, so it is allowed.
   - No letter of height max x or more can be nominated.
   - The plain words form a closed family whose letters are exactly its field. Every score is such a letter. By induction on height the score is Friedman's f.
   - Friedman's bound on the witnesses is the maximum of x and j together. For j below max x this is max x, so the two rules agree.
   - On words of low marks, min(a, min u) is min u. The regularity clause is then Friedman's definition. It needs p low marks.
2. **X, lower bound.** The empty matching is always eligible. With a test that ignores matchings and local scores, the outer score is the same recursion. The regularity clause there has no cutoff at a, so any p marks serve. Nothing about the copy is used, so Exact and Cover are treated alike.
3. **Exact implies Cover.** I checked the clauses for M (the inverse is defined at every copied point, with values at most b, below x(a)), for R (by definition) and for X (all three Cover clauses hold for y = x).
4. **R §2, the half of the table lemma needed here.** A least-value table calculation is a local coloring. A relabeling that carries a face and an attaining list to faces, and keeps the list's colors, carries the whole diagram. So it carries the offer. For a default value no witness is needed.
5. **B §4, Rank to Selectors.**
   - The size of a code determines the order and repetitions of the row, and how many low points to remove.
   - A lower code counts only with its verifying face, so false codes cannot enter.
   - There are at most 2n witnesses, and a code has more than 2n+2 vertices.
   - The probe of a row with d distinct entries has d+1 vertices and needs two witnesses. This fits for d = 1. It is smaller than any code, so it does not disturb the codes.
   - The number of colors for the Ramsey step is fixed before the board is chosen.
6. **B §3, the common board for a finite list.** Low anchors give correct scores. High anchors keep the minimum and the last entry a. The two cases are disjoint.
7. **B §5, Selectors to Bids.** I followed the shift by two points, the size bound |U| ≤ a from copying, and the threshold a+2.
8. **B §5, Bids to Original.** Padded rows and probes are disjoint because n ≥ r+2. The probe of u with last entry a has exactly the score of u and the minimum min(a, min u). One identity used here is false as written: see finding 1.
9. **The second route, R §3 and then E §4.** This goes from Rank to the original question without the false identity.
10. **Fr, where the lemma enters.** Lemma 5.5 uses Lemma 5.3. I checked that the recursion in its proof has the form Lemma 5.3 allows: the earlier coordinates it reads belong to tuples of smaller maximum, and the value max x can always be offered. Lemmas 5.6 to 5.8 and 5.13 continue from there and speak only of f. Friedman states at the start of Part 5 that his Proposition A is a working assumption throughout. So its later use had to be looked for. A text search after the proof of Lemma 5.3 finds no mention of Proposition A, of decreasing assignments, or of Lemmas 5.1 and 5.2, until the closing statements from Lemma 5.85 on.
11. **S §6, uniform upper bound for Exact and Cover.** The instance "a board of order n exists" is Σ⁰₁. One ZFC proof with n as a variable becomes a T-proof of each instance by substituting a numeral and citing one axiom of T. PA sees this for all n, nonstandard ones included, because T is given by a recursive list of axioms. PA also proves that the fixed ZFC proof is a proof. Then Σ⁰₁ soundness gives the universal statement. Plain consistency would not be enough here, and the text does not claim it.

**Small computations of my own.**

- On 400 random closed families with r ≤ 3 and random order tests, Friedman's recursion and the nominating game gave the same values (6,690 values below the default).
- For r = 2 and one witness, I computed colors on codes in random complexes on 14 points, following the code sizes and verifying faces. All 94,562 codes of retained rows had Friedman's value for their row, and 55,569 of these values were below the default.

## Findings

1. Place: B §1, "Write [p<q] for r_{p,q}(q)", used in B §5, *Bids to Original*, last sentence on tests ("tests for missing ranks via z<0").
   Grade: **error**, local, and not used by the lower bound itself.
   Problem: with the definition of rank given in B §1, a set {−1, q} gives q the rank |{−1, q} ∩ [0, q)| = 0. So [−1 < q] evaluates to 0 for every q ≥ 0, although −1 is smaller. In particular "z < 0" is never detected, and a missing rank is not recognized. B §1 says that computed numbers may include −1, so the case does occur. The implication from Bids to Original, which S §1 cites, is therefore not proved as written for tests that look at maps.
   Repair: the expression NOT([0<z] OR [z<1]) is 1 exactly when z = −1. Call it miss(z). Replace [p<q] by [p<q] OR (miss(p) AND NOT miss(q)). I checked both formulas by computer for all values from −1 to 6. They use only the ranks and the numbers 0 and 1 that the definition allows.
   Effect on the claim: none. The test for Lemma 5.3 concerns plain points only, and its ranks are all defined. The route in item 9 also avoids the identity.

2. Place: S §7, *Crossed matchings*, for the second half of the claim.
   Grade: **gap**, easy to fill.
   Problem: S §6 proves the step from Σ⁰₁ soundness to the principle, over PA, for Exact and Cover. For Crossed Matchings S §7 stops at one (2k+1)-ineffable cardinal. Neither S nor X says how soundness of T follows from that. The principle page already notes this.
   Repair: a (2k+2)-subtle cardinal gives a (2k+1)-ineffable one, by Fr Theorem 2.2. The structure used in S §7 is a set, so its satisfaction relation is definable and the proof is one ZFC proof with k, r, t and the two tests as variables. Each instance is Σ⁰₁. The argument of S §6 then applies word for word. This should be written down.

3. Place: S §6, *Lower bound with attribution*, and R §1.
   Grade: **minor**.
   Problem: S proves the reduction for the original Cover and leaves Rank to the chain in S §1. R §3 and B §§3 to 5 carry the proof. A reader of S §6 alone does not see where the unordered faces and the count "at most d values" become a statement about ordered words.
   Repair: cite R §3 with E §4, or B §§3 to 5, at this place.

4. Place: X, *Lower bound over ZFC*, and M §4.
   Grade: **minor**.
   Problem: the number of lower words must be one more than in Friedman's test. This is only implied by "reserve" and "additional".
   Repair: state that the input t is Friedman's t plus one.

5. Place: S §6 and M §4, on the use of Fr after Lemma 5.3.
   Grade: **minor**.
   Problem: Friedman's blanket assumption of Proposition A in Part 5 is not mentioned. S says only that the printed theorem starts from Proposition A.
   Repair: say that the later lemmas were searched for a further use of it, with the result in item 10. A search cannot exclude an unstated use.

## Verdict

**holds with repairs named.**

Errors: 1. Gaps: 1. Minor: 3.

The implication from all four principles to Lemma 5.3 holds over PA. The consequence Con(T) over ZFC holds if Friedman's Lemmas 5.14 to 5.84 are correct and make no hidden use of Proposition A. The PA upper direction is proved for Exact and Cover, granting the separate upper bound. For Crossed Matchings it needs the paragraph in finding 2.

Confidence: about 97% for the implication to Lemma 5.3. About 93% for Con(T) over ZFC; the difference is the unread part of Friedman's proof. About 94% for the upper direction over PA, which rests on the upper bounds I did not check again.

What would change it: a use of Proposition A hidden between Fr Lemmas 5.14 and 5.84; an error in those lemmas; or a board on which a local coloring fails to follow the code calculation of B §4.

## What the result depends on

- The reductions in `One-rank-expression.md`, `Rank-Exact-Cover.md` §3 and `Exact-Cover-simplified.md` §4: draft. The parts used here are covered by this report.
- The upper bounds from finite degrees of subtlety in `Strength.md` §§2 to 5 and 7: checked by a second reader, assuming published theorems ([summary](2026-12-31-claude-ec-xm-subtle-upper-summary.md)).
- Friedman 1998, Theorem 2.2 and Lemmas 5.5 to 5.91: published, not from this project.
