# Report: the lower bound shared by Exact, Cover and Crossed Matchings

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/supercompact/exact-and-cover/Strength.md` and four files beside it, named below, at commit 52d517c586dd. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), one of two separate readers of this claim; the other reader's report was not seen
other vendor: yes
claim: Rank Exact, Rank Cover and both forms of Crossed Matchings each give, over PA, the statement of Lemma 5.3 of Friedman's 1998 Annals paper. So, over ZFC and assuming the rest of his Part 5, each gives the consistency of T. In the other direction, over PA, Σ⁰₁ soundness of T suffices for the principles.
verdict: holds with repairs named

Counts: 1 error, 1 gap, 2 minor points. The error is local and lies on a side route that the lower bound does not need. The gap is in the upper direction for Crossed Matchings only.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## The claim as I understood it

T is ZFC with a separate axiom "there is a d-subtle cardinal" for each standard positive d.

Friedman's Lemma 5.3 says the following. Take a word length r, a size p and a bounded existential order rule B. Then there is a finite closed family A of r-tuples of numbers, and a set E of p numbers with all its r-tuples in A. Score the tuples of A by recursion on their largest entry. The score of x is the least number j in the field of A for which B(x, j) holds, where B looks only at lower tuples and their scores. The default is the largest entry of x. On tuples from E of one order type, a score below the least entry must be the same for all of them, and below all their least entries.

The claim has three parts.

1. **Finite part, over PA.** Each of the four principles, used with a scoring rule that ignores sets, maps and copies, produces such an A and E.
2. **Import, over ZFC.** Friedman derives Con(T) from his Proposition A. Everything after Lemma 5.3 uses only that lemma, so Lemma 5.3 alone already gives Con(T).
3. **Upper part, over PA.** One ZFC proof, with the order as a variable, derives each finite instance from one degree of subtlety. So T proves each numerical instance, and Σ⁰₁ soundness of T makes all of them true.

## What was read

- **In full:** Strength.md, Return-maps.md, One-rank-expression.md, crossed-matchings.md, Rank-Exact-Cover.md and Exact-Cover-simplified.md, all in `results/supercompact/exact-and-cover/`; the principle pages `ec.md` and `xm.md`; the definition page of the finite subtlety scheme.
- **Checked line by line:** Strength.md, sections 1 and 6; Return-maps.md, sections 1 and 4; crossed-matchings.md, the statement and the lower bound; Rank-Exact-Cover.md, sections 1 to 3; Exact-Cover-simplified.md, section 4; One-rank-expression.md, sections 1 to 5.
- **Friedman's paper (arXiv math/9811187), looked up:** the definitions of Part 5 and Lemmas 5.1 to 5.13 with proofs; Lemmas 5.34, 5.49, 5.71 and 5.84 to 5.91; the statements of Theorems 2.1 to 2.3.

## Checked

1. **Return maps to Lemma 5.3.** Plain words form a closed family that contains all words of low marks. For j below the height of u, j in the field of that family, the constant word at j is in the family and is strictly lower. So it can nominate j. A number j at or above the height never matters, because the default is already at most j. For j below the height, the bound on witnesses in Friedman's B(x, j) is the height of x, as in the board's rule. Induction on height gives equal scores. With all marks below a, the cutoff min(a, min u) is min u, and the two cases of the regularity rule give exactly the definition of "regressively regular". The list length is one more than in B. Every step is a finite induction, so PA suffices.
2. **Crossed Matchings to Lemma 5.3.** The empty matching has empty domain, so it is eligible at every word, and its family contains D. An outer rule that ignores matchings and inner scores therefore gives the plain recursion on D. The regularity rule is stated on weak order types for all 2k+1 marks, which is what Lemma 5.3 asks. This argument uses only the source board, so it holds for Cover and Exact alike.
3. **Rank to rows (Rank-Exact-Cover.md, section 3).** I checked these points.
   - A least-value table gives a local coloring: the attaining list is the witness family, and the offered point is generated, so its image is defined.
   - Singletons are recognized by top rank 0, because relabelings fix 0.
   - The size of a code face gives the surjection, and so the number of low singletons to remove. Two witnesses for each of r lower rows make 2r, fewer than the size of the code.
   - A lower code enters only with its verifying face, so a face that merely looks like a code does no harm. Code colors do not depend on the chosen low singletons, by induction on height.
   - On a comparison face, the marks A with one higher mark Q, the color is the row score of A. The counting rule at size r+1 leaves at most r+1 small values for each test. So the vector over all tests takes at most (r+2)^t values, and finite product Ramsey applies.
4. **Rows to return maps (Exact-Cover-simplified.md, section 4).** The padded rows and the extra comparison rows are disjoint cases, because a strictly increasing row of length n at least r+2 is never padded. There are enough spare marks. The comparison row has least entry min(a, min u), and a sits in a fixed place. This gives the original regularity rule.
5. **The second route (One-rank-expression.md, sections 3 to 5).** Rank to Selectors, Selectors to Bids and Bids to return maps go through for plain entries. For entries that are sets there is finding 1. The size bound in Selectors to Bids is right: the top rank of an old entry is fixed by x, and the fixed points are exactly the points below a.
6. **Import from Friedman.** I searched the whole text after Lemma 5.3 for uses of Proposition A, Lemma 5.1 and Lemma 5.2. There are none before the statements of Lemma 5.85 and Theorem 5.91. Those two name Proposition A only as the working assumption of the part. I also read the chain from Lemma 5.3 to Lemma 5.13. Its recursions are of the form that Lemma 5.3 allows. One small slack is noted in finding 4. The theory in Theorem 5.91 is the scheme T, with the same definition of k-subtle.
7. **Upper part, Exact and Cover.** The statement at order n is a Σ⁰₁ sentence with n as a parameter. PA can build, for each n, a T-proof of it from one fixed ZFC proof, a numeral, and the axiom of T for degree n+1. This also works for nonstandard n, because the formal scheme has an axiom for every number. Σ⁰₁ soundness and the truth definition for Σ⁰₁ sentences then give the instance. The distinction between T and the single axiom "for every d" is kept. The fixed ZFC proof itself is sections 2 to 5 of Strength.md, which I took from the earlier review.

**Small computations, with a script of my own.**

- The recursion of Lemma 5.3 and the rule with a nominating first word agreed on 24,873 words from 1,500 random closed families, with random order rules. In 18,382 cases the score was below the default.
- The encoding of rows by sizes of unordered faces was tested for word length 2 on 60 random complexes of plain points, with the small code sizes 4, 5 and 6. All 18,264 valid codes had the intended row score, and 9,446 scores were below the default. Another 8,197 faces looked like codes but were not valid. They changed nothing.

These tests cover the two encodings only.

## Not checked

- Friedman's Lemmas 5.14 to 5.83 as proofs. I read some statements and the two compactness arguments. The consistency of T rests on this published text.
- Sections 2 to 5 of Strength.md as proofs. I read them and rely on the [earlier review](2026-12-31-claude-ec-xm-subtle-upper-summary.md). I had read that summary before I fixed my verdict, so I am not blind to its remarks on the lower bound.
- The theorems of Baumgartner and of Erdős and Rado.
- The equivalence of the separated forms in section 6 of One-rank-expression.md, beyond a plain reading, and the upper bounds in Return-maps.md and Rank-Exact-Cover.md. The claim does not use them.
- pointed-faces.md, rank-games.md and team-prices.md were not read. The claim does not depend on them.

## Findings

1. **Error, local.** Place: One-rank-expression.md, section 5, "B ⇒ O", the sentence that tests for missing ranks via z < 0.
   Problem: in section 1 the rank of p in S counts the members of S in [0, p), and [p < q] stands for the rank of q in {p, q}. The number −1 is not in [0, 0). So [−1 < 0] is the rank of 0 in {−1, 0}, which is 0. The test gives "false" for every z from −1 up, and does not detect a missing rank. The original question needs that test, because its rule sees "undefined" as a separate flag. So the reduction from Bids to return maps is not proved as written for rules that look at maps.
   Repair: z is missing exactly when [0 < z] = 0 and [z < 1] = 0. For z = 0 the second value is 1. For z at least 1 the first value is 1. For z = −1 both are 0. All comparisons that involve −1 can be built from this.
   Effect on the claim: none. The lower bound uses plain words only, where no rank is missing. The direct route in checks 3 and 4 does not use Bids.

2. **Gap, upper direction, Crossed Matchings only.** Place: Strength.md, section 7, "Crossed matchings", and section 6, "Uniform upper bound".
   Problem: section 6 derives the principles from Σ⁰₁ soundness of T, for the instance at n from an (n+1)-subtle cardinal. That covers Exact and Cover. For Crossed Matchings, section 7 treats one m = 2k+1 from an m-ineffable cardinal and stops. T has no axiom about ineffable cardinals, and the step to T, over ZFC or PA, is not written.
   Repair: a (2k+2)-subtle cardinal has (2k+1)-ineffable cardinals below it (Baumgartner, as Theorem 2.2 in Friedman). The proof in section 7 is uniform in k, r, t and the two tests. So the argument of section 6 applies with these four inputs as variables.

3. **Minor.** Place: Strength.md, section 6, "Lower bound with attribution".
   Problem: the paragraph treats the original Cover only. For the rank forms the reader has to combine it with the chain in section 1. That chain is displayed through Bids, where finding 1 sits.
   Repair: name the direct route: Rank-Exact-Cover.md, section 3, then Exact-Cover-simplified.md, section 4, then Return-maps.md, section 4. For the lower bound alone, plain entries suffice and the copying can be dropped.

4. **Minor, in the cited paper and not in the files here.** Place: Friedman 1998, proofs of Lemmas 5.10 and 5.12.
   Problem: a formula in his class may evaluate f only at tuples strictly below the largest displayed variable. In both proofs the formula evaluates f at a tuple that contains the largest displayed point of E. Examples are the comparison of two values when the two tuples have no common lower part, and the tuples moved to the top of E.
   Repair: display one more point of E above all others. This needs one more variable and one more point in E. Lemma 5.8 gives both, because its arity and size are free. In Lemma 5.12 the assumed arity 2t(r+2) already has room for one more variable. I see no effect on Lemma 5.13.

## What the result depends on

- Friedman's proof from Lemma 5.3 to Theorem 5.91. It is published. Only the parts named above were read here.
- The reductions in Rank-Exact-Cover.md, section 3, and Exact-Cover-simplified.md, section 4. Both are drafts. I found no error in the parts used.
- For the upper direction: the bounds from finite degrees of subtlety in Strength.md, sections 2 to 5 and 7, which are checked by a second reader, assuming published theorems.

## Confidence

- That the four principles give Lemma 5.3 over PA: about 97 percent. A rule of the finite statements that I misread would change this.
- That Lemma 5.3 gives Con(T) over ZFC: about 92 percent. The remaining doubt is the unread middle of Friedman's proof. A full reading of Lemmas 5.14 to 5.83, or an error found there, would change it.
- That Σ⁰₁ soundness of T suffices over PA: about 94 percent for Exact and Cover, and about 91 percent for Crossed Matchings once finding 2 is repaired. An error in the ZFC proofs from subtle or ineffable cardinals would change it.

With findings 1 and 2 repaired I would say "holds as written", assuming Friedman's published proof.
