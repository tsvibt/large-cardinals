# Report: Rank Exact, Rank Cover and Crossed Matchings from finite degrees of subtlety

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/supercompact/exact-and-cover/Strength.md`, `results/supercompact/exact-and-cover/Rank-Exact-Cover.md` and `results/supercompact/exact-and-cover/crossed-matchings.md` at commit d6163e714dbb. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), one of two separate readers of this claim; the other reader's report was not seen
other vendor: yes
claim: One (n+1)-subtle cardinal suffices for instance n of separated Rank Exact. One (2k+1)-ineffable cardinal suffices for Crossed Matchings with 2k+1 marks. Over ZFC, Σ⁰₁ soundness of the finite subtlety scheme T implies Exact and Cover, and each of these implies Con(T).
verdict: holds as written

Counts: 0 errors, 0 gaps, 5 minor points. The lower bound takes the later part of a published proof by Friedman on trust, as the source itself says.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## The claim as I understood it

Rank Exact asks, for each n ≥ 2, for one finite complex whose vertices are sets of numbers. It has 2n+1 marks with middle a and last b, and an increasing map x on the points up to b. The map fixes everything below a and moves a past b. Every local coloring must be preserved by x on every old face. The set T of values of x, cut off at each high copied mark, must lie in one face with the marks and their copies. On marked faces of size d containing a, a local coloring has at most d values below the minimum. Cover lets T be larger than the range of x. "Separated" adds a condition on every vertex.

The upper bound is a ZFC theorem with n as a variable: if an (n+1)-subtle cardinal exists, then the finite object for n exists. T has one axiom for each standard degree, so T proves each numerical instance. Σ⁰₁ soundness of T then gives the whole Π⁰₂ sentence. The lower bound says that Cover gives Friedman's Lemma 5.3, from which his paper derives Con(T) in ZFC.

Crossed Matchings scores words twice, and the copying map itself is added as a competitor in the second score. Its upper bound uses a (2k+1)-ineffable cardinal for 2k+1 marks, for all word lengths, list lengths and tests.

The last part of the claim is a consequence. A measurable cardinal has every finite degree of ineffability. So, if ZFC with a measurable is consistent, the principles do not imply its consistency over ZFC.

## What was read

- In full: `Rank-Exact-Cover.md`, `crossed-matchings.md` and the principle pages `ec.md` and `xm.md`. In `Strength.md`, §§1 to 5, the uniform upper bound, lower bound and exclusion paragraphs of §6, and the crossed-matchings part of §7.
- In part, as far as the lower bound uses them: `Exact-Cover-simplified.md` §§1 to 4, `Return-maps.md` §§1 and 4, `One-rank-expression.md` §§1, 2, 4 and 5.
- The published paper of Friedman (arXiv math/9811187): the definitions and Theorems 2.1 to 2.3 in §2, the definition of Df, Lemmas 5.3 to 5.13, Lemma 5.90 and Theorem 5.91.

## Checked

**Separated Rank Exact (`Strength.md`, §§2 to 5)**

1. *The hypothesis.* Friedman's Theorem 2.2 gives n-ineffable cardinals below an (n+1)-subtle one. Theorems 2.1 to 2.3 make them ineffable and strongly inaccessible. His homogeneity condition is the one used.
2. *Finitely many diagrams.* In each strict graph every input lies above every output, and no operation raises a point. So each visible vertex acts strictly at most once on a descending path. This bounds diagrams and tables before any board is chosen. The table lemma holds in both directions. The identity relabeling on the generated points forces the color to be a generated point.
3. *High marks.* A high tuple has at most 2^κ tables of values truncated at κ. This is a proper use of Erdős–Rado, since the preliminary segment may be as long as needed.
4. *Low marks.* The vector of answers on initial subtuples is coded below the first point, on a club. Coherence of singletons gives equal codes. Arity n is enough, because there are at most n low coordinates. For a face of size d the position of κ then decides the small color or blank. That gives at most d values, as clause 3 of the statement asks.
5. *Shrinking the board.* The hull has size κ and is closed under shorter sequences, because κ^{<κ} = κ. Graphs in the hull collapse to legal graphs. Every legal graph through the new top lifts to fewer than κ pairs in the hull, so it lies in the hull. The constant cutoff κ above κ is what makes this work. The new top b lies between κ and κ⁺. Scores agree by induction on height.
6. *The embedding.* The tails of the homogeneous stationary set decide every subset of κ in W, and fewer than κ tails meet in a tail. This gives Łoś, well-foundedness, critical point κ and closure of N under short sequences. The identity class need not represent κ, and the argument does not say that it does.
7. *The inverse is in N.* A surjection e from κ onto b+1 lies in W, and j(e) restricted to κ has range j''(b+1). So N contains this set and its increasing enumeration J. N also sees that b+1 has size κ, and hence b < j(κ). The cutoffs agree on the old segment. At copied high marks the cutoff is j(κ), so the inverse prefixes of size at most κ are legal there.
8. *The finite cut.* The closing process ends, since heights drop and branching is finite. Images of old faces bring the images of their attaining lists. The retained points satisfy Y ∩ (b+1) = A and Y ∩ ran J = J[A], because points of ran J that are at most b are fixed. All competing lists keep their diagrams, not only the attaining ones.
9. *Conversion to ranks.* The gap rule gives the intended ranks. Every set is separated, because its size is one more than its largest output and every moving input is larger than that. The blocks before old points above the middle match exactly the fresh members of T. So T is exactly the range of x, has b+1 elements, and x_a ≥ |T|.

**Crossed Matchings (`crossed-matchings.md`, last section, and `Strength.md`, §7)**

10. *Indiscernibles.* The set of codes of true formula instances with parameters below the first point is a regressive assignment on m-tuples, m = 2k+1. A homogeneous stationary set gives indiscernibility with parameters below both minima. This is a truth definition for one set-sized structure, so m may be a variable.
11. *Regularity of marks.* Comparing every tuple with one of smallest minimum makes the small value common to all tuples of the type and below every minimum.
12. *The shift.* The middle and later marks move above the countable hull. The two hulls are isomorphic. Hull points below a are fixed, by using the point itself and the earlier marks as parameters. The restriction to ordinals is a partial increasing map, so it is a matching on the full board. It is eligible at a copied word exactly when the first letter of the old word is at least a, since a is in its domain and its domain lies below the copied a.
13. *Extraction.* The source words D are fixed before the local family of the extra matching is computed. Adding to X the hull points used in that family adds letters but no words of D. All graph tests on displayed letters are then right, including false ones. One retained edge for each ineligible matching keeps every eligibility decision. In the target, a copied matching gives exactly the copied offers. The extra matching gives only offers that are real on the full board, so none is below the required score. Taking y = x gives Exact, and Exact gives Cover.

**Consequences (`Strength.md`, §6)**

14. *From T to the principles.* One ZFC proof with n variable, plus the axiom of the right degree, gives a T-proof of each instance. The quantifiers and the two theories T and U are kept apart correctly. For Crossed Matchings with parameter k, the axiom of degree 2k+2 is enough.
15. *From the principles to Friedman's Lemma 5.3.* In his definition of Df the witnesses have norm below that of the current word once the proposed value is smaller, so the strict height rule matches. Constant words nominate every smaller letter by reselection. His regularity condition is the one obtained. For Crossed Matchings the empty matching is always eligible, so a test that ignores matchings gives Df directly.
16. *From Rank Cover to the original Cover.* I followed the encoding by face size in `Rank-Exact-Cover.md` §3 in detail for rows of plain points, which is all the lower bound needs, and more lightly for general cards. The sizes used for codes and for comparison faces are disjoint. The number of witnesses never exceeds the face size. The palette for the Ramsey step has a size that depends only on the row length. I then followed `Exact-Cover-simplified.md` §4.
17. *The measurable cardinal.* The sketch that a normal measure gives every finite degree is correct. So is the use of the second incompleteness theorem.

**By script.** I wrote my own script, not the one in the source.

- 3000 random Exact configurations for the conversion to ranks. It compared every rank at original points, every copied old set, separation, and that the sequence exhausts T. No failure.
- 500 random small word families with random order tests. Friedman's Df and the recursion with a nominating first word agreed on all.
- The worked example in `crossed-matchings.md` and its repair. Both come out as stated.

## Not checked

- Friedman's proof after Lemma 5.13, up to Theorem 5.91. I only searched its text: from Lemma 5.3 up to the statements of the conclusions I found no other appeal to Proposition A. The theorem as printed starts from Proposition A, so entering at Lemma 5.3 rests on this reading.
- Baumgartner's theorems and the Erdős–Rado theorem. Their statements were used as published. The first were looked up in Friedman's paper.
- The literal-copy variants and the Team Prices part of `Strength.md`, and its other comparisons.
- The older upper bounds from strongly compact, supercompact and measurable cardinals (`Rank-Exact-Cover.md`, §§4.2, 4.3 and 6, and the first upper proof in `crossed-matchings.md`). They were read, but the new bounds do not need them.
- Whether the syntactic step in §6 also works in PA. The claim read here is over ZFC.

## Findings

All are minor. None affects the truth of a step.

1. Place: `Strength.md`, §7, "Crossed matchings".
   Problem: minor. The degree of subtlety needed from T and the resulting implication from Σ⁰₁ soundness are not written out. Only the ineffable cardinal is named.
   Repair: say that a (2k+2)-subtle cardinal gives the (2k+1)-ineffable one, and that §6 then applies with k as the variable.
2. Place: `crossed-matchings.md`, "Decisive weaker upper bound", second paragraph ("The previous proof of transfer now works by the hull isomorphism").
   Problem: minor. The earlier proof used an elementary embedding and a second ultrapower. The reader must redo it with the full board on κ as both source and target. Two facts are left unsaid: the extra map is ineligible at words whose first letter is below a because a itself is in its domain, and the domain of the extra map is bounded below the moved a because the hull is countable.
   Repair: one sentence for each, as in points 12 and 13 above.
3. Place: `Strength.md`, §6, "Lower bound with attribution".
   Problem: minor. The paragraph treats the original Cover. That Rank Cover reaches it depends on the chain in §1, whose proofs are in three other drafts. The paragraph does not say so.
   Repair: name the two steps used, for example `Rank-Exact-Cover.md` §3 and `Exact-Cover-simplified.md` §4.
4. Place: `Strength.md`, §5, item 2.
   Problem: minor. The equations Y ∩ (b+1) = A and Y ∩ ran J = J[A] are stated without a reason.
   Repair: add that b < j(κ), so a point of ran J that is at most b comes from below κ and is fixed.
5. Place: `crossed-matchings.md`, opening and "Upper bounds"; `Rank-Exact-Cover.md`, opening table.
   Problem: minor. Both pages still lead with the strongly compact and supercompact hypotheses. The first corrects itself only in its last section, to a measurable, and neither points to the finite-degree bound.
   Repair: a dated note at the top of each that points to `Strength.md`.

## Confidence

About 95 percent for the two upper bounds and for the step from Σ⁰₁ soundness. About 90 percent for the implication to Con(T), where the remaining doubt is mostly the unread part of the published proof. I would change the verdict if a later step of Friedman's proof used more than Lemma 5.3, or if some local coloring on the finite board needed a diagram that the finite cut does not keep.

## What the result depends on

- `results/supercompact/exact-and-cover/Rank-Exact-Cover.md`, §§2 to 5: draft. The parts used are covered by this report.
- `results/supercompact/exact-and-cover/Exact-Cover-simplified.md`, §§1, 2 and 4: draft. Read for the lower bound only.
- `results/supercompact/exact-and-cover/Return-maps.md`, §§1 and 4: draft. Read for the lower bound only.
- `results/supercompact/exact-and-cover/One-rank-expression.md`: draft. It gives a second route for the lower bound. The verdict does not need it.
