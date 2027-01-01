# Report: Exact, Cover and Crossed Matchings from finite degrees of subtlety

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/supercompact/exact-and-cover/Strength.md`, `Rank-Exact-Cover.md` and `crossed-matchings.md` in the same folder, at commit d6163e714dbb. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source), all three files
reader: Claude (claude-opus-5-6), one of two readers who did not communicate
other vendor: yes
claim: one (n+1)-subtle cardinal gives the order-n instance of separated Rank Exact; one (2k+1)-ineffable cardinal gives Crossed Matchings with 2k+1 marks; over ZFC, Σ⁰₁ soundness of the finite subtlety scheme T implies Exact and Cover, and each of these implies Con(T)
verdict: holds as written

The last implication, to Con(T), rests on the later part of a published paper by Friedman. I read only parts of that paper. The rest of the verdict does not depend on it.

Short names below: **S** is `Strength.md`, **R** is `Rank-Exact-Cover.md`, **X** is `crossed-matchings.md`, **E** is `Exact-Cover-simplified.md`, **Fr** is [Friedman 1998](https://arxiv.org/pdf/math/9811187).

## The claim as I understood it

*Rank Exact at n.* There is a finite family K of finite sets of points, closed under subfamilies, with 2n+1 marked points, middle mark a and last mark b. There is an increasing map x on the points up to b. It fixes the points below a and moves a to at least |T|, where T is the range of x. Applying x to sets sends each old face to a face and preserves every "local" coloring. The initial parts of T that end at copied high marks lie in one face with all marks and their copies. For each coloring and each d, the marked d-sets that contain a take at most d values below their minimum. In Cover, T may be larger than the range. "Separated" means that in each set U the members below |U| form an initial segment.

*Crossed Matchings.* A word is scored by the least nomination that a test accepts. Partial increasing maps have a score of their own, and the main score may look at it. After copying by x, the map x itself is added as one more competitor, scored on words that mix old and new letters. The main scores must still copy.

*Strength.* T has one axiom "there is a d-subtle cardinal" for each standard d. The claim places Exact and Cover, in every form from separated Rank down to the original return-map question, between Σ⁰₁ soundness of T and Con(T). It also says that the instance with parameter n follows in ZFC from one cardinal of finite degree depending on n.

## Checked

I read S §§1 to 6, the crossed-matchings part of S §7, all of R, all of X, and E §§1 to 4. I looked up Fr §2 (definitions and Theorems 2.1 to 2.6), Fr §5.1 through Lemma 5.13, and Lemmas 5.84 to 5.91.

**Upper bound for separated Rank Exact.**

1. *Degrees.* Fr Theorem 2.2 gives an n-ineffable κ below an (n+1)-subtle cardinal. Theorem 2.1 lowers n-ineffable to ineffable, and Theorem 2.3 gives inaccessibility, so κ^{<κ} = κ. Definitions agree with those used here.
2. *Table lemma (R §2).* Both directions follow. A local color is generated in the diagram of a witness list, by taking the identity as relabeling. An offer on any isomorphic diagram is then at least the true color there. The converse uses an attaining list, or no witness for the default. The identification of a point with its singleton causes no trouble: a set whose top has rank 0 has one member.
3. *Finite number of tables.* The strict inputs of a vertex all lie above its strict outputs, so a descending path uses each vertex strictly at most once. The bound depends only on q = 4n+3. The mixed face has n + 3(n+1) = 4n+3 vertices, because low marks are fixed.
4. *Marks (S §2).* The high colorings have at most 2^κ values. For the low side, all tables, high choices and arities are coded in one ordinal below the first point. For two homogeneous tuples the sets {c} and {c'} agree below the smaller first point, and both codes are below it, so c = c'. Shorter tuples extend by a tail. This gives one value for each position of κ, hence at most d values.
5. *Shrinking (S §3).* The hull is closed under short sequences and has size κ, so κ < b < κ⁺. Every strict graph has fewer than κ pairs. So graphs in the hull collapse to legal graphs, and legal graphs through b lift into the hull. The cutoff is constantly κ on [κ, b] before and after. This is the decisive step, and it is correct. The ambient |p| for p ≥ κ is κ because b < κ⁺.
6. *The embedding (S §4).* The second hull W contains a surjection e from κ onto b+1. The tail filter of the homogeneous set measures every subset of κ in W. Fewer than κ many tails have a common tail, even for lists outside W. This gives Łoś, well-foundedness, critical point κ, and closure of N under sequences shorter than κ. Normality is not claimed and not needed. The set j(e)''κ equals j''(b+1), so j restricted to b+1 and its inverse lie in N. N then sees |b+1| = κ, so b < j(κ), and the cutoff j(d_κ) agrees with d_κ through b. So the target board through b is the old board. The inverse prefixes meet every size and order condition at the copied marks.
7. *Finite cut (S §5, items 1 and 2).* I checked Y ∩ (b+1) = A and Y ∩ ran J = J[A] from the definitions. An added image that is still old is fixed, since J(p) ≤ b forces p < κ. Restricting graphs to Y keeps all diagrams on retained faces, and restricted copies are copies of restrictions. All competing lists in the finite board are real lists, and attaining lists are present.
8. *Ranks (S §5, items 3 to 5; R §5).* The gap rule is triangular because l_{i+1} < t_i. No gap straddles the middle. The number of fresh members before J(p) in T is exactly the number of new points before p, so T is exhausted and |T| = b+1 ≤ x_a. The pointwise image of an old set has the required ranks. Each set has size one more than its last output and its tail starts above that, which is separation.

**Arithmetic upper bound (S §6).** The ZFC proof is uniform in n. Substituting a numeral uses one axiom of T, so each instance is a Σ⁰₁ theorem of T, and soundness gives the universal statement. No step uses the single axiom of U in place of the scheme.

**Crossed Matchings (S §7, with the last section of X).** I wrote the argument out in full.

1. Record on each (2k+1)-tuple all true formulas about its initial parts with parameters below its first point. Coherence gives a stationary set I that is indiscernible over parameters below both minima.
2. Regularity on I: take the value at a tuple that starts with the least point of I. It is below every first point, so it can serve as a parameter, and the value is constant.
3. Replace the middle mark and the later ones by members of I above the countable hull. To see that the hull map J fixes a hull ordinal β below a, use β and the earlier marks as parameters in a formula about the last k+1 marks.
4. J is a partial increasing map on κ, so it is already a competitor in the full board. Its domain is bounded below J(a), so it is eligible at Ju exactly when the first letter of u is at least a.
5. The finite cut: choose D, the kept maps and their witnesses inside the hull. Close the mixed words under witnesses for J in the full board. Then add to X the disqualifying edges, chosen at the largest first letter, and the hull ordinals among the letters just used. No new word is needed. With y = x, all edges and missing edges on displayed letters agree with J, so all scores are right. This gives Exact, and the same object satisfies the clauses of Cover.

**Lower bound.** I followed the direct route: separated Rank ⇒ Rank ⇒ the row version (R §3) ⇒ the original question (E §4) ⇒ Fr Lemma 5.3. In R §3, I checked that code sizes determine the order and repetitions of a row, that invalid codes cannot enter as lower rows, that the two-witness probe has exactly the score of its row, and that the finite Ramsey step uses a number of colors fixed before the board is chosen. In E §4, padded rows and probes are disjoint because n ≥ r+2. The plain part of either question computes Friedman's recursion Df exactly, with one extra lower word to nominate the output. Fr Lemma 5.5 uses Lemma 5.3 and not his Proposition A. Lemma 5.13 again speaks only about Df. A text search between the proof of Lemma 5.3 and Lemma 5.85 finds no mention of Proposition A or of Lemmas 5.1 and 5.2.

**What is excluded.** A measurable cardinal gives all finite degrees at once. If Exact or Cover implied, over ZFC, the consistency of ZFC with a measurable, that theory would prove its own consistency. So it does not, if that theory is consistent.

**Small computations of my own.** In 5,000 random configurations of the Exact conversion (4,839 with added points), all ranks on original points, including undefined ones, were as intended. So were the ranks of the copied sets, separation, |T| = b+1 and the exhaustion of T. I also recomputed the one-letter example in X: adding x changes the score of 4 from 4 to 0, and the repaired board keeps all scores. These tests do not touch the embeddings.

## Not checked

- Friedman's §§5.2 to 5.7 (Lemmas 5.14 to 5.83). The step from Lemma 5.3 to Con(T) is taken on trust as published. Baumgartner's theorems and the Erdős–Rado theorem are also taken on trust.
- The older proofs from supercompact and strongly compact cardinals (R §§4.2, 4.3; X, "Upper bounds"). I read them, but the claim does not use them.
- The literal-copy variants (S §6, first paragraph), Team Prices and the other comparisons in S §7. This verdict does not cover them.
- The reductions through Selectors and Bids (`One-rank-expression.md`), the equivalences with pointed faces, and E §3. I read the first and E §3 without checking each step. The route above avoids them.
- The supplied Python script in R was not run.
- The claim that the arithmetic reductions go through in PA was checked only for the absence of infinite objects.

## Findings

Errors: 0. Gaps: 0. Minor: 4.

1. Place: S §7, "Crossed matchings".
   Problem: minor. The section stops at the implication for a fixed k. It does not say that U proves the principle or that Σ⁰₁ soundness of T suffices.
   Repair: one sentence. A (2k+2)-subtle cardinal gives a (2k+1)-ineffable one, and the argument of S §6 applies, since the statement at a fixed input is Σ⁰₁.
2. Place: S §7, "Crossed matchings", with X, "Finite extraction" and last section.
   Problem: minor. The proof is spread over three passages, and two of them were written for other embeddings. The reader must see that sparse J has domain below J(a), and that hull letters added at the end create no new words. Both are true.
   Repair: one self-contained proof, as in steps 1 to 5 above.
3. Place: S §6, "Lower bound with attribution".
   Problem: minor. The text treats the original Cover. For the Rank forms the bound needs the reductions listed in S §1, which are drafts. The dependence is not repeated where the bound is stated.
   Repair: name R §3 and E §4 there.
4. Place: the short form of the claim, "so they do not reach supercompact or strongly compact cardinals".
   Problem: minor. This does not follow from the lower bound. It follows from the upper bound with Gödel's theorem, and only if ZFC with a measurable cardinal is consistent. S §6 and the principle page state this correctly.
   Repair: keep that condition in short summaries.

## Confidence

About 95 percent for the two upper bounds. About 90 percent for the lower bound, given Friedman's published theorem. An error in the full agreement of the shrunk board with the true board (S §3), or in the agreement of the target board with the old board (S §4), would change the verdict. So would a hidden use of Proposition A in the part of Friedman's paper that I did not read. A machine check of the finite conversion and of the table lemma would be the cheapest further test.

## What the result depends on

- `results/supercompact/exact-and-cover/Rank-Exact-Cover.md`, draft: table lemma, finite cut, conversion to ranks, reduction to rows.
- `results/supercompact/exact-and-cover/Exact-Cover-simplified.md`, draft: §4, for the lower bound only.
- `results/supercompact/exact-and-cover/Return-maps.md`, draft: statement of the original question and its lower bound.
- Friedman 1998, published: Lemma 5.3 through Theorem 5.91, for the lower bound only.
