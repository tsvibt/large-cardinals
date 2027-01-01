# Report: Copying jumps with unique normal forms, section 4 (upper bound from a Vopěnka cardinal)

Written by Claude (claude-opus-5-6) on 2026-12-31 from [results/unf/copying-jumps/Normal-forms.md](../results/unf/copying-jumps/Normal-forms.md) at commit 281dfd22b6dc. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work. A second Claude job reads the same claim separately. I have not seen its report.
other vendor: yes
claim: ZFC plus "there is a Vopěnka cardinal" proves UNF. That is: for every positive integer n there is a finite chain with finitely many labeled jumps, closed under the product f\*g whenever B_g < A_f, such that the copying laws of section 1 hold, every point reduces by undo steps to exactly one root, there are at least n roots, and for consecutive roots b < d every point a < b is the first moved point of a jump with domain endpoint b and image endpoint below d.
verdict: holds as written

Confidence: about 95 percent that the theorem is proved by this argument, with only routine details to fill in. What would change it: an error in the published theorem of Hamkins used in the first step, whose statement I checked but not its proof; or a product or point below a working mark that escapes the cutoff argument. I looked for the second and found none.

## Checked

I read section 1 and all of section 4, and section 11 of [Vopenka-greedy-words.md](../results/unf/copying-jumps/Vopenka-greedy-words.md), where the version without colors is proved. Section 4 can be followed without section 11. Line numbers are those of Normal-forms.md. In my own words, with the details I supplied:

1. **Cited theorem (line 87).** I looked up the statement in an HTML copy of Hamkins, arXiv 1606.03778, through a tool that summarizes pages. For an inaccessible δ, "δ is a Vopěnka cardinal" is equivalent to "for every A ⊆ V_δ the (<δ,A)-extendible cardinals are stationary in δ". The definition includes j(κ) > λ. The paper's definition of a Vopěnka cardinal agrees with the one on the principle page. The use here is within the hypotheses.
2. **The filter (line 89).** Fewer than δ predicates are coded as pairs (tag, element). The tags lie below the critical point, so they are fixed, and the embedding preserves each predicate separately. A named ordinal β must be fixed. If the critical point κ were at most β < λ, then j(β) ≥ j(κ) > λ > β, a contradiction. So κ > β. The filter is proper, δ-complete and contains all tails.
3. **Least Vopěnka cardinal is not measurable (line 91).** Being a Vopěnka cardinal depends only on V_{δ+1}. The normal ultrapower contains V_{δ+1}, since it is closed under δ-sequences. So δ is a Vopěnka cardinal in M below j(δ), against leastness. Correct.
4. **Splitting (line 93).** If a positive set has no splitting into two positive pieces, the filter restricted to it is a δ-complete nonprincipal ultrafilter, so δ is measurable. Hence n positive cells exist. The coloring is fixed before the sets E_i are defined, so there is no circularity, and a predicate may name the coloring.
5. **The sets E_i (line 97).** They decrease: dropping predicates keeps extendibility, and E_1 ⊆ E_0 because critical points of such embeddings are measurable. Each contains some E(A), so it meets every cell unboundedly.
6. **Index bookkeeping (lines 99 to 105).** At the intermediate mark with index i, for 1 ≤ i ≤ n−2, all old points lie in E_{n−i+1}. So each has embeddings preserving C, E_0, …, E_{n−i}. Images of points of E_{n−i} stay in E_{n−i}. The marks are in E_n. At i = 1 the only old point is the first mark, in E_n. At i = n−2 the predicates run up to E_2. Old arrows preserve a longer list. The count is right.
7. **Products (lines 105 to 107).** For B_g < A_f the graph of g and both structures with their predicates are elements of V_{A_f}, as A_f is inaccessible. The predicates cut at a rank below A_f are definable in the structure, so f sends them to the same predicates cut at the image rank. Hence f(g) is again elementary for the predicates that f and g both preserve. The data formula, the square, injectivity, left distributivity, legality of both sides of the distributive law, and h(c_h) > A_h all follow by applying f. If B_g < c_f, then g is in V_{c_f} and is fixed, because c_f is in E_0.
8. **Finiteness (lines 115 to 119).** If h = f\*g ≠ g, then B_g ≥ c_f, so A_f < f(c_f) ≤ B_h < B_f. König's lemma for the forest gives a copier with infinitely many children. I checked the slide step by step: p(A_g) < t ≤ A_p forces A_g < c_p; the next right argument ends below A_g, so p fixes it; left distributivity applies since B_g < A_p and the right argument ends below A_g; the process repeats to the end of the spine. The result is p applied to a term with one leaf fewer. Its endpoint is below t, so p fixes it, against minimality. If no spine copier is high, every right argument ends below t, and induction on term size applies. Labels ending below t therefore form a finite set, because the copiers of domain below t branch finitely by the choice of t.
9. **Cutoff (line 121).** I redid both claims by induction on term size. For the points I used a joint induction on generation. Let f\*g be a product with f(c_g) < t. If A_f ≥ t, then c_g is fixed by f and is old by induction. If A_f < t, then c_g is below t, hence old, and some old arrow with the domain of f gives the same value. The old point set is closed under old arrows. The same works for the domain endpoint and for evaluated points. So no point below a working mark is ever added later.
10. **Roots (lines 109 to 111).** Every selected point that is not a mark has an actual undo step on a path to a mark. Every undo edge keeps the color. Marks have different colors. So marks are roots, no other point is a root, and the root of a point is the mark of its color. The supply condition follows from the choice at each mark, the next mark being above all earlier endpoints. At the first mark it is vacuous, since no point lies below it.
11. **Small cases.** n = 1 gives one point; n = 2 gives two marks and no arrows. I also wrote a separate short program for the two explicit four-root systems of section 3. It confirmed all copying laws, injectivity, unique roots, the supply condition, the bound A_f < B_h < B_f, and both cutoff claims at each working mark. Counts: 9 labels and 6 products; 12 labels, 18 products and 7 distributivity triples. The first list of normal forms agrees with the note.

No quantifier or base theory changes silently. The construction takes place inside ZFC with one Vopěnka cardinal, for all n at once. Satisfaction is only needed for structures that are sets.

## Not checked

- The proof of Hamkins, Theorem 8. Standard facts on measurable cardinals and ultrapowers were used from general knowledge.
- Sections 2, 3 (apart from the examples above) and 5. Section 4 does not use them.
- The lower bounds, and the other notes linked from the introduction.
- The project's own check scripts were not run; I read only comparisons.py.

## Findings

No error and no gap. Four minor points, none of which affects the verdict.

1. Place: section 4, lines 103 to 105.
   Problem: minor. The source height of the embedding is not stated. To get the target V_{f(b)+ω} one restricts an embedding whose source is higher than V_{b+ω}.
   Repair: say "take the source height above b+ω, then restrict".
2. Place: section 4, lines 105 to 107.
   Problem: minor. Old arrows preserve a longer list of predicates than new ones, and a mixed product keeps only the common part. The text says only "the predicates still being retained". Section 11 of the other note says it openly.
   Repair: add one sentence.
3. Place: section 4, line 121, last sentence.
   Problem: minor. The claim that no new point below t appears is a joint induction over products and evaluations, and only its ingredients are given. Item 9 above writes it out.
   Repair: add the two cases, A_f ≥ t and A_f < t.
4. Place: header, line 1.
   Problem: minor. The single word "open" can be read as covering the upper bound, which the principle page lists as a draft paper proof.
   Repair: give the statement and the upper bound separate statuses.

## What the result depends on

No other result in this repository. Section 11 of Vopenka-greedy-words.md (draft) is mentioned for comparison, and its argument is repeated here in full. External: Hamkins, arXiv 1606.03778, Theorem 8.

This job changed no status. Setting "checked by a second reader" and linking this report is left to the job that collects the reports.
