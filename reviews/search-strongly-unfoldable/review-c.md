# Report: A search from strongly unfoldable cardinals: views and chosen cuts (repaired text)

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/weakly-compact/unfoldable-search/README.md` at commit 40509c9be2a2. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6); the repairs are by another instance of the same model
reader: Anthropic Claude (claude-opus-5-6), reader c. It wrote no part of the note, and read reports a and b only after its own reading
other vendor: no. The reader is the same model as the writer, so the two may share blind spots
claim: the present text of Theorems 1 to 5 and Propositions 6, 7 and 8, with the remark on consistency strength after Proposition 6
verdict: holds as written

## Verdict for each part

| part | verdict | assumed without proof |
|---|---|---|
| Theorem 1 | holds as written | nothing |
| Theorem 2 | holds as written | nothing |
| Theorem 3 (a), (b), and the falsity of Full Cuts | holds as written | nothing |
| Theorem 4, with n = 2^r · M | holds as written | nothing |
| Theorem 5 | holds as written | Higman's lemma, in Z₂ |
| Proposition 6 (a) | holds as written | shrewd and strongly unfoldable cardinals are the same |
| Proposition 6 (b) and the remark on consistency strength | holds as written | the same, and Rathjen's theorem as quoted from Lücke. The remark also uses that subtle cardinals are inaccessible |
| Proposition 7 | holds as written | nothing |
| Proposition 8 | holds as written | subtle cardinals are inaccessible, measurable cardinals are subtle |

## Checked

The passages that nobody had read came first.

- **Theorem 4, the count.** Over the empty set there are at most Σ_{s ≤ t} k^(s(s−1)/2) ≤ t · k^(t(t−1)/2) types. On R_{b−1} the number of tail points and all colours over {h₁, …, h_{b−1}} are constant. So adding h_b brings in only the b−1 pairs below h_b and at most t pairs with the tail. With u = r−1 the exponents sum to t(t−1)/2 + ut + u(u−1)/2 = (u+t)(u+t−1)/2, as stated. The halving step needs |R_{b−1}| ≥ 2, which holds for b ≤ r−1. The case r = 1 is fine. For a < b both h_a and h_b lie in R_{a−1}, and all of {h₁, …, h_{a−1}} lies below both. I also ran the recursion with exact rounding in the worst case for all k ≤ 4, t ≤ 4, r ≤ 7: no failure.
- **Theorem 3 (a), exact form.** For r ≥ 3 the cut h₂ is at least 1, so its predecessor separates it from h₃. For r = 2, t = 2 the special view v₀ has colour 0 on its tail pair, and every later view has colour 1 there. "At most t tail points" makes the larger t follow. The case t = 1, r = 2 is true with n = 2, as the text says. A program of my own, trying every map, found for cuts below 12 only the reflections from cut 0 in the first family, and none in the second.
- **Proposition 7.** The demands first made at a are a−2 pairs inside the chosen cuts and one pair with the cut. Each asks that the views v_{h_a}, …, v_{h_r} agree, at the cost of r−a factors 1/k. No colour is used in two demands. The sum is r(r−1)(r−2)/6. I checked the number of independent equations by a program for r from 2 to 12. With n^r ≤ k^e the expected number of good choices is at most 1/r!, which is below 1 for r ≥ 2. The statement for t > 1 follows, because views with one tail point are allowed there.
- **Proposition 8.** The number of facts of each kind is at most 2^|i|. In a witness only S and T can be the same point, and a joint colour handles that. As f fixes p, ξ and δ below i, the four facts pass to S*, T* in j. The code S of a family (S_ξ : ξ < δ) is a subset of i because i is closed under π. The image of the empty set is {0} ∩ {1}, by the intersection fact with δ = 2. So U is an ultrafilter on i that contains no singleton and is closed under intersections of fewer than i members. The last sentence follows, since i would be a subtle cardinal below the least one.
- **Remark after Proposition 6.** V_δ is a model of ZFC, and a cardinal that is shrewd in V_δ is strongly unfoldable in V_δ, because ZFC proves the equivalence. So the consistency statement follows.
- **The rest.** Theorem 1 (the chain of submodels and the collapse), Theorem 2 (all three directions, with the codes and the condition |m_i| = |i|), Theorem 3 (b), Theorem 5 (the reduction to words and the choice of the sets), and Proposition 6 (the sentences reflected, and that ranks recognise ξ ↦ V_ξ correctly) were gone through step by step.
- **The smallest case and the script.** The argument for n = 4 and the family for n = 3 were checked by hand. The script was read and run. It printed the text of section 9.

## The earlier findings

All are closed in the present text. Report a: 1 (bounds replaced), 2 (Full Cuts written out), 3 (α, β, α′ ≥ 1), 4 (same cardinal, consistency strength), 5 ("infinite i < j"), 6 (Higman's lemma "handled by"), 7 (quantifiers of the open question), 8 (remark cut). Report b: 1 (the condition on size is stated, and section 6 is limited to the forms treated), 2 (the equivalence is listed), 3 (title withdrawn).

## Not checked

- No source was opened. The facts in the last column of the table are taken on trust, and so is the wording of Lücke's definition and lemma in section 1, which report b compared with the source.
- The note on selectors named at the end of section 6.

## Findings

No error. One remark, with no repair needed.

1. Place: Theorem 4, "by induction |R_b| ≥ 2^(r−b)".
   Remark: the induction must carry the remaining power of k as well, that is |R_b| ≥ 2^(r−b) · k^(sum of the exponents still to come). The line before it shows this for b = 0, and the step is the displayed inequality.

## What the result depends on

No other result in this repository.
