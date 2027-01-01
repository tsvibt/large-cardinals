# Report: Two Ramsey lengths, a countable statement for weakly compact cardinals, and its exact strength (reader c, on the repaired text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/weakly-compact/ramsey-lengths/README.md) at commit bb4daa12ee57. The SHA-256 of the file read begins with 9a796baaf8ab. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6). The repairs are by another job of the same model
reader: Anthropic Claude (claude-opus-5-6), a fresh job that wrote neither the note nor the repairs, and opened reports a and b only after it had its own verdict on every part
other vendor: no. Writer, reviser and all three readers are the same model, so they can share blind spots
claim: Theorems 1 and 2, Corollary 3 (parts 1 to 4) and Proposition 4 of the note, for every m ≥ 1, over ZFC, as they stand after the repairs. Also the remark in section 10 on the recursions Rec_d, assuming Enayat's theorem.
verdict: holds as written

## Verdict per part

| part | verdict |
|---|---|
| §1, definitions and small cases; §2, class | holds as written |
| §4, Lemmas 1 to 5, coding and joining | holds as written |
| §5, the recursion with the repaired clause, Lemmas 6 to 8, (5.1) to (5.3) | holds as written |
| §6 and §7, Theorem 1 | holds as written |
| §8, Theorem 2, both directions | holds as written |
| §9, Corollary 3, with the new proof of part 2 | holds as written (finding 2 adds a reason) |
| §9, Proposition 4, both directions | holds as written (finding 1 adds a reason) |
| §10, remark on Rec_d | holds as written, assuming Enayat's theorem as printed |
| §10, advice and criteria; §11 | no false sentence found. These are not theorems |

## Checked

**Proposition 4, from P_m to RL_m.** Here the whole order L need not be a Ramsey length, so I looked for a hidden use of that. There is none. Steps (i) to (iii) need only greedy closure. Lemma 1 (b) is about the segment alone: its proof uses a least point and the map f on the segment. A test of the restricted family is a conjunction of restricted tests with parameters below h, so it is a restricted test. The added conditions "all coordinates are below h" make the graph on L^d a test. Its kernel lies in the old family, and its restriction satisfies the kernel rule on the segment, because a kept word outside the segment receives no arrow from inside. The map f that serves a length I below h has a graph that is a test on L, and its restriction is in the new family. The segments below the other m points are proper segments of the new order, and the longest one has become the whole order.

**Proposition 4, from RL_m to P_m.** The code x ↦ (0,x), ∞ ↦ (1,0) keeps the order. Written side by side, d codes keep the lexicographic order of words, because the first differing letter gives the first differing pair. A parameter ∞ in a test becomes the two parameters 1 and 0, which are points of L, so tests of the new family have coded form in 𝒯. The coded graph has arrows only between codes. So a code is kept exactly when no earlier kept code is its target, and the set of kept codes is the coded kernel. A relation on L is in the new family exactly when it is in 𝒯: one direction plugs in the parameter 0, the other adds it. So for a segment inside L, or L itself, the colorings and the maps f are the same before and after. The new order is countably infinite, and L is its proper segment below ∞.

**Corollary 3 (2), new proof.** A test on L = X ∩ κ_m is the trace of a relation in X, since its parameters are in X. The statement "K is the kernel of this graph on κ_m^d" has all quantifiers bounded by κ_m^d, so it passes to the trace: if some earlier kept target exists, one exists in X. For κ among ω, κ_1, …, κ_m the color restricted to κ has a homogeneous set of size κ in X. Its increasing list maps κ to κ, is in X as a relation on κ_m, and maps X ∩ κ into itself. The m proper segments are those below ω, κ_1, …, κ_{m−1}, and these points are in L. Inaccessibility is not used. Then T_m proves RL_m, so T_m proves Con(W_m). An inconsistency of W_m would be seen by T_m. This argument is finitary and uniform in m, which part 4 needs.

**Corollary 3, other parts.** M_m has a computable list of axioms and extends T_{m−1}. Both uses of Gödel's second theorem are right. Part 3 needs Con(M_m) from Con(T_m), which part 2 with part 1 gives.

**The repaired clause in section 5.** The quantifier in Sat asks A(z) only for z < γ. That is a smaller first index, so the recursion is guarded. Sat at γ needs A and E only below γ. In the clause for α = p(γ, …) with γ = α the phase goes down. With the repaired clause Sat is truth in 𝔐_γ for standard formulas with parameters in A below γ, and this is what (5.1) uses.

**Joining.** I carried it out from the longer text: truth depends only on entries below n; removal of the first k entries commutes with a change at a place v ≥ k; the joined sequence stays below a closed point; a code that is not below ω_L is replaced by a false formula. In G_i the new variables for y and for the values are put in by equalities. Equality is definable from <.

**Lemma 5.** (+) has one bound δ for all j(x), x < a, by Lemma 1 (c), and then one s(δ). Item 2 uses a = x, item 4 uses a = ω_L. The second needs ω_L in I, which is why segments with h > ω_L are asked for.

**Lemmas 6 and 7.** A bijection that carries the order of pairs to < takes at each pair the least point above its earlier values. In Lemma 7 the substructure X is closed under definitions because finitely many descriptions below δ′ join to one below δ′. Its order type is below h by regularity of the segment. I rechecked the equality of extensions in the repaired text.

**Lemma 8, (5.3).** I went through the axioms of GBC. In (5.3) the domain of o is an initial segment as the text now says, and the claim about Z covers the case that o stops.

**Section 6.** The added line on tuples is right: a tuple is a point above its components, and o(w) ≥ w. In the claim that b̂ is in 𝕃 the displayed sentence is true on I by Lemma 7, goes to the extension, and is used there at δ = h. The listing of the extension ends inside L because L is regular. There is no circle.

**Section 8.** From W_m: the induction is over standard n and about all closed unbounded classes. The least new ordinal k is in C*, regular and a strong limit, and a closed unbounded set of k in M* pulls back to a class that is closed because ordinals below e(α) are values of e. From M_m: duties are single sentences, so they pass to V_κ′. The set Z is a member of V_κ′. The point κ′ is the witness in V_κ, so V_κ′ has one. Each thinning costs one Mahlo degree.

**The remark on Rec_d.** Without recursion the proof of Lemma 2 for Ord still works, since it uses Replacement and class definitions only. The branch b meets every level because f(ξ) ≥ ξ and later codes have later levels. The transfer is right: if GBC with a weakly compact Ord does not refute "at least m−1 weakly compact cardinals", then neither does ZFC with the scheme. With k ≥ n large enough, V_κ has those cardinals, they are weakly compact in V, and κ is n-Mahlo.

**Computation.** The note has no script. I wrote a small one, which ran in under a second and is not in the repository. It tested both kernel transfers of Proposition 4 on random graphs on powers 1 and 2 of short finite chains: 5204 comparisons, no disagreement. It also confirmed that the code keeps the order of words. Finite chains test the transfer, not the Ramsey clauses.

**Source.** I looked up Definitions 2.4.3 and 2.4.10 and Theorem 2.4.12 in the HTML version of [arXiv 2008.07706](https://arxiv.org/abs/2008.07706), through an automated summary. They say what the remark needs.

## The gaps named in reports a and b

I read the reports after the above. Each finding against section 12 of the note:

| finding | closed? |
|---|---|
| a1, two proper lengths and the advice in section 10 | yes. Proposition 4 proves it, and the advice now names a further Ramsey length. Restricting all tests, and not only the relations of the family, is a sound choice |
| a2 and b3, inaccessibility | yes. The new proof does not use it |
| a3, codes of tuples | yes |
| a4 and b1, the quantifier in Sat | yes |
| b2, the recursions add no consistency strength | yes, as a remark that rests on Enayat's theorem |
| b4, strictness needs a hypothesis | yes |
| b5, where regularity of L is used | yes |

## Not checked

- The proof of Enayat's theorem, and his paper of 2004.
- Friedman's announcements. I compared the note only with the literature page here.
- The claim that no earlier statement is known for m ≥ 2.
- Whether less than ZFC is enough as base theory. The note does not claim it.

## Findings

Neither is an error. Both were written into the note after this reading.

1. Place: proof of Proposition 4, first direction, "By Lemma 1 (b)".
   Problem: section 4 later assumes that L is a Ramsey length, and P_m does not. A reader may wonder whether the lemma is available.
   Repair: say that Lemma 1 (b) asks nothing of L. Done.
2. Place: proof of Corollary 3 (2), "Its increasing list".
   Problem: that the list has length κ needs that κ is a cardinal, so that no smaller ordinal has κ members.
   Repair: say so. Done.

## What the result depends on

- Steps (i) to (iv) of section 4 of [greedy kernels on a countable order](../../results/vopenka/greedy-kernels/README.md): checked by a second reader, the same model. I went through these four steps again and found them right.
- The remark in section 10 alone depends on Enayat's theorem.
