# Report b: Jónsson cardinals and boards with a shifted copy inside

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from `results/measurable/jonsson-subalgebras/README.md` and `check-one-shift.py` in the same folder. Both files were not yet committed; the branch was at commit 5e7b98c9faaf. The text read has SHA-256 beginning `e626578ca85a`, the script `959c2470b326`. Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), reader b, a separate job that took no part in the note and has not read report a
other vendor: no. The reading was assigned to the same side
claim: Theorem 2 (Jónsson, Rowbottom and ω-Erdős cardinals give Full Shift; one p-subtle cardinal gives Closed Shift with p steps; Σ⁰₁ soundness of T gives Closed Shift over PA). Theorem 3 (Marked Shift and the statement of Friedman's Lemma 5.3 are equivalent over PA). Theorem 4 (omission without agreement is a theorem of ZFC). The surrounding remarks.
verdict: holds with repairs named

Theorems 2, 3 and 4, Lemma 1 and their proofs hold as written. The repairs concern three side remarks and one missing dependency (findings 2 to 5). Finding 1 is not an error. It answers the note's "first open step": finite subtlety does prove Full Shift, by a small change to the note's own proof.

## Checked

**Definitions.**

- The score of section 2 agrees with Friedman's Df(B;A) (1998, p. 839). His quantifier-free formulas in x < y are exactly sets of order patterns. His minimum over all points with "j = |x| or B(x, j)" is the note's least z < |x| with default |x|. His condition |y| < |(x, j)| is |y| < |x|, since j < |x| is the only case that matters. An empty list of lower tuples never matters: if z < |x| is a point, then (z,…,z) is in the closed board.
- "Regressively regular" agrees with p. 836 for one-dimensional values, and F₃ with Lemma 5.3 (p. 840).
- The definitions of p-subtle, ω-Erdős, Jónsson, Rowbottom, T and U are used in the sense of `definitions/`. In (b) the note needs that an ω-Erdős cardinal is regular and uncountable. Wilson, page 2, states that every ω-Erdős cardinal is inaccessible, for the same definition.

**Section 2.** I recomputed the predecessor example and the example with scores 0, 1, 0, 0, 0. The marks 0, 1, 2 fail and 2, 3, 4 work. Full Shift ⟹ Closed Shift ⟹ Marked Shift holds. In the chain of closed sets, the backward use of condition 2 is legitimate: the i-th iterate is defined at each coordinate separately, and the domain is closed under scores.

**Lemma 1.** I checked these points one by one.

- Blocks rise by exactly one, also for p = 1.
- The closure A₀ is finite, by induction on |x|.
- A is closed under L in both directions. The constant tuple in L(x) makes this work for the score itself.
- The true scores and the scores in A agree.
- j maps C into P(A), since (z,…,z) is in A for each point z of A.

**Theorem 2.** (a) Uniqueness of the recursion makes the enumeration of B elementary. The reduction from Rowbottom to Jónsson is right. (b) The color "1 plus code" is never 0 and stays below a₁, because a₁ is an infinite limit. The argument with three blocks is right. So is the comparison with a later block when u and v interleave. (c) The sets S(a) have codes below e₀ for parameters below e₀, by the choice of E. The passage to T and to PA is the usual one.

**Theorem 3, F₃ ⟹ Marked Shift.** Right. It needs a tuple of the same type that contains e₀. There is one because q ≤ p.

**Theorem 3, Marked Shift ⟹ F₃.** I rebuilt the whole induction.

- The two kinds of codes cannot be confused: compare entries k and k+1.
- Each lower tuple that the rule reads is determined by the equality pattern, so an existential rule can express (i) and (ii).
- Every g_l-code that is read has its largest entry below z_{k+i}, and so has every ⌜u_τ⌝.
- The tuple tested at x⁺ with w = e₀ is the tuple of (†ᵢ₋₁) with the same I, including the case c_τ ≥ z₁.
- Acceptance at x⁺ gives s(x⁺) ≤ e₀ < e₁. Then (★) leaves only s(x) = s(x⁺) < e₀.
- The step i uses marks up to e_{k+i} ≤ e_{k+m} = e_p. So p = k + m is enough.
- The last step covers every type with at most m values, and E′ᵏ lies in the board A_k.

All objects are finite and the induction has length m, so PA suffices. I found no circular step.

**Theorem 4.** The cardinalities and the order of choice are right, also for l = 0. The nested chain after the proof is right too.

**Script.** I read it and reran it. It took 9 seconds and printed the eight lines of section 8 exactly.

**A second program.** I wrote my own version from the text, without the note's code. It is not part of the repository.

1. For k = t = 1 it decided *Full* Shift by search, for all 256 rules and p = 1, 2, 3. The least numbers of points have the same distribution as the note gives for Closed Shift: for p = 2, 32 rules need 3 points, 128 need 4, 80 need 5 and 16 need 6.
2. For Theorem 3 it tried every set of marks on each random board, and not one set per board. The end of the proof held each time:

| k | m | points | boards | boards with marks where (★) held | regressive types met |
|---|---|---|---|---|---|
| 1 | 1 | 8 | 3000 | 62141 | 22325 |
| 1 | 2 | 9 | 1500 | 26080 | 7132 |
| 1 | 3 | 9 | 60 | 155 | 17 |
| 2 | 1 | 8 | 1000 | 7898 | 4545 |
| 2 | 2 | 9 | 60 | 135 | 217 |

This covers the two cases that the note's own run tested least, (k, m) = (1, 3) and (2, 2). It tests bookkeeping only. It is no evidence about strength.

## Not checked

- Friedman's argument after Lemma 5.3, hence Con(T). I searched the text of pages 841 to 892 for later uses of Proposition A and of Lemmas 5.1 to 5.3. Lemma 5.3 is used in the proof of Lemma 5.5. I saw no later use of Proposition A or of Lemmas 5.1 and 5.2 inside a proof, apart from the statements about Proposition A itself (5.85 and 5.91). A text search cannot exclude an implicit use.
- The equivalence of the coloring form of Jónsson with proper elementary substructures. It is standard and I took it on trust.
- The reports of Friedman's later shift statements, the note's three web searches, and priority.

## Findings

1. Place: section 1 (Judgement), section 5 (the chain of implications), section 7 (row "different from Friedman"), section 9 (second item).
   Problem: the note says that Full Shift from finite subtlety is open, and that the known upper bound of Full Shift is higher. In fact **one 2p-subtle cardinal proves Full Shift with p steps**, for all k, t and D. The obstacle named in section 9 disappears if the homogeneous sequence is longer than the sequence of marks.
   Argument (draft, by this reader, not read by anyone else): put q = 2p. As in (c), take e₀ < … < e_q such that (e₀,…,e_{q−1}) and (e₁,…,e_q) satisfy the same formulas with parameters below e₀. Let H be the set of elements definable from ordinals below e₀ and e₀,…,e_{q−1}, and J: H → M the shift. Use only e₀,…,e_p as marks, and build j₀, A₀ and A as in Lemma 1. Lemma 1 gives everything except that C contains *every* point of A below e_p. So let w be such a point. It is a coordinate of some j₀ⁿ(x) with x ∈ A₀.
   - If n < 0, then w is in the domain of j₀, so w ∈ H.
   - If n = 0, then w is definable from ordinals below e₀ and e₀,…,e_p. Since p ≤ q − 1, w ∈ H.
   - If n > 0, then w = Jⁿ(v) for a coordinate v of x. If v < e₀, then w = v. Otherwise v lies in some block i ≥ 0 and w in block i + n ≤ p − 1, so n ≤ p − 1. As v is definable from ordinals below e₀ and e₀,…,e_p, the point w is definable from the same ordinals and eₙ,…,e_{p+n}. Since p + n ≤ 2p − 1 = q − 1, w ∈ H.

   So C is the set of all points of A below e_p, and this is Full Shift.
   Consequences: U proves Full Shift, and Σ⁰₁ soundness of T gives Full Shift over PA, as in section 4. Full Shift then lies in the same interval as Closed Shift. The smallest sub-question of section 9 has the answer yes, with a 4-subtle cardinal.
   Repair: add this as a part (d) of Theorem 2. Correct the Judgement, the chain in section 5, the table and section 9. The verdict "undecided for Full Shift" against the criterion of being different from Friedman becomes the same as for Closed Shift. The new part needs its own second reader.

2. Place: section 6, "Agreement without omission: trivial. If j need not send e₀ to e₁, the identity satisfies everything else."
   Problem: false for p ≥ 2. Dropping only j(e₀) = e₁ leaves j(eᵢ) = eᵢ₊₁ for 1 ≤ i < p, and the identity violates this.
   Repair: "If j need not move any of the marks, the identity satisfies everything else."

3. Place: section 1, first paragraph: "Number that part in increasing order. The structure then has a copy of itself inside itself".
   Problem: this is said of every structure on κ, and it is false in general. The enumeration of the closed part B is an isomorphism onto B from a structure *carried back* to κ, which need not be the original one. Example: let κ be measurable, hence Jónsson, and let the structure code (V_κ, ∈) with Skolem functions. A proper copy of it inside itself would give a nontrivial elementary map from V_κ to V_κ. As κ is regular and uncountable, the limit λ of the critical sequence is below κ. The restriction to V_{λ+2} then contradicts Kunen's theorem. The proof of Theorem 2(a) is not affected: there the operation s is determined by the order through its recursion, and this is exactly what is used.
   Repair: restrict the sentence to structures whose operations are determined by the order, such as the score. This also explains better why the operations must be computed on the board.

4. Place: section 2, first paragraph: "If one looks only at the values on tuples from a set of marks, one gets statements about regressive colorings of a fixed finite set … These are theorems of ZFC."
   Problem: it is not said which statements. The natural reading is (★) for an arbitrary regressive f on {0,…,N−1}. That is not a theorem. It is refuted by the same predecessor function with p = 1. If e₀ > 0, then f(e₀) = e₀ − 1 < e₀, but f(e₁) = e₁ − 1 ≥ e₀. If e₀ = 0, then f(e₀) ≥ e₀, but f(e₁) < e₁. What ZFC proves are weaker statements, such as the Kanamori–McAloon one, where the value depends only on the least entry.
   Repair: name the weaker statement, and add that (★) itself already fails for operations given in advance.

5. Place: header line "Depends on", and section 7, "CS implies Marked Shift over PA, because it implies F₃."
   Problem: this rests on the paragraph "Lower bound with attribution" of `results/supercompact/exact-and-cover/Strength.md`, section 6. That paragraph is a draft, and the header does not list it. The step from CS to the original return-map principle is checked by a second reader. The step from there to F₃ is not.
   Repair: add the dependency, with its status, to the header and to the sentence.

6. Place: section 4, proof of (b), "κ is regular and uncountable".
   Problem: stated without a source. It is not immediate from the definition.
   Repair: cite Trevor Wilson, *Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle*, [page 2](https://arxiv.org/pdf/1807.02207#page=2), or the page `definitions/omega-erdos.md`, which cites it.

7. Place: section 6, "The variant not settled". A remark, not an error.
   For the form in which j is defined on all points below e_p, the missing condition is nearly automatic. A strictly increasing map from an initial segment of a finite order into that order satisfies j(z) ≥ z. Let m₀ be the least point that j moves. Then m₀ ≤ e₀, all points below m₀ are fixed, and mᵢ = jⁱ(m₀) ≤ eᵢ is defined for i ≤ p. So m₀ < … < m_p have every property in Full Shift except possibly that {m₀,…,m_p}ᵏ ⊆ A. If boards are required to be full cubes P(A)ᵏ, this variant is equivalent to Full Shift for such boards. The variant is thus a question about which tuples the board contains.

## What the result depends on

- Theorems 2, 3 and 4: definitions and standard facts only. For Theorem 2(b) also the regularity of ω-Erdős cardinals (published, see finding 6).
- Con(T) from F₃: Friedman's published argument after Lemma 5.3, through `results/supercompact/exact-and-cover/Strength.md`, section 6. Status there: draft.
- "CS implies Marked Shift": the same section 6, draft.

## Sources opened for this report

- Harvey M. Friedman, *Finite functions and the necessary use of large cardinals*, Annals of Mathematics 148 (1998), 803–893, [arXiv copy](https://arxiv.org/pdf/math/9811187). Read: pages 805–807, 817–818, 834–843, 892. Pages 841–892 were only searched.
- Trevor Wilson, *Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle*, 2018, [arXiv copy](https://arxiv.org/pdf/1807.02207). Read: parts of pages 1–3.
