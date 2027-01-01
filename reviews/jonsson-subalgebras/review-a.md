# Report: Jónsson cardinals and boards with a shifted copy inside

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from `results/measurable/jonsson-subalgebras/README.md`, which was not yet committed when it was read (repository at commit 5e7b98c9faaf; SHA-256 of the file read starts with e626578ca85a). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader a. A fresh run that took no part in the note and has not seen the report of reader b.
other vendor: no. No reader of the other vendor was available in this job.
claim: (1) ZFC proves that a Jónsson, a Rowbottom or an ω-Erdős cardinal implies Full Shift, and that one p-subtle cardinal implies Closed Shift with p steps; PA proves that Σ⁰₁ soundness of T implies Closed Shift. (2) PA proves that Marked Shift is equivalent to F₃, the statement of Lemma 5.3 in Friedman 1998, so Full Shift and Closed Shift imply it. (3) ZFC proves the version with omitted values and no agreement of scores (Theorem 4).
verdict: holds with repairs named

**How to read this verdict.** Lemma 1, Theorem 2, the transfer to Σ⁰₁ soundness, Theorem 3, Theorem 4 and the chain of closed sets in section 2 hold as written. I found no gap in them. The repairs are in side remarks: one sentence of section 6 is false as worded (finding 1), one remark of section 2 is false in its natural reading (finding 2), and findings 3 to 6 are small. Finding 7 is not an error. It is an argument that seems to answer the question which the note calls its first open step.

Read: the note in full; its script; `definitions/` on Jónsson and Rowbottom (in `README.md`), ω-Erdős, n-subtle, T and U; `principles/cs.md`; section 6 of `Strength.md`; the section "Reduction over PA" of `common-source.md`; the list of shifts in `literature/finitary-literature.md`. Web: Harvey M. Friedman, *Finite functions and the necessary use of large cardinals*, Annals of Mathematics 148 (1998), 803–893, [arXiv copy](https://arxiv.org/pdf/math/9811187), pages 817–818 and 835–843.

## Checked

**Definitions against the source.** The score is Friedman's Df(B;A) (p. 839). He takes the least j in the field with j = |x| or B(x, j). Values above |x| never matter, and for j < |x| the bound on the witnesses is |x|. So the two definitions agree. A quantifier-free order formula is the same as a set of order patterns. Regressive regularity and F₃ agree with pages 836 and 840. The definitions of Jónsson, Rowbottom, ω-Erdős and p-subtle are used in the sense of `definitions/`.

**Section 2.** Full Shift gives Closed Shift gives Marked Shift. The example is right (scores 0, 1, 0, 0, 0). In the chain of closed sets, all i backward uses of condition 2 and all i forward uses of the score equation stay in the domain of j, because that domain is closed under scores. The omission of e_{i−1} by D_i needs only that j is injective, fixes the points below e₀ and sends the others to e₁ or higher.

**Lemma 1.** Each paragraph was redone.

- Block i ≤ p−2 goes to block i+1, and block p−1 leaves the domain. So every orbit of tuples has at most p+1 members, and images under mixed iterates are images under powers.
- L(x) is definable without parameters. It is empty for x exactly when it is empty for Jx, by elementarity. It contains the constant tuple of s(x), which makes s(x) a point of the board.
- A₀ is finite: finite branching, and the largest coordinate drops at each use of L.
- A is closed under reselection of coordinates and under L, forward and backward.
- s_A = s on A, by induction on |x|. Both inequalities are right, also when s(x) = |x|.
- C is closed under scores, and "x ∈ A if and only if jx ∈ A" holds for tuples from C. In the second case A consists of tuples from H, so C has every point of A below e_p.

**Theorem 2(a).** The enumeration of B has length κ. The recursion for s is one first-order sentence of M, true in B, and it has one solution on κ. So J is elementary. The sequence Jⁱ(e₀) increases strictly. Rowbottom implies Jónsson as argued, and the restriction κ > ℵ₁ is used where it is needed (ω₁ colors).

**Theorem 2(b).** E is closed unbounded since κ is regular and uncountable. "1 plus the code" is still below a₁ because a₁ is an infinite limit. A nonzero constant color gives one formula and one parameter list for all sets of that size, and three blocks give the contradiction. The map on the hull is well defined, elementary, maps the hull into itself and fixes the ordinals below ι₀.

**Theorem 2(c).** The two p-tuples agree on all formulas with parameters below e₀. The case p = 1 is not special. Only p+1 homogeneous points in the club are used, which is what p-subtlety gives.

**Σ⁰₁ soundness.** The proof of (c) is one proof with p as a variable. T proves each numerical instance, primitive recursively in (k, t, p, D), and PA can verify this. Each instance is Σ⁰₁. So PA proves the implication.

**Theorem 3, F₃ to Marked Shift.** Correct. In the case s(x) < min(x) a tuple of the same type that contains e₀ exists in the cube.

**Theorem 3, Marked Shift to F₃.** This is the heart of the note, and I looked hardest here.

- The kinds of codes are told apart by the order pattern. A_k is closed and has the same points as A, and f is the score for D on A_k, because the f-codes read only f-codes.
- D′ is a rule. All tuples that it reads for a gᵢ-code have largest entry at most z_{k+i−1}. The equalities "this entry of a witness is that earlier score" are order patterns of the list. Membership of ⌜u_τ⌝ in the board is asked only positively.
- Arities: u has |I| + 1 + (q−|I|−1) = q entries. The largest mark used is e_{k+m} = e_p.
- At x⁺ the rule accepts e₀. The numbers b_l agree by (★), since b_l < e₀ is part of the claim for smaller l. The cases c_τ < z₁ are decided at x⁺ as at x. The tuple in (ii) is the tuple of (†ᵢ₋₁) for the same I.
- So s(x⁺) ≤ e₀ < e₁, and (★) leaves only s(x) = s(x⁺) < e₀. The conditions at x then give (†ᵢ) for the sets with i, and the order of the b's.
- At the end, |I| = q(τ) removes all marks e from the tuples, and b₁ is above every regressive value.
- The induction on i is an induction for a bounded formula with A, s and the marks as parameters. It works for nonstandard k and m. PA is more than enough.

**Consequences.** "T, if consistent, does not prove any of these statements" follows from the implication to Con(T) over ZFC, and the note makes it conditional on Friedman's argument. The "limit from above" by Gödel's second theorem is right for each of the three hypotheses.

**Theorem 4.** The choice of e_p, …, e₀ in this order works. Each hull has size at most ℵ_l, its part below ω_{l+1} is bounded, and ω closing-off steps give equality. The marks increase because e_l < ω_{l+1} ≤ e_{l+1}. X_l has the stated points, omits e_l and is closed under scores. The nested chain is right.

**Script.** Read and rerun on a copy, unchanged: 9 seconds, and the same output as printed in section 8. In part 1 the eight patterns, the forced map and the least number of points are right. Part 2 implements the rule D′ as stated.

**An independent search.** I wrote a separate brute-force program (not kept) for random rules with (k, t) = (1,1), (1,2), (2,1), two or three steps, and 6 to 8 points. In all 20413 cases where Closed Shift held, (★) held, and the sets D_i were nested, closed under scores and omitted e_{i−1}. In all 21305 cases where the marks were regressively regular, (★) held.

## Not checked

- Friedman's argument after Lemma 5.3. A text search of the arXiv copy shows no later use of Lemmas 5.1 or 5.2. Proposition A is named again only in the statements and proofs of the final results. This supports the entry at Lemma 5.3. It is not a check of the argument.
- That an ω-Erdős cardinal is regular and uncountable, and that a model-theoretic form of the Jónsson property is equivalent to the coloring form. Both are standard and were taken from `definitions/`.
- The later texts of Friedman on shifts, the paper of Kanamori and McAloon, and the three web searches named in section 7.

## Findings

1. Place: section 6, "Agreement without omission: trivial. If j need not send e₀ to e₁, the identity satisfies everything else."
   Problem: false as worded for p ≥ 2. If only that one clause is dropped, j(e₁) = e₂ remains, and the identity violates it. What is then left is not shown to be trivial. It resembles the variant that the note calls not settled, because e₀ no longer has to move.
   Repair: "If all the clauses j(eᵢ) = eᵢ₊₁ are dropped, the identity satisfies everything else." The conclusion in the next paragraph and the outcome 4 in section 1 then stand.

2. Place: section 2, "If one looks only at the values on tuples from a set of marks, one gets statements about regressive colorings of a fixed finite set … These are theorems of ZFC."
   Problem: read as "(★) for functions given in advance", this is false. The predecessor refutes it with one step and k = 1. For e₀ > 0 we have f(e₀) = e₀−1 < e₀ and f(e₁) ≠ f(e₀). For e₀ = 0 we have f(e₀) ≥ e₀ and f(e₁) = e₁−1 < e₁. So no two marks satisfy (★). What is a theorem of ZFC is the weaker statement that the values depend only on the least entry of the tuple.
   Repair: name that statement, and add that (★) itself fails for functions given in advance. This makes the point of the paragraph stronger.

3. Place: section 7, "CS implies Marked Shift over PA, because it implies F₃", and the line "Depends on".
   Problem: no source and no status. The step from CS to the original return-map principle is checked by a second reader. The step from there to F₃ is the paragraph "Lower bound with attribution" in `Strength.md`, section 6, which is a draft.
   Repair: link both, say that the second is a draft, and name them in "Depends on" for this remark.

4. Place: section 8, "Part 2 computes the rule D′ on random boards with random rules D."
   Problem: all rules D in part 2 have t = 1. For k = 2 the script lists only patterns with at most four different values among six entries, so patterns with five or six different values are never accepted.
   Repair: say so, or use `range(2*k+2)` in the list of patterns.

5. Place: section 9, second item, "a point of the board below e_{p−1} may come from an attaining list of a tuple that contains e_p."
   Problem: Full Shift needs j at every point below e_p. The points from e_{p−1} up to e_p cause the same trouble.
   Repair: write "below e_p".

6. Place: section 6, proof of Theorem 4, "Its scores are the true ones".
   Problem: Lemma 1 proves this for A, not for A₀.
   Repair: add that A₀ is closed under L, so the same induction applies.

7. Place: section 9, "Full Shift from finite subtlety is open", with sections 1 and 7, where Full Shift is called undecided.
   Problem: this is not an error of the note. But the question seems to have a positive answer, by the argument below. It is mine, it is a draft, and nobody has checked it. If it holds, U proves Full Shift, and PA proves that Σ⁰₁ soundness of T implies Full Shift. Row 16 of the table in section 7 would then read "fails" for Full Shift too.

   *Argument.* Fix p, put R = p and n = 3p+2, and let κ be n-ineffable. (An (n+1)-subtle cardinal has one below it, by Theorem 2.2 in Friedman 1998.) Take M and E as in the note. As in (c), but with n-tuples and a stationary homogeneous set, there is a stationary X ⊆ E such that any two increasing tuples of one length ≤ n from X satisfy the same formulas with parameters below both first points. Shorter tuples are extended by later points of X.

   (i) *Late indiscernibles can be exchanged.* Let ē be an increasing p-tuple from X, let w be below its first point, and let t be a definable term with R+1 further places. Suppose t(w, ē, ᾱ) < α₀ for one increasing ᾱ = (α₀,…,α_R) from X above ē. Then this holds for all such ᾱ. For each α₀ ∈ X above ē choose a tail. The value is a regressive function of α₀, so it is constant on a stationary set. So there are ᾱ and β̄, with β̄ entirely above ᾱ, that give equal values. By indiscernibility for p+2(R+1) = n points this holds for all such pairs, and so for all ᾱ and γ̄ above ē, by comparing both with a β̄ above them.

   (ii) *The map.* Let e₀ < … < e_p < β₁ < … < β_R be in X. Let H be the hull of the ordinals below e₀ and these points. An element z < e_p of H has the form t(w, e₀,…,e_{p−1}, ᾱ) with ᾱ = (e_p, β₁,…,β_R), so by (i) every ᾱ above e_{p−1} gives the same z. Put J(z) = t(w, e₁,…,e_p, γ̄) for any γ̄ from X above e_p. By (i) and indiscernibility J is well defined and elementary on H ∩ e_p. It fixes the ordinals below e₀ and sends eᵢ to eᵢ₊₁ for i < p.

   (iii) *The board.* Form A₀ and A from j₀ = J as in Lemma 1. That proof uses elementarity only for tuples below e_p, together with their scores and attaining lists, which are also below e_p and in H. A₀ lies in the hull H₀ of the ordinals below e₀ and e₀,…,e_p. If z is defined with r of the points β, then J(z) is defined with r+1 of them. An orbit takes at most p = R forward steps, so all forward images of members of A₀ stay in H. Inverse images lie in the domain H ∩ e_p. So every point of A below e_p is in the domain of j₀, and this is Full Shift.

   Repair: none needed in the note as it stands. If the writer agrees with the argument, it belongs in section 4 as a new draft item, and it needs its own reading.

## What the result depends on

- Lemma 1 and Theorems 2, 3 and 4 depend on no other result of this repository.
- The step from F₃ to Con(T) is Friedman's published argument, entered at Lemma 5.3 as in `results/supercompact/exact-and-cover/Strength.md`, section 6. Status there: draft.
- The remark that CS implies Marked Shift depends on the section "Reduction over PA" of `results/supercompact/exact-and-cover/common-source.md` (checked by a second reader) and on the same section 6 (draft).
