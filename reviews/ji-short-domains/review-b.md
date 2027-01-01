# Report: Short domains in the infinite jump system JI, a proof of the second closure fact (reader b)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [Jumps-short-domains.md](../../results/program/quantifier-tradeoffs/Jumps-short-domains.md). The note was not yet committed when I read it. The branch stood at commit d08aa46d5654, and the SHA-256 of the note began with 962d4035af1560c5. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that took no part in the note
other vendor: no. The reader is the same model as the writer, so this is a fresh reading and not an independent one
claim: Theorem 1. Take an old system closed under products and evaluation, with all points at or below M. Adjoin labels with old critical points and old domain ends whose every moved value is above M, and close. Then no new point at or below M appears, every label ending at or below M is old, and all label data are selected points. Theorem 2. ZFC with one Vopěnka cardinal proves JI, assuming Theorem 8 of Hamkins and standard facts.
verdict: holds as written

The verdict covers sections 1 to 7. For Theorem 2 it assumes Hamkins's Theorem 8 and the standard facts that the note names.

**What was read.** The whole note and its script. Also Jumps.md, the [page for JI](../../principles/ji.md), the [definition of a Vopěnka cardinal](../../definitions/vopenka.md), [upper.md](../../results/unf/increasing-lists/upper.md), the [summary of the two earlier reviews](../2026-12-31-claude-deletion-ji-upper-vopenka-summary.md), and pages 3 to 9 of Hamkins's paper. I did not open the report of reader a. One line of it, on the rerun of the script and its counts, appeared in the output of a text search. I had already rerun the script by then.

## Checked

**Definitions (section 1).**

- The laws are those of the JI page, without the two demands on pairs and components. Products exist exactly when B_g < A_f, as there.
- The three consequences of the first law hold. All products in the distributive law exist.
- "High" is the same as p(c_p) > M, because p is strictly increasing. The hypothesis is the one in Jumps.md: every moved value is above M, and the domain may be short.

**Counterexamples (section 1).** I computed (i) and both versions of (ii) by hand from the square law.

- In (ii), f₀*g has critical point 6, domain end 7 and end 9.
- In the first version p fixes 9, so f*g = f₀*g. In the second version p sends 9 to 15, and f*g is new.

So the sentence in Jumps.md is false, also for a new f.

**Theorem 1 (section 2).**

- *Lemma 1.* By downward induction all the inner labels have the same domain end A_{f₀}. Each p_j is the identity up to that point, so the square law gives the value of f at every point of its domain. The evaluation is legal because f_{j+1}(x) ≤ B_{f_{j+1}} < A_{p_j}.
- *Lemmas 2 and 3.* The intermediate values increase weakly. A high map that moved one of them would push the final value above M. In Lemma 3 each p_j therefore fixes B_{f₀}. Low fixation then removes the multipliers from the inside outwards, as an equality of labels.
- *Lemma 4, cases 1 and 2.* In case 2 the set of inputs of h is exactly the set of inputs of g, and f is the identity there.
- *Lemma 4, step 3.3.* The hypotheses of distributivity are B_g < A_{f_{j+1}} and B_{f_{j+1}} < A_{p_j}. Both hold, and both are proved. The law itself supplies the product p_j*(f_{j+1}*g). There is no circle: the induction is on the construction of f and g, and step 3.1 uses Lemma 3 for g only.
- *Lemma 4, step 3.4.* The point A_e = f₀(A_g) is old. The product law gives A_h = p₁(…p_k(A_e)…). Since A_h ≤ M, each p_j fixes A_e. The condition on A_h is needed here, and the note uses it.
- *Parts (a), (b), (c).* In (a) an output at or below M has an input at or below M, which is old by induction.
- Injectivity and finiteness are not used. The case c_f = A_f does no harm.

**Lemma 5 (section 3).** The left parent of a new label has a larger end, so the forest is well founded. In the claim I checked the sliding step: p(A_{y_m}) = A_{x_m} < t ≤ A_p, so p fixes A_{y_m}. Then p fixes the next right factor, and that factor is allowed for y_m. The term for y_s has fewer leaves, since x₀ is gone. Each right factor allowed for f ends below A_f = t, so it lies in K.

**Section 5.**

- *Hamkins's Theorem 8.* I read the page itself (J. D. Hamkins, *The Vopěnka principle is inequivalent to but conservative over the Vopěnka scheme*, [arXiv:1606.03778](https://arxiv.org/abs/1606.03778), 2016, page 7). It has four equivalent clauses for an inaccessible δ. Clause (4) gives a stationary set of (<δ, A)-extendible cardinals for every A ⊆ V_δ. Clause (3) defines them with j(κ) > λ. It does not write θ < δ. So the note's account is right, and its argument for the bound is needed.
- *The bound θ < δ.* The argument is correct. All pairs (1, α) with α < λ + ω lie in the source. In the target every ordinal below j(λ + ω) is then below δ. The cofinality excludes equality.
- *Lemma 6.* All parts hold. In (2) the member μ of D lies below j(κ) < θ, so the target sees it. The argument also shows that κ is a limit point of D. Clause (3 → 4) of Hamkins's Theorem 6 uses the same idea.
- *Lemma 7.* Sets that are not positive form a δ-complete ideal. This gives both the splitting and the ultrafilter. That δ is a Vopěnka cardinal depends only on V_{δ+1}, which the normal ultrapower contains.
- *Lemma 8.* A positive set meets a member of F in a positive set. Correct.

**Section 6.** All four points hold. The height M + ω·2 is a limit above b + ω and above M, so j(a) > M. In the example about T|B, the pair (b + n, Y + n) is in g for every n, so the rank of g is at least Y + ω.

**Section 7.**

- *The maps upstairs.* If B_g < A_f then g is a subset of V_{B_g+ω} and an element of V_{A_f}. The statement that g is in the family is absolute for V_{A_f}, since A_f is inaccessible. All laws follow by applying f.
- *Respect.* The equation for C up to and including A_g is transported by f to the equation for f*g. So a product respects C on its whole domain, not only on the range of f.
- *Extension.* Each E_ξ with ξ ≤ β, up to b, is defined in the source structure from b and a fixed tag. Theorem 1 applies with S₀ = S and L₀ = L: the old system is closed by the definition of a realization, and the new maps have old data and send a above M. All new points are above M = max S. So old points keep their numbers, and old labels keep their tables.
- *Components.* Every edge joins points of one color, since labels respect C through the last input. The new point e has a new color.
- *Rank.* The induction uses only depths β < α < ω₁. The tree is fixed before the depths are chosen. A branch gives JI exactly as its page states it.

**The script.** I read it and ran it. It took 9 seconds, and no assertion failed. All counts agree with section 4: 33,194 tables; 1,856 and 132 random systems; 27,208 systems built for the lemma; 177,028 tests; 706 and 413 failures of the false sentence.

**A test of my own, on other systems.** The note's script does not test part (c), labels with c_f = A_f, or Lemma 5. I took the Laver table on 2ⁿ elements. Let an element x act on the exponents 0, …, n − 1 by sending i to the 2-adic valuation of x·2^i. Restrict x to [0, A], and keep only its residue modulo 2^{B+1}, where B is the image of A. With product and residue from the table, these labels obey all the laws of JI on n points. The program confirmed this for n = 5, 7, 9, 11 and 12.

- For n = 12 there are 212 labels, of which 66 have c = A, with 1,587 products and 2,409 distributive triples.
- In 19,838 random tests at n = 12 and 39,566 at n = 9, parts (a), (b), (c) and Lemma 4 held. These tests contained 1,069 new labels that were tame and not high. The false sentence failed for a new f in 4 cases.
- The claim inside Lemma 5 held in all 653,554 cases tried in these two runs (a random finite set of generators and every t).

These are samples and not a proof.

## Not checked

- Hamkins's Theorem 8 as a proof. I read its statement and the proof of his Theorem 6, to which he refers for it. I did not verify them.
- The standard facts that the note assumes: normal ultrapowers, elementary maps between ranks, ranks of countable well-founded trees.
- The step from JI to UNF in Jumps.md, except the choice of a new mark. The note does not claim it.
- The rest of upper.md. I checked only the two repairs in section 6 that concern it.

## Findings

No error and no gap. Nothing below needs a repair. Two optional remarks:

1. Place: section 5, "The published input".
   Remark: the note says that it knows the statement only through an automated reading. The statement is now confirmed from the page. Clause (3) has no bound on θ, as the note suspected.
2. Place: section 2, before Lemma 1.
   Remark: f₀ is the old label, while f₁, …, f_{k+1} are the partial products and f_{k+1} = f₀. A reader may take f₀ for the next term of the sequence. Another letter for the old label would avoid this.

## What the result depends on

- Theorem 1 and Lemma 5: only the laws of JI. Lemma 5 also needs well-ordered points.
- Theorem 2: Theorem 1, Lemma 5, and the published Theorem 8 of Hamkins. It uses no other result of this repository.
- [Jumps.md](../../results/program/quantifier-tradeoffs/Jumps.md) (draft) is the text that the note repairs. Its false sentence still stands there, with no pointer to the note.
