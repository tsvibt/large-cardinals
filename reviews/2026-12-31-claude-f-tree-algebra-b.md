# Report: the tree algebra behind the upper bounds of F, and Q and F from one 2-huge cardinal

Written by Claude (claude-opus-5-6) on 2026-12-31 from [F-upper-bound-audit.md](../results/f/full-domain-triples/reports/F-upper-bound-audit.md), [DD-generated-filters.md](../results/delayed-deletion/upper-bound-attempts/DD-generated-filters.md) and [huge-P-variants.md](../results/f/full-domain-triples/drafts/huge-P-variants.md), in the working copy at commit d6163e714dbb. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes
claim: (1) The recursive construction of labelled trees gives at every width a left-distributive algebra with restriction, padding and cuts. Its finitely generated subalgebras are finite, and it stays small below an inaccessible cardinal. (2) With it, ZFC with one 2-huge cardinal proves Q, and hence F.
verdict: holds as written

| part | verdict |
|---|---|
| 1. the tree algebra (audit U1, and the size lemmas in U2) | holds as written |
| 2. one 2-huge cardinal proves Q, hence F (audit U2, U3, U4) | holds as written |

Count: 0 errors, 0 gaps, 4 minors.

## The claim as I understood it

**Part 1.** Fix an ordinal width s. A label is either the identity e, or a well-founded tree. The root of the tree carries a set A of ordinals below s, of order type r < s. It has one child C(b) for every label b of width r. The label acts on ordinals by the increasing enumeration of A, with value s where the list has ended. Legal labels must meet transport equations, must reach s from their first moved point in finitely many steps, must restrict to legal labels at every smaller width, and must have a child rule that preserves products. The product is x∗y = C_x(y restricted to r). The claim is that this recursion is well defined. It also says that restriction is a product-preserving map onto each smaller width, that labels are unchanged when read at a larger width, and that every initial segment [0,r) carries exactly one label. Left distributivity, the two identity laws and finiteness of finitely generated subalgebras follow. At an inaccessible μ every label of width μ already occurs at a smaller width.

**Part 2.** Let j: V → M have critical point κ, with λ = j(κ), ν = j(λ), and M closed under ν-sequences. Then for every k there is a finite table of order 4 with k marked levels in which every increasing quadruple of marks is the trajectory of some row. That is Q. From such a table one cuts out a table of order 3 that satisfies both rules of F. The number of marks varies, while the embedding stays the same.

## What I read

- The audit, all of it. Sections U1 to U4 line by line, including the optional check of Q ⇒ C ⇒ F.
- The generated filters note, §§1 to 3 line by line. I read §§4 to 7 once, without checking them. The claim does not use them.
- The variants draft, §§1, 3, 4 (Q ⇒ C and C ⇒ F) and 6 (up to "What this would calibrate") line by line.
- For context: the proof audit's entries U1 to U4, §2 of [the one-huge prototype](../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md), and the pages on [F](../principles/f.md), [Q](../principles/q.md) and [n-huge cardinals](../definitions/n-huge.md).

I read no earlier report on this argument and did not read the Lean files.

## Checked

**Tree algebra.**

1. *The recursion is not circular.* The domain F_r of a child rule has r < s. The product test for a child rule uses only children, which have smaller tree rank, and their restrictions. The rule of a shorter prefix is defined on its whole domain, because restriction at smaller widths is onto.
2. *Prefixes cross.* If A ∩ t is not all of t, the first moved point of A is below t. So the clipped orbit reaches t, and the order type of A ∩ t is below t.
3. *Restriction twice equals restriction once.* I checked the three cases: full at t, full only at u, proper at both. The comparison is between whole child rules, not between lists.
4. *Padding.* I checked each condition at the new width, including inputs between the old and the new marker, outputs equal to e, prefixes at and above the old width, and the product test. Padding is not assumed to preserve products before that is proved.
5. *Cuts.* The label with set [0,r) exists at every s > r and is unique.
6. *Homomorphism, distributivity, equation (1), exact intersection.* They follow as written. The full-prefix case needs t ≤ r, which holds there. Only e has first moved point s.
7. *Finite generation.* The induction uses finiteness of the projected closure at the shorter length r < s. It never uses finiteness of the closure being bounded. Every term value is reached along left factors, with left factors equal to e skipped.
8. *Sizes.* At an inaccessible μ the bound on the widths of all descendants comes from tree induction, regularity and |F_r| < μ. At ν+1 a proper set of order type ν must be [0,ν), and then the cut rule fixes the whole tree. Counting the other trees with that cut as one symbol gives at most ν^{<ν} = ν.

**From the measure to Q.**

9. *The ultrapower.* j fixes ordinals below κ. The identity function represents j″ν. Hence j(κ) = λ and j(λ) = ν, and M is closed under ν-sequences. κ, λ and ν are inaccessible in V.
10. *Agreement.* F_t is the same in V and M for t ≤ ν+1. All candidate trees through that width have hereditary size at most ν, and well-foundedness is absolute between V and M.
11. *The new row is inside M.* The graph of j on F_{ν+1} has ν pairs, each in M, so closure puts the graph in M. This is where closure under ν-sequences is used for the row.
12. *Every prefix of the new row is legal.* I checked t ≤ j(q) for strict prefixes, gaps and the full width. I also checked equation (3) as an equation between labels. For v ≤ κ, every label of width v is fixed by j, v = κ included. For κ < t ≤ λ the prefix is the cut at κ, and its rule is the required one. Crossing holds also when t is itself an image point.
13. *Reflection.* The formula W has only ordinal parameters and a natural number. In M the old sequence and the old witnesses are kept, and the new row serves the only new window. The statement obtained in M is exactly the j-image of the statement wanted in V. The quantifier order is right: one embedding, then induction on the number of marks.
14. *Extraction.* Restricting to one more than the fourth point keeps the four points and ends the orbit there. The bound "four steps end" passes to products. The comparison in the finite table is then exactly the order of first moved points, and every mark occurs when there are at least four marks.
15. *All quadruples from consecutive ones.* I rederived the facts about L_x^r from distributivity and comparability alone. The three translations give the three missing quadruples. The induction on span always has a spare interior mark.

**From Q to F.**

16. B is closed, and the third and fourth powers of its rows agree. Cutting at the fourth mark d keeps the first three levels and lands in B. For y in B below c, x∗y has the level of z∗y, which is below z(c) = d. The proof uses that tied inputs have tied outputs. It does not assume that the inputs are equal. One extra mark suffices, and k < 3 is covered by thinning.
17. The optional route Q ⇒ C ⇒ F also holds as written in both texts.

**My own computation.** I wrote a small program from the definition in U1, without using the audit's table.

- It searched for all legal trees at widths 0 to 6. It found 1, 2, 4, 8, 16, 32 and 64 labels, on 1, 2, 4, 8, 14, 26 and 42 different sets. So labels with equal sets and different child rules first occur at width 4, as the audit says.
- At each of these widths these facts passed: padding, restriction onto, double restriction, one label per cut, equation (1), and restriction as a homomorphism. Distributivity passed on all triples through width 5 and on a random sample at width 6.
- At width 5 the label with set {1,2,4} has the orbit 0, 1, 2, 4. It generates 32 labels. Its comparison by fourth powers is the order of first moves. The cut to B leaves 31 labels and passes the interval test for every label at the fourth level.
- In a separately computed classical table of size 32, deleting 1 leaves the closed set B. Rows 17, 13, 3, 2 have the stated trajectories, and the fourth power of row 16 sends 3 to 19.

These are finite checks. They say nothing about infinite widths.

## Not checked

- The Lean proofs and builds. That Q and F from the measure form H(2) are Lean-checked is repeated here as reported by the source.
- Hu's preprint. I did not look up Definition 14.1 or Theorem A. Part 2 does not need them, because the audit states the measure and proves what it uses.
- The comparison with the Laver period principle, the growth bound in §5 of the variants draft, F ⇒ G, the larger examples in its §2, and §§4 to 7 of the generated filters note. None belongs to the claim.
- The audit's own scripts. I did not run them.

No web search was made.

## Findings

1. Place: audit, U2, "Exact first-order assumption"; variants draft, §6, "Adding the new window".
   Problem (minor): the claim speaks of a 2-huge cardinal, defined on the definitions page by an embedding. The audit starts from a normal measure. Neither text says how to get the measure from the embedding. The fact is standard.
   Repair: add one sentence. From j take U = { X ⊆ 𝒫(ν) : j″ν ∈ j(X) }. Since j″ν ∈ M, this is a fine normal κ-complete ultrafilter, and it concentrates on the required sets because j″ν has order type ν = j(λ) and j″ν ∩ j(λ) = j″λ has order type λ = j(κ).
2. Place: generated filters note, §2, proof of Lemma 2, paragraph on padding.
   Problem (minor): "the additional distributive test" for a padded tree is justified by the general statement about padding products in the same breath. Read alone, it is not clear that only the children are needed at that moment.
   Repair: the audit's order is the right one: first the product of two padded children, then legality of the root, then the general statement. Point to it.
3. Place: variants draft, §6, the prefix check for the new row.
   Problem (minor): "Identity prefixes are fixed" does not mention the prefix at exactly κ. There one needs that every label of width κ already occurs at a smaller width.
   Repair: cite the union lemma, as the audit does after equation (3).
4. Place: audit, U3, sentence "Every displayed point occurs as the first move of a generated label".
   Problem (minor): for three marks there are no rows, so the generated algebra is only {e} and no mark occurs. The next lines treat only lists of at least four marks, but the final "S ⊢ Q" does not say so.
   Repair: say that requests below four marks are met by thinning a table with four marks. The text already allows this ("smaller requests obtained by thinning").

## What the result depends on

Only ZFC, standard facts on ultrapowers, and the files named above, all with the status draft in this repository or reported by the source. The argument uses no other result of the project.

Other bounds on the page of F cite this tree construction. Part 1 of this verdict is what they need from it. This report does not read those arguments.

## Confidence

About 97 percent for the tree algebra, and about 95 percent for the bound from one 2-huge cardinal. The Lean proof from the measure form, if it is as reported, supports the second conclusion by its own route. I did not use it as evidence for the steps above.

What would change the verdict: a legal tree at some limit width whose prefix rule is not single-valued after padding, a prefix of the new row where equation (3) fails as an equation of labels, or an object in the table of U2 that lies outside M. I looked for each of these and found none.
