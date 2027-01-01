# Report: F, Expression Colors and Partial Functions are equivalent over PA

Written by Claude (claude-opus-5-6) on 2026-12-31 from [F.md](../results/program/quantifier-tradeoffs/F.md) and [the partial functions note](../results/f/partial-functions/README.md) at commit d6163e714dbb. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work. A second Claude job reads the same claim separately. I have not seen its report.
other vendor: yes
claim: PA proves that F is equivalent to FC. PA also proves, for all k at once, that F(k) implies PF(k) and that PF(k+1) implies F(k).
verdict: holds with repairs named

By part: the PF half has no gap that I could find. The FC half has one gap, about the base theory. I give a repair below and believe it works. The theorem stands in both halves.

Confidence: about 97 percent for the PF half, and about 95 percent for the FC half with the repair. What would change it: a step of the finiteness lemma that cannot be stated for the family of subalgebras named in finding 1, or a failing case of the context argument. I looked for both and found neither.

## The claim in my own words

**F(k).** There is a finite set with an operation and an element e. It satisfies ex = x, xe = e and x(yz) = (xy)(xz). Write U_x for three applications of left multiplication by x. The relation "U_x(y) = e" is a total preorder. Its classes are the levels, and e is alone on top. There are k marked levels below the top. Each marked triple A < B < C is the list of levels of x, xx, x(xx) for some x. For each marked quadruple A < B < C < D, some such x also sends every label of level below C to a level below D.

**FC(k).** Take all terms in e and finitely many letters, one letter per marked quadruple, modulo the same three laws. There is a coloring of these terms by a finite ordered palette with k marked colors below the last. The last color is kept under left multiplication. The term U_x(y) has the last color exactly when the color of x is at most that of y. The letter of a quadruple does what the witness does in F, for all terms y. FC is stated in arithmetic as: for every k there are a palette and marks such that for every n the first n constraints can be met.

**PF(k).** There are N partial functions on {0,…,N−1}, each defined on an initial segment, with f_i∘f_j = f_{f_i(j)}∘f_i. If f_i(j) is undefined, the subscript stands for the identity. There are k marked indices a with f_a: a → a. For marked a < b < c < d some i strictly between a and b has domain exactly c, values below d, f_i(a) = b and f_i(b) = c.

## Checked

I went through both arguments line by line.

**F to FC.** Evaluate terms in the table and color by level. The constraints are then instances of the table's laws. Evaluation is primitive recursive, so this is a PA argument, and it costs no mark.

**FC to F, the coloring part.**

1. Color of e: the second rule with x = y = e gives that e has the last color.
2. Left multiplication preserves weak comparisons, by U_{zx}(zy) = z(U_x y) and the first rule. A top term t cannot send a lower term to the top. So t acts strictly increasingly on the finitely many used colors, and fixes each of them.
3. The context induction is correct. The hypothesis must hold for all top t and all terms u at once. In the left case it is used first for the pair (t, uy), then for the pair ((tu)t, (tu)y). Both multipliers are top by the first rule. The rewriting (tu)(ty) = ((tu)t)((tu)y) is an instance of the third law.
4. Any two top terms can be exchanged in every context. So the top class of the quotient is the class of e. The quotient order is the order of the used colors, and the witness rules pass to it.

**FC to F, the finiteness lemma.**

5. I rederived strict increase, the fact that a row never lowers a level, and the fact that the row of any x ≠ e sends the highest ordinary level to the top.
6. The path bound 2^s − 1 is right. The terms before the first one killed by p form a path in the image of L_p. The terms after it form a path in the image of L_{x_i}, with multipliers x_i y. Both images have at most s − 1 ordinary levels. The sum is 2(2^{s−1} − 1) + 1.
7. Every ordinary element lies on a path that starts at a generator, and the recursion for B(s,m) bounds the count.

**The one-row form** (last section of F.md). Correct. If a composite W meets the rule, each factor q that moves a lies below W pointwise, and q²(t) ≥ c for its own level t. This forces t = a, q(a) = b and q(b) = c.

**F(k) to PF(k).**

8. The level calculus of §1.1 follows from the laws and the total preorder. I checked each identity in (6) and the cut law.
9. The relation in §1.2 is a congruence. The delicate case is right multiplication of a pair (ry, ty). If ry ≠ e, the level of y lies below that of r, so the predecessor level i exists. The argument through (ry)r = e is right.
10. In the quotient each level has one root, and (7) holds. With the root first in each level, its index counts the labels of lower level. Domains are initial segments. The witness has index strictly between a and b, because xx ≠ e. Its domain is exactly c: rule 2 gives values below D for all inputs of level below C, and g_x(C) is the top.

**PF(k+1) to F(k).**

11. Filling the blanks turns (1) into the third law, also when a product is e.
12. The set S in (8) is closed under all left multiplications. Both directions of (9) are correct. They need only the element r from the definition of S. So (4) restricted to S is inclusion of nested sets, hence a total preorder.
13. (10) gives the exact place of each mark. In §2.3 both i ∈ S and the tie of i with a follow as written. Rule 2 needs (10) at c and at d, and both are marks.
14. The extra mark is used only as the fourth point for triples. All steps are bounded searches on a finite table, so "uniformly in k" and "over PA" are justified.

**Small cases.** I wrote a separate short program and ran none of the project's scripts.

| test | result |
|---|---|
| all tables with at most 5 labels satisfying the three laws | 44,208 tables, of which 393 also have the total preorder |
| for those 393: path bound, congruence of §1.2, unique roots, law (1), (8) to (10) | no failure |
| all tables with at most 4 labels, with every coloring that satisfies the first two FC rules | 1,117 colorings, 1,087 with several top labels. In each, top labels are exchangeable and act as the identity in the context quotient |
| all 64,000 lists with N = 3 | 368 satisfy (1). S and (9) behave as claimed. S is a proper subset in 360 of them |
| the eight-row example | satisfies (1) and (2) with marks 0, 4, 6, 7 |
| the 31-label Laver table with four marks, and a 61-label version with two copies of each ordinary label | the passage to PF and back works |
| full Laver tables with 2, 4, 8 labels | longest paths 1, 3, 7, so the bound 2^s − 1 is attained |

## Not checked

- That ACA₀ proves the same arithmetic sentences as PA. I took this standard theorem on trust and looked nothing up.
- The bounds for F, FC and PF, and the parts of the cited notes that concern them. The equivalences do not use them.
- [The source's own review of the PF note](../results/f/partial-functions/REVIEW.md). I did not read it before or after reaching my verdict.
- The project's check scripts. I looked at them and did not run them.

I relied on no unread file. The definition of F comes from [the original note](../results/f/full-domain-triples/README.md#the-finite-question), where I read that section. §1.2 repeats the cited root argument in full, and I read [that source](../results/f/probabilistic-square-roots/README.md#21-make-the-roots-unique) too.

## Findings

Errors: 0. Gaps: 1. Minors: 3.

1. **Gap.** Place: F.md, "A finiteness lemma", the induction on s, and the sentence "The context quotient, infinite path and inductions can be formed in ACA₀."
   Problem: the lemma is stated for "any such actual algebra", and the induction step passes to a different, possibly infinite, algebra. So the induction formula quantifies over all algebras, which are sets of numbers. ACA₀ has induction only for formulas without set quantifiers. The number s comes from the palette for an arbitrary k, so it may be nonstandard, and the induction cannot be unwound into finitely many steps. Adding induction for formulas with one universal set quantifier is not harmless. By a known argument with partial truth predicates, it proves the consistency of PA, so conservativity over PA is lost. As written, the text therefore does not justify "over PA".
   Repair: fix the one quotient algebra P. For a finite sequence w of elements, let P_w be the image of P under the composite of their left multiplications. Prove by induction on s: for every w, if P_w has at most s ordinary levels, then every path in P_w has at most 2^s − 1 terms and every finite set of elements of P_w has at most B(s,m) members. This formula has no set quantifier. The step stays inside the family: for p in P_w, the image of P_w under L_p is again some P_v, with p put in front of w. The same covers the images used to count successors. Each P_w is generated by e and the images of the m letters.

2. **Minor.** Place: F.md, same section, "U_w=U_yU_x since U_yw=w and w<y".
   Problem: the reasons given yield only U_wU_y = U_w. One more identity is needed.
   Repair: add U_yU_x = U_{U_y(x)}U_y = U_wU_y, the endomorphism identity for w = U_y(x).

3. **Minor.** Place: F.md, "Conversely use one extra mark and finally discard the largest".
   Problem: the levels of the quotient are the colors that are used. A marked color need not be used. The largest mark appears in the rules only as an upper bound d. The text does not say why the retained marks are levels, and it gives no count of marks.
   Repair: say that FC(k+1) implies F(k) for k ≥ 3, because then each retained mark is the color of q, qq or q(qq) for some letter. For k ≤ 2 use FC(4) and forget marks. The remark on small requests already points to this.

4. **Minor.** Place: F.md, end of the finiteness section.
   Problem: the step from "the quotient has at most B(s,m) elements" to a number that codes a finite table is not mentioned. The function B grows like an iterated exponential.
   Repair: one sentence. B is primitive recursive, so PA proves that it is total. The bound then gives a finite list of representatives by induction for arithmetical formulas.

No finding concerns the PF note. I found no error in the statements quoted on the pages [FC](../principles/fc.md) and [PF](../principles/pf.md).

## What the result depends on

- The FC half: the conservativity of ACA₀ over PA, a published theorem. It uses no other result of this repository. The header of F.md says draft. I did not change it.
- The PF half: nothing outside the note. Its header says "checked by a second reader", as the source reported. I did not change it.
- All bounds listed for FC and PF come from F through these equivalences. They keep the status they have for F. Finding 1 touches the claims about FC only. It does not touch the bounds for F or PF.
