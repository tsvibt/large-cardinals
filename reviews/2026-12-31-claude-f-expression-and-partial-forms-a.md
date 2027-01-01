# Report: F, Expression Colors and Partial Functions are equivalent over PA

Written by Claude (claude-opus-5-6) on 2026-12-31 from [F as a coloring of expressions](../results/program/quantifier-tradeoffs/F.md) ("the coloring note") and [F via partial functions](../results/f/partial-functions/README.md) ("the partial function note") at commit 82e4558c5b5e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA proves that F is equivalent to FC. PA also proves, for all k, that F(k) implies PF(k) and that PF(k+1) implies F(k).
verdict: holds with repairs named

Count: 0 errors, 1 gap, 3 minors. All four are in the coloring note. The gap concerns the base theory only, and a repair is given below. For the PF half alone, my verdict is "holds as written".

## The claim as I understood it

- **F(k).** There is a finite table with a left identity e that also satisfies xe = e, and with x(yz) = (xy)(xz). The relation "x(x(xy)) = e" is a total preorder, and its classes are the levels. There are k marked levels below the top. Every increasing marked triple A < B < C is the list of levels of x, xx, x(xx) for some x. If D > C is also marked, some such x sends every level below C to a level below D.
- **FC.** For every k there are a finite ordered palette and k marked colors below its last color such that, for every n, the first n constraints can be met. The constraints concern formal expressions in e and one letter per marked quadruple. They say that equal expressions have equal colors, that the last color is kept under prefixing, that x(x(xy)) has the last color exactly when x has a color at most that of y, and that each letter does for its quadruple what x does in F. The palette is chosen before n. The form is Π⁰₃.
- **PF(k).** There are N partial functions on {0,…,N−1}, each defined on an initial segment, with f_i ∘ f_j = f_{f_i(j)} ∘ f_i. An undefined subscript means the identity. There are k marked indices a with domain exactly a and values below a. For marked a < b < c < d some i strictly between a and b has domain exactly c, values below d, f_i(a) = b and f_i(b) = c.

The coloring argument goes from FC with max(k+1, 4) marks to F(k). The loss of one mark does not matter for the universal statements.

## What I read

- Both notes, in full, including the last section of the coloring note (the one-row form of F).
- The principle pages [FC](../principles/fc.md) and [PF](../principles/pf.md), the statement part of the [F page](../principles/f.md), and the definition of F in [the full-domain triples program](../results/f/full-domain-triples/README.md#the-finite-question).
- Section 1 of [Terms](../results/f/words-and-cuts/Terms.md), which repeats the finiteness argument.
- [The source's own review](../results/f/partial-functions/REVIEW.md) of the partial function note, and its checker. I saw this review before I had finished my own reading. I then went through the proof step by step without using it. I read the checker and did not run it.

## Checked

### FC

1. **The form of FC.** Each constraint mentions finitely many expressions. Equality is given by single rewrites, so no decision procedure for equality is needed. Once the palette and n are fixed, the search is bounded. The form is Π⁰₃ as stated.
2. **F gives FC.** Evaluate expressions in the table and use levels as colors. All clauses follow directly, in PA. With fewer than four marks there are no letters except e, and nothing is lost.
3. **The last color.** Since e(e(ee)) = e, the color rule with x = y = e gives e the last color.
4. **Top translations fix used colors.** U_{zx}(zy) = z(U_x y) gives weak monotonicity, so each translation acts on used colors. If t has the last color and u does not, then tu does not. Applying this to U_v u gives strictness. A strictly increasing map of a finite chain to itself is the identity.
5. **Contexts.** I redid the induction on the depth of the hole. Both identities are correct: y(tu) = (yt)(yu) and t(uy) = ((tu)t)((tu)y). The multipliers yt, t and (tu)t all have the last color, by the prefixing rule. The left-argument case uses the induction hypothesis twice, in a context of smaller depth. The second induction, on two top terms, also holds.
6. **The quotient.** Equality of colors in all contexts is a congruence. Its top class is the class of e alone. The comparison in the quotient is the order of colors, so it is a total preorder.
7. **The level lemma.** Every identity holds (see finding 2 for one badly explained step). Strictness, extensivity and the killing of the highest ordinary level follow.
8. **Paths and size.** The bound 2^s − 1 is correct. The prefix and the suffix each lie in an image with at most s − 1 ordinary levels, and 2(2^(s−1) − 1) + 1 = 2^s − 1. For the suffix I also checked that the multipliers can be taken inside the image: x_{i+2} = x_{i+1}y = x_{i+1}(x_i y). The recursion for B is a valid overcount.
9. **Passing to PA.** ACA₀ proves the implication, and the implication between the two numerical statements is arithmetic. Conservativity of ACA₀ over PA for arithmetic sentences then applies. No set quantifier is left in the conclusion.
10. **The one-row form.** The argument is correct. A factor q that moves a lies below W pointwise. Its level t is at most a. The displayed chain forces q²(t) = q²(a) = q(b) = c, and strictness gives t = a and q(a) = b. Then q itself is the witness. The identity map is excluded by a < W(a).

### PF

1. **Partial and total maps.** Filling the blanks with e turns composites into composites and an undefined subscript into the identity row. So the composition law is exactly left distributivity, domains included.
2. **§1.1.** The three equations in (6), the cut law, strictness and extensivity all follow from the axioms of F.
3. **§1.2.** Every level has a root. The generating pairs are stable under left and right multiplication. For right multiplication of a pair (ry, ty) I checked that the predecessor level exists, that (ry)r = e, and that (ry)z = r(yz). The congruence lies inside the tie relation, so e stays alone and no comparison changes. Equation (7) holds, also when the level goes to the top.
4. **§1.3.** Domains are initial segments because rows are monotone on levels. The marked rows have the exact domain and range required. The witness is not a root, so its index lies strictly between a and b. Its domain is exactly c, and its values lie below d.
5. **§2.1.** The set S is closed under all rows. I checked both directions of (9). The converse uses r from the definition of S and the fact that U_x is an endomorphism fixing e. The rows in B(x) range over the whole table, as the note says.
6. **§§2.2 and 2.3.** Equation (10) holds for every marked index and every label in S. The witness i ties with a, and two applications of its row give the levels of b and c. The full-domain clause follows from (10) at c and at d.
7. **Counting marks.** One extra mark serves as the fourth point for triples that end at the last retained mark. The cases k = 0, 1, 2 hold.
8. **Base theory.** Everything is a finite construction with bounded checks, uniform in k. PA suffices.

### Small cases, by my own script

- All tables of size at most 4 with an identity e as above and the left distributive law (1, 2, 21 and 652 tables). In those that satisfy the order axiom of F (1, 1, 3 and 25) I tested the path bound, the root quotient, the initial domains and the marked rows. I also tested that the resulting list satisfies the composition law and equations (9) and (10).
- All colorings of these tables that satisfy the first two color rules (1,117 in total, 1,087 of them with more than one top element). In every case all top elements have the same color in every context, and the quotient satisfies the order axiom of F and the path bound.
- All lists with N at most 3. I found 1, 2, 16 and 368 lists satisfying the composition law, as the source reports, and (9) and (10) held in each.
- The eight-row example with marks 0, 4, 6, 7. It is correct, and the reverse construction works on it.
- The Laver tables modulo 16 and 32 with label 1 removed. The longest paths have 14 and 30 terms. The bounds are 15 and 31. For the second table I also ran the four-mark round trip through PF. Random compositions of rows in both tables gave 649 instances of the one-row condition, and the argument for it held each time.

These tests cover small cases only.

## Not checked

- Conservativity of ACA₀ over PA is used from general knowledge. It is a standard theorem, and I did not look it up.
- The bounds for F, and the literature that the notes cite for background.
- The categorical version, the source note on canonical roots, and the literature review linked from the partial function note. The proof does not depend on them, because the partial function note repeats the root argument in full.
- The rest of Terms, and all of the Words note.

## Findings

1. **Gap.** Place: coloring note, "A finiteness lemma", both inductions on s, with the sentence "The context quotient, infinite path and inductions can be formed in ACA₀."
   Problem: both inductions are worded for "any such actual algebra" with s ordinary levels. The induction hypothesis is then applied to a different algebra, the image of a row. Read literally, the induction formula quantifies over all algebras given as sets of numbers. That is a Π¹₁ formula. ACA₀ has induction only for arithmetic formulas, and s comes from the palette, so it may be nonstandard in a model. As written, the argument is therefore not shown to be a proof in ACA₀, and the step to PA rests on that.
   Repair: fix the one quotient algebra A. For a finite sequence σ = (p₁,…,p_r), let H_σ = L_{p_r}…L_{p_1} and let A_σ be the image of H_σ. Require each p_{i+1} to lie in the image given by p₁,…,p_i. Every algebra met in the induction is some A_σ: the image of A_σ under L_p, for p in A_σ, is A_{σp}. Now prove by induction on s: for every σ such that A_σ has at most s ordinary levels, every coded path of ordinary elements in A_σ has at most 2^s − 1 terms. Then prove in the same way that every finite list of distinct elements of A_σ has length at most B(s,m). Here A_σ is generated by e and the images of the m generators under H_σ. Both formulas are arithmetic in A, and the steps of the note go through unchanged.
   The same gap is in [Terms, section 1](../results/f/words-and-cuts/Terms.md#finiteness-and-the-base-theory), which makes the same claim about ACA₀.

2. **Minor.** Place: coloring note, "A finiteness lemma", "U_w = U_y U_x since U_y w = w and w < y".
   Problem: the equation is true, but the reason given does not lead to it directly.
   Repair: since U_y is an endomorphism and w = U_y x, we have U_y U_x = U_w U_y. Since w < y gives U_w y = e, we have U_w U_y = U_w.

3. **Minor.** Place: coloring note, "The question", last paragraph ("Small requests can always use at least four marks").
   Problem: in F a marked level must be the level of some element, but a marked color need not be used by any expression. The note does not say why the retained marks are used. With fewer than four marks they may not be.
   Repair: say that with at least four marks, every mark except the largest is one of the first three entries of some quadruple. Its color is therefore the color of some q, qq or q(qq).

4. **Minor.** Place: coloring note, from "Why a coloring gives a table" to "A finiteness lemma".
   Problem: the letter s first names the last color and then the number of ordinary levels. "Nonidentity translation" means a row L_x with x ≠ e, which is not said.
   Repair: use a second letter, and say this once.

I found no problem in the partial function note.

## What the result depends on

- The definition of F. I compared it with both notes clause by clause, and they agree.
- Conservativity of ACA₀ over PA, for the direction from FC to F only.
- No other result in this repository. The equivalence does not use any bound for F.

## Verdict and confidence

Verdict: **holds with repairs named**. The PF half holds as written. The FC half needs the repair in finding 1. I believe that the statement is true as claimed.

My confidence is about 98% for the PF half. For the FC half it is about 96%, with the repair. A wrong identity in the context induction or in the path argument would change my view of the FC half. I checked both by hand and on the small cases above. Whether finding 1 is called a gap or a minor point is a matter of judgment. The note claims that ACA₀ suffices, which is true, but it does not show how the induction is kept arithmetic.
