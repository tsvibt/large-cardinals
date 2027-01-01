# Report: Four other forms of F: square roots, words, categories, one row per quadruple

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/f/probabilistic-square-roots/README.md`, `results/f/words-and-cuts/README.md`, `results/f/symmetric-coequalizers/README.md` and the last section of `results/program/quantifier-tradeoffs/F.md` at commit ad7ad06c8563. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: Over PA, F is equivalent to each of four statements: one about random square roots in a finite left-distributive algebra, one about words with many distinct lengths, one about coequalizers and coimages in a finite category, and the form of F that asks for one row per marked quadruple.
verdict: holds as written

Errors: 0. Gaps: 0. Minor remarks: 4.

## The claim as I understood it

F(k) asks for a finite left-distributive table with a left identity and right zero e. The relation "L_x³(y) = e" must be a total preorder. There are k marked levels below the top. Every marked triple a < b < c is realized by x, xx, x(xx) for some x. For every marked quadruple a < b < c < d some such x also sends every level below c to a level below d. F says this for all k. Each of the four statements below also has the form "for every size there is a finite witness", and each proof gives explicit bounds.

1. **Square roots, PS(n).** There is a finite left-distributive algebra and an element p whose square roots are linearly ordered by "uv = p". Four independent uniform elements are squared. With probability above 1 − 1/n the squares are four distinct roots a < b < c < d, and one x has ax = p, xa = b, xb = c and sends the predecessor of c below d. Claimed: F(12n+2) ⇒ PS(n), and PS(C(h,4)) ⇒ F(k) with h = max(4, k+1).
2. **Words.** There is a finite list of words, read as partial functions, with the composition law and with D³ empty for the diagonal D. Some of the rows are selected, with many distinct lengths. Letters of a shorter selected row are below every longer selected length. For selected lengths a < b < c some selected row of length c sends a to b to c. Claimed: k+1 marks of F give k lengths, and k+1 lengths give F(k).
3. **Categories, C(n).** There is a finite category whose epimorphisms form a linear order, with a functorial transport of endomorphisms and coequalizers of consecutive powers. It has n marked objects. Every marked quadruple has an endomorphism x of its largest member with coeq(x^i, x^(i+1)) = A_i = coim(x^(3−i)). Claimed: F(n) ⇒ C(n), and C(max(4, k+1)) ⇒ F(k).
4. **One row per quadruple.** In an F-table both marked rules can be replaced by one. For marked a < b < c < d some composition W of rows has a < W(a) ≤ b, W(b) ≤ c and W(c−1) < d, where c−1 is the preceding level. A single row q then does the same.

## What I read

- In full, line by line: the square-roots note, the words note and the coequalizers note.
- In `results/program/quantifier-tradeoffs/F.md`: the last section. I also read the section "A finiteness lemma", because it proves the facts on levels that the last section uses.
- `results/f/partial-functions/README.md`, sections 1.1 to 1.3, line by line. Step 4 of the words note depends on them.
- `results/f/words-and-cuts/Quantifiers.md` and `Terms.md`. The proof in the words note does not use them. It cites them for motivation, for a variant and for a check. I followed their arguments once and found no error. They are not covered by the verdict.
- The statement of F on the principle page and in `lean/cardinals/Cardinals/Triples/Basic.lean`. They agree with the statement used in the notes.
- `results/f/probabilistic-square-roots/REVIEW.md`, only after I had finished my own reading.

## Checked

**Facts on levels (all notes).** Correct. I redid the cut law, strict increase up to the top, extensivity, and that a row fixes exactly the levels below its own. The argument for the top level uses that it is the singleton {e}, which holds because L_e is the identity.

**Unique roots (square roots 2.1, coequalizers 3.2, partial functions 1.2).** Correct. The delicate step is right multiplication of a pair (ry, ty). If ry ≠ e, the level of y is below j, so j has a predecessor, and (ry)r = e follows. Then (ry)z = r(yz), a generating pair again. The class of e stays a singleton, so no test for equality with e changes.

**Square roots, F ⇒ PS.** Correct. The two spare marks supply a non-root square root of each kept mark. The copies keep distributivity, also when a product is e. They add no root. The failure bound is 4/(m+1) + 6/m < 10/(12n) < 1/n.

**Square roots, PS ⇒ F.** Correct. I checked these points in particular.
- p is itself a root, and the greatest one. This is derived from one witness, not assumed.
- L_p fixes every root, because a strictly increasing self-map of a finite chain is the identity. The quotient by meeting forward orbits is a congruence also when L_p has cycles.
- The replacement z = (xc)x kills c, keeps the two moves and keeps the bound below c. This holds also when xc = p or d = p.
- The comparison on the subalgebra S is computed through the least root r(y). Both directions of (8) and (9) hold, and (10) follows.
- The spare root of H serves triples that end at the last kept mark.

**Words ⇒ F.** Correct. The identity U_x = L_v L_u L_x with u = xx, v = uu holds. The root lemma applies twice, and its hypotheses r(yy) = e are met both times. So U_x is a single row with an initial domain, and totality follows from the numerical order. Selected lengths are exact level boundaries because ties cannot cross the end of a row. The step "the witness i ties with a" is right: otherwise row i would be defined at i(ii).

**F ⇒ words.** Correct. Each root row has exact length, and its letters lie below that length. A triple witness is taken with the next original mark as fourth, so its letters are below every longer selected length.

**Categories, section 1.** Correct. I checked (3) to (6), the pushout remark, the two useful cases, and both directions of the equivalence between coequalizers of consecutive powers and splitting of idempotents.

**Categories, C ⇒ F.** Correct. Every marked object is a split quotient of the largest mark T, because n ≥ 4 puts each in a quadruple ending at T. The set {g : g⁴ = g³} is closed and left distributive by equivariance and functoriality. The move of a witness from D to T by g = sxp is right: every split quotient of T below D is also one of D. So the full-domain rule is tested at all levels, not only at marked ones.

**Categories, F ⇒ C.** Correct. The rewriting terminates and the two reductions of a triple meet, also after identities are erased. The laws (12) and (13) follow. The epimorphisms of the Karoubi envelope are exactly the truncations. The transport is a functor; the step g∗Y = 1 is what makes it compose. The quadruple computation (15) gives all eight equalities.

**One row per quadruple.** Correct. Some factor q of W moves a, and q ≤ W pointwise. Let t be the level of q. Then t ≤ a. Since q is finite below c and q³(t) is the top, c ≤ q²(t) ≤ q²(a) ≤ q(b) ≤ c. Strict increase below the top forces t = a, q(a) = b and q(b) = c.

**Base theory.** All four reductions are uniform finite constructions with bounded searches and ordinary inductions, so PA suffices. None of them uses compactness or ACA₀. The use of ACA₀ in `F.md` belongs to the coloring form, which is not part of this claim.

## Verified independently

Scripts of my own, a few seconds each. They check special cases and do not replace the proof.

- The 128-element example: distributivity on all triples, the eight roots, the witness x = 2, and the count 2,923,776.
- The reverse square-roots construction, step by step, for every quadruple and every witness in five algebras: the Laver tables of sizes 8 and 16, both of these with added copies of non-roots, and the 31-label table. In the two with copies, p is not a left identity.
- The forward square-roots construction with a few copies, on two tables.
- The eight-row word example. Also all lists of 1 to 4 words with the composition law (2, 16, 368 and 19,868 lists). In each, U_x is a root row whenever U_x(x) = e. Where D³ is empty, every row length is an exact level boundary.
- The forward words construction on two tables, for three lengths.
- The category from the tables of sizes 8, 16 and 31. All conditions were tested by brute force, with epimorphisms by cancellation and coequalizers by all maps. I found 43, 108 and 256 arrows and 1, 2 and 4 quadruples, as the note says. The quadruples agree with those of the table in each case.
- The elementary construction without transport: the coequalizer formula for all endomorphisms of ordinals up to size 5.
- The one-row form: over all compositions of rows in four F-tables (from Laver tables of sizes 16 to 128) and in 60 small random subalgebras, a composition W exists for a quadruple exactly when a full-domain witness exists.

## Not checked

- I did not run or read the scripts that come with the notes.
- I did not look up any published theorem. None is used in the proofs. The links for the coimage convention and for background were not opened.
- The bounds of F, which the notes say transfer, are outside this claim.
- I relied on no result in the repository without reading its proof.

## Findings

All four are minor.

1. Place: `results/program/quantifier-tradeoffs/F.md`, last section, "Discard the last mark to obtain all triples".
   Problem: the exact form is not stated. The new rule is empty for fewer than four marks, so with the same k it is weaker than F(k). The equivalence is between the two statements for all k.
   Repair: say that the new form with k+1 marks gives F(k), and that F(k) gives the new form with k marks.
2. Place: same section, the displayed condition on W.
   Problem: W, q and c−1 act on levels, while W is introduced as a composition of maps on labels. The facts used (extensive, strict below the top, fixing lower levels) are proved only two sections earlier, inside the proof about colorings.
   Repair: one sentence that rows act on levels, with a pointer to those facts.
3. Place: `results/f/words-and-cuts/README.md`, Proof, step 4.
   Problem: the step starts from F(k+1) without saying so. The reader has to take this from "The question". It also rests on sections 1.1 to 1.3 of the partial-functions note, which the header does not name.
   Repair: open the step with "Start from F(k+1)" and add a line `Depends on:`.
4. Place: `results/f/symmetric-coequalizers/README.md`, section 4, Transport, "For the identity arrow this gives (1_X)_*u = u".
   Problem: a small step is hidden. Equivariance gives ((1_X)_*u)X = Xu = u. One also needs that (1_X)_*u lies in C(X,X), so that multiplying it by X changes nothing.
   Repair: add that clause.

## Confidence

About 97 percent that all four equivalences are proved by the arguments as written. A table, algebra, list or category that meets one of the forms and fails at a named step of the translation would change this. The likeliest place for something I missed is the quotient by orbits in section 3.2 of the square-roots note, or the erasure of identities in section 3.3 of the coequalizers note. I checked both by hand, and in the examples above.

## What the result depends on

- `results/f/partial-functions/README.md`, sections 1.1 to 1.3, for the words form only. Its header says "checked by a second reader", as reported by the source. I read these sections and found them correct.
- Nothing else. The other three arguments are complete in their own files.
