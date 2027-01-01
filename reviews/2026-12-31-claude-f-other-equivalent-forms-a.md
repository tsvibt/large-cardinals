# Report: Four other forms of F: square roots, words, categories, one row per quadruple

Written by Claude (claude-opus-5-6) on 2026-12-31 from the four write-ups named below at commit c18ea3377fb6. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude, claude-opus-5-6, a fresh job that took no part in the work
other vendor: yes
claim: Over PA, F is equivalent to each of four statements: one about random square roots in a finite left-distributive algebra, one about finite lists of words with many distinct lengths, one about coequalizers and coimages in a finite category, and the form of F that asks for one row per marked quadruple.
verdict: holds as written

## The claim as I understood it

F says: for every k there is a finite left-distributive table, with a left identity e that is also a right zero, in which "x is at most y when x(x(xy)) = e" is a total preorder, and in which k marked levels below the top satisfy two rules. Every marked triple is the sequence of levels of x, xx, x(xx) for some row x. For every marked quadruple a < b < c < d some such x also sends every level below c, marked or not, below d.

The four statements are these. Each begins "for every n there is a finite object", so each has the same quantifier form as F.

1. **Square roots.** A finite left-distributive algebra and an element p whose square roots are linearly ordered by "uv = p". Four random elements are squared. With probability above 1 - 1/n the results are four distinct roots a < b < c < d, and some x has ax = p, xa = b, xb = c, and sends the root just before c to a root below d. Exact form: F(12n+2) gives the statement for n, and the statement for the number of 4-subsets of an h-set gives F(k), where h = max(4, k+1).
2. **Words.** N words over N letters, each of length at most N, read as partial functions, with the composition law and with the third iterate of the diagonal empty. Selected rows have n distinct lengths. Every letter of a shorter selected row is below the length of every longer one. For lengths a < b < c some selected row of length c sends a to b to c. Exact form: k+1 marks in F give k lengths, and k+1 lengths give k marks.
3. **Categories.** A finite category with linearly ordered epimorphisms, a functor that transports endomorphisms, and coequalizers of consecutive powers. Each increasing quadruple of n distinguished objects is the sequence of coequalizers of consecutive powers of one endomorphism of the largest object, and in the opposite order the sequence of coimages of its powers. Exact form: F(n) gives C(n), and C(max(4, k+1)) gives F(k).
4. **One row per quadruple.** Both rules of F are replaced by: for marked a < b < c < d some composition W of rows has a < W(a) <= b, W(b) <= c, W(c-1) < d, where c-1 is the preceding level. One row is enough in place of W. One mark is lost on the way back to F.

## What I read

- In full: `results/f/probabilistic-square-roots/README.md`, `results/f/words-and-cuts/README.md`, `results/f/symmetric-coequalizers/README.md`, and the principle page `principles/f.md`.
- `results/program/quantifier-tradeoffs/F.md`: the last section is what I judge. I read the rest for its notation only.
- `results/f/words-and-cuts/Quantifiers.md`: section 4, which the words note cites, is checked. Its sections 1 to 3 and all of `results/f/words-and-cuts/Terms.md` were read but are not judged. The words note cites them as motivation and as the subject of a script, and no step of its proof uses them.
- `results/f/partial-functions/README.md`: sections 1.1 to 1.3, which the words note needs for the direction from F to words. Checked line by line.

I did not read any earlier report or review of these claims before reaching the verdict, apart from the opening lines of `results/f/probabilistic-square-roots/REVIEW.md`, which say who read that draft and not what they found.

## Checked

**Common facts about F-tables** (square roots, section 1 and 2.1; categories, 3.1 and 3.2; partial functions, 1.1 and 1.2). The cut law, strict increase below the top, and the fact that a row fixes the levels below its own and strictly raises the others all follow from left distributivity, the two laws for e and the total preorder. I redid the congruence that identifies tied roots. The delicate case is right multiplication of a pair (ry, ty). It needs a level just before the level j of r. That level exists because ry is not e, so y lies below j. The quotient keeps e alone in its class, so every test "equals e" is unchanged.

**Square roots, from F.** The copies keep left distributivity, also when an inner product is e. They add no root, because each copy squares to a mark below the top. The two extra marks are needed so that each retained mark is the square of a non-root, and they are used for this only. The failure bound is at most 4/(m+1) + 6/m, which is less than 10/m, hence less than 1/n for m = 12n.

**Square roots, to F.**

- The union bound over the 4-subsets of h draws is strict, as needed.
- The derivation of pp = p uses one successful quadruple, which exists.
- The map y to py fixes every root. I checked that this uses closure of the roots under products and the linear order, and that p is not assumed to be an identity.
- Identifying elements whose forward orbits under this map meet is a congruence, and it neither merges nor creates roots.
- The adjusted witness z = (xc)x is correct, including the case xc = p.
- Restricting to elements with third square p keeps all roots and witnesses. The least root generated by y gives the level of y, and equations (8) to (10) follow in both directions.
- The full-domain rule is obtained for every label, not only for roots.

**Words, to F.** I checked that the word law, with an undefined subscript read as the identity, is exactly left distributivity of the filled table. I redid the root calculation: U_x = L_v L_u L_x, and two uses of the lemma make it the row of a root. Hence its domain is an initial segment that omits x, and this gives totality. Numerical order refines level order. Each selected length is an exact boundary between levels. Row i then starts at the level of a, because a lower start would make row i defined at i(ii). This uses no condition on the index i.

**Words, from F.** The numbering places each root first in its level, so the row of a root has length equal to its index. Each triple witness, taken with the next original mark, has length exactly c and all letters below that mark. Root rows also obey the letter bound.

**Words, the cited last section of Quantifiers.md.** The variant without the diagonal law is correct as an equivalence with F. The equation i(ii) = c together with length c gives both U_i(i) = e and cc = e, so the needed labels lie in the subalgebra where the root lemma applies.

**Categories, section 1.** I checked the equivalence of condition 3 with splitting of idempotents, formula (3) in both directions, the chain (4), the pushout property, the action of split epimorphisms and of sections, and formulas (5) and (6). Formula (6) is used only for split quotients, as the text says.

**Categories, to F.** The endomorphisms g of T with g^4 = g^3 form an F-table whose levels are exactly the split quotients of T. Every mark is a split quotient of T because there are at least four marks. Moving a witness from D to T by g = s x p keeps the trajectory and the bound.

**Categories, from F.** I checked termination and local confluence of the rewriting (u,v) to (u*v, u), with identities erased. The resulting monoid has laws (12), its idempotents are the roots, and (13) holds. In the category of idempotents the only epimorphisms are the intended ones. The transport f_*u = Y(f*u) is multiplicative, unital, functorial and equivariant. The coequalizers and coimages of x = dt are as stated, also when unmarked levels lie between the marks.

**One row per quadruple.** Some factor q of W moves a. All factors are monotone and never lower a level, so q is at most W at every level. So q stays below the top on all levels below c, while its third iterate kills its own level t. This gives the displayed chain, and strict increase below the top gives t = a, q(a) = b, q(b) = c. The converse is immediate.

**Base theory.** Every construction is a finite search, a finite graph closure or an induction on bounded numbers, uniform in the parameters. I see no use of compactness or of ACA0 in the four equivalences. The conservativity argument at the top of `F.md` belongs to the colouring form, not to its last section.

**Finite checks with my own script** (I did not run the repository's scripts).

- Laver tables of size 8 and 16, and the tables of size 15 and 31 obtained by deleting label 1 from sizes 16 and 32. On every quadruple of levels, the original witness, the one-row form and the form with an arbitrary composition W agree.
- The category built from these tables satisfies conditions 1 to 3 by brute force. The set of quadruples satisfying (1) equals the set with an F witness, with the top allowed as fourth object. The counts for 8, 16 and 31 labels match the write-up: 43, 108 and 256 arrows; 15, 31 and 62 endomorphisms; 1, 2 and 4 quadruples.
- Section 3 of the square-roots note, run as an algorithm on these tables and on the full 32-element table. The last one is not itself an F-table, and the restriction step repairs it as the proof predicts. I also ran it on versions with two added elements that every row swaps, so that p is not an identity. All witnesses came out as F witnesses.
- The quotient that makes roots unique, on tables in which every root below the top was doubled.
- The count 2,923,776 for the 128-element example.
- The eight-word example, and all valid word lists of sizes 1 to 4 (1, 2, 8 and 52 of them). In each list every third iterate is the row of a root, numerical order refines level order, and row lengths are exact level boundaries.

## Not checked

- No example reaches the sizes in the quantitative forms: F(12n+2) is beyond any table I could build. Those parts are checked by reading only.
- No Lean proof was read. The notes mention Lean files only as pointers. Each proof supplies the facts itself.
- Sections 1 to 3 of `Quantifiers.md` and the whole of `Terms.md` are outside this verdict. So are the colouring and finiteness arguments in `F.md`.
- No published theorem is used in the four proofs, so none was looked up. The links to outside papers give background.

## Findings

Errors: none. Gaps: none. Minor points: four. None affects a proof.

1. Place: `results/program/quantifier-tradeoffs/F.md`, last section, "Discard the last mark to obtain all triples".
   Problem: minor. The cost in marks is not stated as a formula. The new rule for k+1 marks gives F(k). When k+1 is less than 4 the rule is empty, and then F(k) asks for no triple.
   Repair: say "k+1 marks give F(k); for k below 3 there is no triple to realize".
2. Place: the same section, "By extensivity and monotonicity" and "each translation fixes all lower levels".
   Problem: minor. These facts are proved earlier in the file for a different algebra, the quotient of a colouring. A reader of this section alone has no pointer to them for the original table. They hold there by the same proof.
   Repair: cite section 1 of the square-roots note.
3. Place: `results/f/words-and-cuts/README.md`, section 3, "Discard the largest selected length, leaving ordinary, distinct levels".
   Problem: minor. The reason is not given. The length N would be the top level. With three or more selected lengths, N cannot occur, since a selected row would have to output the letter N. So the discard is needed only when there are at most two lengths.
   Repair: one sentence, or none. The stated cost of one length is correct.
4. Place: `principles/f.md`, table of equivalent descriptions, row "categories".
   Problem: minor. The short description leaves out the transport functor. The write-up itself shows that without the functor the statement has an elementary construction for every n. I checked that construction by hand and on marks 1 to 32. So the short description, taken literally, is not equivalent to F.
   Repair: add "with a functor that transports endomorphisms along arrows".

## What the result depends on

- The direction from F to words uses sections 1.1 to 1.3 of `results/f/partial-functions/README.md` (checked by a second reader, as reported by the source). I rechecked those sections here.
- The other three equivalences use nothing outside their own text except the definition of F and, for the one-row form, the elementary facts named in finding 2.
- No bound on the strength of F is used or confirmed here. F itself stays open.

## Verdict and confidence

Verdict: holds as written.

Confidence: about 97 percent that all four equivalences are correct over PA with the stated numbers. The step with the most room for a hidden slip is the passage from the probability question to F in an algebra where p is not an identity. I redid it line by line and ran it on examples. A finite algebra with a successful quadruple on which that passage fails to return an F-table would change the verdict. So would a mismatch between the definition of F used here and the one intended.
