# Report: the order of the variants of F, the growth of their tables, and no way back to the Laver period statement

Written by Claude (claude-opus-5-6) on 2027-01-01 from [the variants note](../results/f/full-domain-triples/drafts/huge-P-variants.md) and the section "LT comparison and limits" of [the upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md#lt-comparison-and-limits) at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work, one of two readers working without contact
other vendor: yes
claim: For the unbounded statements Q ⇒ C ⇒ F ⇒ G ⇒ P, and no primitive recursive function bounds the size of the tables for Q, C, F or G. Assuming Hu's Theorem A, LT implies Q and F over PA, and under consistency assumptions neither implies LT over PA. A 28-element table satisfies F but not C on the same four marks.
verdict: holds as written

Findings: 0 errors, 0 gaps, 4 minor points.

The LT part assumes two things that I did not check: Hu's Theorem A, which is a preprint, and the theorem that ZFC with one 2-huge cardinal proves Q.

## The claim as I understood it

All tables are finite and left distributive, with e a left identity and a right zero. In a table of order r, "x is at most y when the r-th iterate of row x sends y to e" is a total preorder, and its classes are the levels. P, F, C and G use order 3, and Q uses order 4. Each statement says: for every k there is a table with k marked levels below the top that passes the test.

- **Q**: every four marks are the successive levels visited by some row.
- **C**: every three marks a, b, c have one row x visiting them such that, for every later mark d, some endomorphism T moves a to b to c to d, and cutting T back at d gives exactly the row x, label by label.
- **F**: every four marks a, b, c, d have a row visiting a, b, c that sends every level below c below d.
- **G**: every four marks a, b, c, d have a row starting at a that sends a to b and sends c to d or lower. G also includes P.
- **P**: every three marks are visited by some row.

There are four assertions.

1. Each statement implies the next, for the statements "for every k". The table and the number of marks may change on the way.
2. If a function gives, for every k, a bound on the size of some table for k marks in Q, C, F or G, then it is not primitive recursive. In fact the smallest size eventually exceeds every primitive recursive function.
3. PA proves that LT implies each of them. PA does not prove the converse for any of them, if the theory T_H is consistent. Here T_H is ZFC with one axiom for each finite order of hugeness. Consistency of ZFC + H(2) is already enough.
4. On one table of 28 elements and the marks 0, 1, 2, 4, F holds and C fails. This does not separate the two unbounded statements, and the note says so.

## Read and not read

Read in full: the variants note; the section on LT, and for its notation the opening statement, "Scope and sources" and "The precise finite statements" of the upper referee report; the principle pages for F, Q and LT; [the scheme T_H](../definitions/finite-hugeness-scheme.md); [the earlier cut argument](../results/huge/overlapping-triples/2026-12-26-huge-lower-3/copies.md), §1; [the earlier growth reduction](../results/huge/overlapping-triples/2026-12-26-huge-lower-5/README.md), §§1 to 3; the definition of P and its action rules in [the original question](../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md). The variants note repeats what it needs from these, so its §§3 to 5 can be checked alone.

Looked up: pages 1 to 8 of [Hu's preprint, version 1](https://hexagonmath.org/pdf/2612.03816v1), for the exact statement of Theorem A and of formula (2.2).

Relied on without checking:

- the proof of Hu's Theorem A;
- ZFC + one 2-huge cardinal proves Q. I read the outline in §6 of the note but did not judge it. It has [its own summary of two reports](2026-12-31-claude-f-tree-algebra-summary.md), of which I saw the summary and the start of report a;
- the witnessing theorem for primitive recursive arithmetic, and the fact that the functions H_i majorize all primitive recursive functions. Both are standard. I checked the note's sketch of the second.

Not read: Dougherty's paper, since the note writes its version of the argument out; any Lean file; the script of the note; any other report on this claim.

## Checked

**§1, the definitions.** In F the cutoff gives x(c) = ∞ because x visits a, b, c and the third iterate is e. Since x is strictly increasing until it reaches the top, the whole test is the single inequality at the level before c. In G, if u(b) were at most c, then the third iterate of u at a would be at most u(c), hence below the top. So u(b) lies strictly between c and u(c).

**§3, the action facts.** I derived each one.

- An endomorphism T that fixes e satisfies T L_y = L_{T(y)} T, so it preserves the comparison and ties. The top class is {e}, because L_e is the identity.
- Reflexivity gives U_y L_y = U_y, so U_y is idempotent, and a ≤ b exactly when U_a U_b = U_a.
- For a < b, the element w = U_b(a) is not e and is tied with a. So T(w) is not e when T(a) is not e, and this gives T(a) < T(b). It also shows that U_y fixes the levels below that of y.
- A finite chain then gives that T never lowers a level. A row fixes the levels below its own and strictly raises the others, because its r-th iterate kills them.
- On five marks p, a, b, c, d with the two consecutive windows, the rows y, y∗y and y∗(y∗y) carry the first window to the three missing quadruples (p,b,c,d), (p,a,c,d) and (p,a,b,d). Induction on the span then works, since both windows used are shorter.

**Q ⇒ C.**

- *The quotient.* The relation is a congruence, and e is alone in its class, so the comparison and all levels survive.
- *The cut.* For v and v′ at level d, the labels U_v(y) and U_{v′}(y) have equal level. If p = U_v(y) is not e, then y moves a level below d. Some point of that orbit below d is sent to d or higher, so p kills it, and by monotonicity p kills d. Hence L_p L_v = L_p, which gives U_v(y)∗z = U_v(y∗z).
- *All contexts.* Pairs of this kind are carried to pairs of this kind, or to equal labels, by multiplication on either side. So they are identified.
- *The table B.* The labels whose third iterate kills them are closed under all left translations of A. B has a label at every level. On B third and fourth iterates agree, since L_t³(t) = e gives L_t⁴ = L_t³. So B has order 3 with the same levels.
- *Continuation.* With d₀ the next mark after c, x = U_{d₀}(z) lies in B and L_x = U_{d₀} L_z. For a later d, U_d L_y = L_y U_{d₀} and L_y U_{d₀} = U_{d₀} when y has level d₀ and moves it to d. This gives the displayed chain of equalities for every d with the same x. Two spare marks are enough: one for d₀ when c is the last retained mark, and two to complete a quadruple that begins with d₀ and d.

**C ⇒ F.** T(c) = d is below the top, so T(i) < d for i < c, and the cut at d fixes T(i).

**F ⇒ G.** Since t fixes a and b, the row u = t∗x starts at a and sends a to b. Also u(q) = u(t(p)) = t(x(p)) < t(q) = d. So u(q) is below the top, and u(c) < u(q). Keeping every other one of 2k−1 marks leaves one spare mark in each gap.

**G ⇒ P.** By definition.

**§5, the lower bound.**

- *The two copying rules.* In each, the image list begins exactly at the current end, and its last bound stays below the top. The base, or the pair of bases, is fixed by the row used. So the length doubles at each old step. Length 0 is also right.
- *The nested induction.* For m = 1 the last triple witness gives one step. For j = 1, rule 1 uses the triple (z₀, z₁, η₀). For j > 1, rule 2 uses a consecutive quadruple through η₀. The new list keeps its first two points z_j and η₀, so all three hypotheses hold one index lower: the quadruples through z_j, the crossings over z_{j−2} and z_{j−1}, and the triples through η₀. The crossing row then moves the base to z_j. Its start is strictly above η_m, by the fact on G in §1, which needs order 3. This proves D_j(m+1) = L + D_{j−1}(2^L).
- *The descent.* With k marks the first index is k−3, and the hypotheses at each index are consecutive quadruples and triples of the marks. The last step uses rule 1 and the distance bound, and gives 1 + 2^m levels. This is 5 for four marks and 257 for five.
- *Domination.* I checked D_j(t) ≥ 2^{t−1}, D_{j+1}(t+1) ≥ D_j(D_{j+1}(t)) and, by induction on j, D_j(2t) ≥ 2H_{j−1}(t) for t ≥ 4. The first two use D_{j−1}(2^L) ≥ L. The case t = 4 of D_{j+1}(t) ≥ 2t is 8 ≥ 8. The index j is reached after k−3−j updates, each at least a doubling, so its input passes 2k.
- *The other statements.* A Q table for k+2 marks gives a C table for k marks that is not larger. The same C table serves F. An F table for 2k−1 marks serves G for k marks. A primitive recursive bound for any of them would therefore give one for G.

**§6 and the audit, LT.**

- Theorem A of the preprint says that PA proves LT equivalent to uniform arithmetic Σ⁰₁ reflection for T_H. T_H has one axiom for each standard order n ≥ 1. Formula (2.2) quantifies inside PA over numeral instances and proof codes. This is the form that is used.
- From one proof in T_H of "for every k some table passes", PA obtains a proof of each numeral instance. Reflection makes each instance true, and partial truth agrees with the fixed formula. This gives LT ⇒ F, and word for word LT ⇒ Q, C and G.
- For the converse: if PA proved F ⇒ LT, then S = ZFC + H(2) would prove F, hence LT, hence Con(T_H), hence Con(S). By Gödel's second theorem S would be inconsistent. The same holds with Q, C or G in place of F. Consistency is the only added assumption. No truth of LT or F is used.

## Verified with my own script

I wrote a short program and did not run the program of the note. It agrees with the note on everything listed here.

- **Laver table of size 32.** Row 1 visits 0, 1, 2, 4. Without label 1, all distributive laws and the order-3 comparison hold. The rows 17, 13, 3, 2 witness the four triples, row 17 passes F, the equation for C holds with T = L₁ and v = 16, and no row passes G on these marks.
- **The 28-element table.** It is closed, it misses exactly 1, 5, 9, 17, and it satisfies the laws and the comparison. Row 25 is the only witness for (0,1,2) and passes F. Row 2 is the only witness for (1,2,4).
- **All endomorphisms of that table.** There are 32 that fix e. Exactly one moves 0 to 1 to 2 to 4. It sends 25 to 2 and 2 to 12. No row equals its cut at 16. The two values 18 and 26 are as printed, and the table of four maps is right. So C fails. The shorter test with one input fails too.
- **The other examples.** The 46-element and 45-element tables in the Laver table of size 2¹⁷ pass all checks, with every distributive law tested, and the displayed level values are right. The 1,090-element table is closed, satisfies the comparison, and has the stated triples and the G row 13.
- **The recurrence.** It gives 257 for five marks.

I did not recheck the last bullet of §2, on the constructions with 2,226 and 6,859 labels. The claim does not use it.

## Findings

No error and no gap. The minor points ask for a sentence each.

1. Place: variants note, §5, the last sentence before "Consequently none of these four".
   Problem: minor. It gives the change in the number of marks only for the step from F to G. For Q two further marks are lost, and the table passes to a quotient and a subalgebra.
   Repair: say that neither operation increases the size, and that a shift by two marks is absorbed by the same majorant.
2. Place: variants note, §6, "LT over PA gives uniform arithmetic reflection for T_H, and so implies each candidate".
   Problem: minor. The step from one proof of a "for every k" sentence to reflection on each numeral instance is not mentioned. The audit writes it out, but only for F.
   Repair: point to the audit, and say there that the argument uses only that the statement has the form "for every k a checkable witness exists" and is proved in T_H. Then it covers Q, C and G.
3. Place: variants note, §6, "assuming consistency and the indicated results".
   Problem: minor. It does not say which theory is assumed consistent. The argument needs Con(T_H), and the audit shows that Con(ZFC + H(2)) is enough.
   Repair: name the theory.
4. Place: variants note, §1, the chain of implications, and the principle page for F, under "Variants", where the arrow to P is called strict.
   Problem: minor. Neither names a base theory. The chain is finite combinatorics and goes through in PA. The remark on the page that the arrow to P is strict is a statement about provability in primitive recursive arithmetic, and it also uses the separate result that P has a primitive recursive construction. Nothing here shows that PA fails to prove P ⇒ G.
   Repair: add "over PA" to the chain and "over primitive recursive arithmetic" to the remark on strictness.

## What the result depends on

- The implications, the growth bound and the 28-element example use nothing else in the repository. They use standard facts on primitive recursive functions.
- LT ⇒ Q and F, and the failure of the converses, use Hu's Theorem A (a preprint, not verified in this project) and [Q from one 2-huge cardinal](2026-12-31-claude-f-tree-algebra-summary.md), which is checked by a second reader.

## Confidence

- The implications: about 98 percent. The 28-element example: about 99 percent.
- The growth bound: about 96 percent.
- The comparison with LT, given its two inputs: about 98 percent. I give no number for Hu's theorem itself.

What would change my mind: a table that satisfies G on five marks with fewer than 257 levels; a label in the quotient of a Q table for which the cut depends on the choice of v; or a mismatch between the axiom H(2) in Hu's scheme and the 2-huge cardinal used for Q. The last would do no harm to LT ⇒ Q if a higher order of hugeness covers it.
