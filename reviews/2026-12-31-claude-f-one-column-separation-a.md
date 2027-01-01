# Report: a direct separation of F from the one-column principle C

Written by Claude (claude-opus-5-6) on 2027-01-01 from [F-C-separation.md](../results/f/columns-and-reflection/F-C-separation.md), with [F-internal-C.md](../results/f/columns-and-reflection/F-internal-C.md) sections 1 to 6 and [F-linear-columns.md](../results/f/columns-and-reflection/F-linear-columns.md) sections 1 to 3, at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated), for all three files
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA proves that for every r the finite principle C_{r+4} implies uniform arithmetic Σ⁰₁ reflection for PA with C_r, and that F implies every C_r. So PA proves that F implies reflection for PA with the one-column principle C. If PA with C is consistent, PA with C does not prove F.
verdict: holds as written

Count: 0 errors, 0 gaps, 6 minor points.

## The claim in my own words

All tables are finite, left distributive, with a left identity e that is also a right zero, and with levels read off from the cube of each row. F asks for tables with arbitrarily many marked levels in which every triple of marks is run through by one row that stays under control on the whole interval below.

C asks, for every n, for one list of n+1 levels and n successive moves. Each move is a row starting at the first level of the list. It carries everything reached so far twice without hitting the top. At each position a competing row agrees with the move on the earlier levels and does not overshoot at the next one.

C_r is C with r extra low marks, a common extra mark, and r marks inside one interval of each move. Certain triples of these marks have chosen rows that satisfy finitely many bounds.

The argument has three parts.

1. F gives every C_r, by choosing 5n+3+r+nr marks.
2. From a table for C_{r+4} one reads off chains of columns. The number of steps a chain can make below a level t is a number D(t). Numbers up to D(t) "exist at t". A chain with enough steps can be turned into a new, small certificate for C_r(p), even when p is much larger than the height of the columns. Its code is at most g(r, p, x), with g primitive recursive and x a number that exists two columns later.
3. Finite conditions on such chains are decided one after another in PA. This builds a definable structure of arithmetic with a truth predicate. It satisfies PA and, by part 2, C_r. So a proof in PA with C_r that a program halts gives a real halting computation.

The separation is then Gödel's second incompleteness theorem for PA with C. The conclusion is conditional on the consistency of PA with C, and it concerns proofs over PA. "Refutes the plan of proving F from C" has to be read with that condition.

## What I read

- F-C-separation.md, whole.
- F-internal-C.md, sections 1 to 6 line by line. I also read sections 7, 8 and the closing review, but did not check them. The claim does not use them.
- F-linear-columns.md, sections 1 to 3 line by line. I read sections 4 and 5 without checking them. The claim does not use them.
- [F-two-copies-Mahlo.md](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), section 1: the action laws and the laws for edges. I checked these.
- [F-lower-bound-audit.md](../results/f/full-domain-triples/reports/F-lower-bound-audit.md): part L1, and items 1, 2, 3 and 6 of the part on uniform proof codes, which is where the argument sends the reader for its coding convention.
- [F-one-column.md](../results/f/columns-and-reflection/F-one-column.md), only the definition of C, to see that it is the same C. It is.

I read no other report on this claim. I know of none.

## Checked

**The elementary laws.** The endomorphism L_y³ sends levels at or above that of y to the top and keeps lower ones. Rows are strictly increasing until they reach the top. The transport law (J▷P)J = JP holds, and edges compose, truncate and transport. These follow from the three identities and the total preorder, as written.

**F gives C and C_r.** I recomputed the following in F-linear-columns.md.

- The bounds E_i(a) < b_1, with the cases i = 1 and i = 2 done separately.
- K(S_i) = A(S_i), K(a) = M, and K(x) < N for x < b.
- D_i K = K E_i, and T_i = D_{i-1}(M).
- Both lines of (5).

With these outputs the marks of C_r fit: the common mark a lies above the list and below b_1, and the r interior marks lie strictly inside (b_j, M_j). The bound (2) of C_r needs only the full-domain row for the next mark. The mark count is right.

**Preparing the chains from C_{r+4}** (F-internal-C.md, section 2).

- Inequality (5) holds: an available column raises D by at least one between its first and last coordinate.
- The chain grown by prepending stays below the running bound w_j.
- The construction of J_0 from the two rows L and H uses (2) once on a mark and once on a value of a chosen row. Both uses are allowed by the wording of (2).
- All parts of (6) survive advancing the chain and every action that fixes through B_h. Such an action fixes s and z, so the transported equations hold at s and z themselves.

**The new list and its moves** (sections 3 and 4).

- The list needs 3p+2 columns, and 3p+5 are available.
- I rederived Z_i S_i = a_i, Z_i a_i < a_{i-1} and (7), with i = 1 separate. The reverse order of the columns D_i is what makes this work.
- (8) is two applications of (2) plus monotonicity. Then K S_i = A'S_i, K A_0 = μ, (9), the agreement of P^{[i]} with P through S_i, the bound for the competing row, and the bound for P² below GB_0 all follow.
- The moves are in the right order because the intervals [GB_0, GB_1] increase strictly.
- The r interior marks lie below μ, and μ < PS_1. The extra tests are images of old tests.

**The charge to numerical support** (section 5).

- Each generator has the stated companion row starting at s, and that row belongs to the old list.
- Every element of the generated subalgebra other than e has level at least z. So the word to the left of the rightmost generator fixes s, and the companion transports to any productive interval.
- An interval of the cut algebra lifts with the same endpoints.
- The single action J sends the interval above O_h and below T²_0. The row R then carries O into it, B stays fixed, and (5) gives one unit of support for each interval. Strict separation survives J, so the sum is right.

**The size bound** (section 6). I checked these by hand.

- The identity for erasing a nonproductive prefix, including level 0.
- The length bound 2^k − 1.
- The double induction that represents every ordinary element by a surviving word.
- The recursion for k.

I also ran a short script of my own on 283 subalgebras of the classical tables of sizes 8 to 128, each with at most three generators and a total preorder. The erasing identity held in all 53,376 cases that arose. No surviving word was longer than 2^k − 1, and that length was attained. Surviving words reached every ordinary element. The same script confirmed the 32-element example for F.

**The tests and the decision lemma** (F-C-separation.md, sections 2 and 3).

- Persistence, enlargement of the last coordinate, and passing over an edge hold for every rank. Rank zero is separate.
- In the decision lemma the action JQ keeps the first m edges visible, because QT^m_h lies below T^{m+1}_k. The new first column agrees with the failing one through position k−1. That covers the ranks of all premises and the admitted numbers.
- The height and length bounds are taken in the right order: the failure bounds are fixed first, then an old realization longer than their sum.
- The request (2) keeps a condition openable. The value x = D(T²_0) is exactly the number the finite claim needs, so no monotonicity of g is used.

**Induction** (section 4). The third test of (3) has rank k+1, and the shorter columns have height h−1 ≥ k+1, so it passes along the shorter chain. The descent from KA(i+1) to KA(i) uses one action for all three facts. The image under the position-k witness stays below Y_k. The case N = 0 is fine. The chain has as many edges as the value of the name, so a value far above h does no harm.

**Arithmetic and proof codes** (section 5).

- Agreement for bounded formulas works, because the numbers present form an initial segment and every witness below a present bound is present.
- The step from (2) to C_r in the structure compares a named rejecting computation with the real one in a common realization. It uses only determinism of the decider.
- Openness and the history of choices are fixed arithmetic predicates, so PA has the inductions it needs.
- The last step uses r = 0: F gives C_4, and C_0 gives C by forgetting data. Reflection gives consistency, and Gödel's theorem applies to PA with C as a recursively axiomatized theory.

## Not checked

- I wrote out no formal PA proof. That the evaluation of tests, the history of choices and the induction on proof lines formalize uniformly is checked at the level of the text and of the audit's templates.
- The preprint by Hu is cited by the argument. I did not open it. As far as I can see the separation does not need it, because the facts about tests are proved in the text.
- Gödel's second theorem and provable Σ⁰₁ completeness are taken as known.
- I did not compare the Lean principle `OneColumn.C` with the C of this argument, beyond noting that the principle page lists a Lean proof of F ⇒ C (`OneColumn.f_implies_c`).
- My script tests only section 6 of F-internal-C.md. Sections 2 to 5 there are checked by hand alone. I have no finite table large enough to run them on.
- F-internal-C.md sections 7 and 8 (the stronger bound with set theory) are outside this verdict.

## Findings

1. Place: F-C-separation.md, section 1, item 4.
   Grade: minor.
   Problem: the finite claim is quoted without the standing condition h ≥ 7 of F-internal-C.md, section 2. The proof uses that the shorter columns can be cut to height two.
   Repair: say "for h at least 7". The definition of an open condition allows this, since heights are arbitrarily large.
2. Place: F-C-separation.md, section 5, last step of the proof-code argument ("together with the numeral data").
   Grade: minor.
   Problem: only the names for 0, …, r are introduced at the outset. The numeral for the program in the halting assertion can be larger than r.
   Repair: say that its chain of named successors comes from the successor requests, and that this internally finite list is included in the common realization.
3. Place: F-C-separation.md, section 5, agreement of B_η with the interpreted formula.
   Grade: minor.
   Problem: for a term of arbitrary internal size, names for all subterm values are needed. The text says only "include their finite graph computations".
   Repair: one line of induction on the term, using totality of the named operations. Item 3 of the audit's part on proof codes says the same.
4. Place: F-C-separation.md, section 3, sentence "Every internally finite list of selected requirements has a common realization".
   Grade: minor.
   Problem: the reason appears only later, in section 5.
   Repair: say that the latest condition containing the list is open, and that the stages have a maximum by induction in PA.
5. Place: F-internal-C.md, section 6, "Cutting below t gives t ordinary levels".
   Grade: minor.
   Problem: the cut is at level t, so that t itself goes to the top. A second cut, just above t, is used two sentences later. The wording makes them easy to confuse.
   Repair: name the two cuts "at t" and "at t+1".
6. Place: F-internal-C.md, section 2, choice of the low marks; section 3, number of columns.
   Grade: minor.
   Problem: two low marks and up to three columns are never used. The text mentions spare columns but not spare low marks, so the reader looks for a use.
   Repair: say that they are spare.

None of these changes a step.

## Confidence

About 93 percent that the argument is correct as a paper proof.

What would lower it: a failure of (6) or of the companion rows in a concrete table, or a use in the decision lemma of retained data that does not move with JQ. I looked for both and found none.

What would raise it: a Lean proof of the finite claim of F-internal-C.md, sections 3 to 6. It is self-contained and is the newest part. After that, a Lean proof of the decision lemma.

## What the result depends on

- [F-linear-columns.md](../results/f/columns-and-reflection/F-linear-columns.md), sections 2 and 3: draft. Read here and found to hold.
- [F-internal-C.md](../results/f/columns-and-reflection/F-internal-C.md), sections 1 to 6: draft. Read here and found to hold.
- [F-two-copies-Mahlo.md](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), section 1, only the action and edge laws: draft. Those laws were read here and hold.
- [F-lower-bound-audit.md](../results/f/full-domain-triples/reports/F-lower-bound-audit.md), only its coding templates: draft.

It does not depend on the label interpretation, the graph comparisons or the forcing used by the stronger lower bounds for F.

No status was changed by this reader. The job that assigned the report leaves that to the summary of both reports.
