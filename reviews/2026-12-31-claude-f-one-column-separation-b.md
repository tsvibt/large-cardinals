# Report: The one-column principle C does not give F back

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/f/columns-and-reflection/F-C-separation.md` at commit 52d517c586dd. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA proves that C_(r+4) implies arithmetic Σ⁰₁ reflection for PA + C_r, for every r. Since F implies C_4 and C_0 implies C, PA proves that F implies reflection for PA + C. So if PA + C is consistent, it does not prove F.
verdict: holds as written

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

No other report on this claim was read. I saw that a report "a" exists, by its file name only. The principle is [F](../principles/f.md).

## The claim as I understood it

A *table* is a finite left-distributive table with identity e, ranked by "x ≤ y when the third iterate of the row of x sends y to e". Its classes are *levels*. A *row* acts on levels.

**C** asks, for every n ≥ 1, for a table with one list U_0 < … < U_n of ordinary levels and n successive moves. A move is a row P starting at U_0. It sends U_0 above everything built so far, and the square of P keeps all of that below the top. For each position i there is a second row that agrees with P before position i and sends P(U_(i−1)) at most to P(U_i).

**C_r** is C with extra marks for each move: r low marks, one common mark v, and r marks strictly between P(U_0) and P(U_1). Each increasing triple of a move's marks has one chosen row. That row obeys the bound of F, but only on the marks and on the values of the chosen rows at marks.

**R(T)** says that every halting assertion proved by T is true. It implies Con(T).

The argument has three parts, all meant inside PA.

1. **F gives every C_r.** One table with 5n+3+r+nr marks suffices.
2. **A finite claim.** In a table built from C_(r+4), a number is "present" at a time t when there is a chain of that many column edges below t. If 3p+5 is present, then the same table contains a witness of C_r(p). The code of a generated and cut copy of it is at most g(r,p,x), where g is primitive recursive and x is a number present two edges later.
3. **An interpretation.** A definable selection of names and numerical tests gives a structure with a satisfaction predicate, in which PA holds. Part 2 is put in as a static requirement, so C_r holds there too. A proof in PA + C_r of a halting assertion then gives a real halting computation.

The separation follows from Gödel's second incompleteness theorem. It is conditional on the consistency of PA + C. It does not say that C is weak, and it does not exclude that F follows from C together with a further axiom.

## What was read

- [F-C-separation.md](../results/f/columns-and-reflection/F-C-separation.md), whole.
- [F-internal-C.md](../results/f/columns-and-reflection/F-internal-C.md), sections 1 to 6 line by line. Sections 7 and 8 were read for context only and are **not** covered by the verdict.
- [F-linear-columns.md](../results/f/columns-and-reflection/F-linear-columns.md), sections 1 to 3 line by line.
- [The two-copies draft](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), section 1 (the table laws) line by line. Sections 2 to 5 were read but not checked.
- [The lower referee report](../results/f/full-domain-triples/reports/F-lower-bound-audit.md), parts L1 to L3 and the passage on uniform proof codes, as far as this argument uses them.
- [F-one-column.md](../results/f/columns-and-reflection/F-one-column.md) and [the Lean note on C](../lean/cardinals/ONE-COLUMN.md), to compare the statements of C. They agree.

## Checked

**The table laws.** Strict increase before the top, extensivity, transport (J▷P)J = JP on labels, and composition and transport of edges. I derived each again.

**F implies C_r** (linear columns, sections 2 and 3, and the end of section 1 of F-internal-C).
- The bounds E_i(a) < b_1, the identity D_i K = K E_i, and the value of K below b follow. So do the agreement of P_i with P through S_i, and both lines of (5).
- The first two outputs of a move are b_j and M_j, as the use in C_r needs.
- The count is 2H+3+3L, hence 5n+3 for H = L = n.
- The quantifiers match. F gives a row per quadruple, and C_r wants one row per triple. Taking the next mark as the fourth mark gives all later bounds at once.

**Preparation** (F-internal-C, section 2).
- All coordinates survive the last two moves, because they are at most w_(n−2).
- The chains B → O → T⁰ and U → B exist.
- Display (6) follows. I checked each use of test (2), including the one whose input is the value of another chosen row.
- (6) persists under actions fixing through B_h, because s and z lie below B_0.
- Inequality (5), one more unit of support per edge, holds.

**The new list and moves** (sections 3 and 4).
- A chain of 3p+5 edges has enough columns: 3p+2 are used. Its length may far exceed the height. Only heights 1 and 2 are used after copying.
- The order of D_p, …, D_1 is the right one for Z_i a_i < a_(i−1), and both parts of (7) follow.
- (8) and (9), M_i K = K E_i, the values P S_i, the bounds for the second rows, and the bound for the square of P follow.
- The windows [G B_0, G B_1] increase with the move, so the p moves can be done in order.
- The extra marks of the new C_r lie strictly between P S_0 and P S_1, and the common mark A_0 lies between S_p and every P S_0. Test (2) transports in both directions as stated.

**Charging to numerical support** (section 5).
- Every generator has a companion row starting at s, with the stated two values.
- The lift of a productive interval from the cut table to the original one is correct.
- The single action J serves all intervals, and R moves O to an available column between the images of the two endpoints. So each interval costs one unit and the count is at most x.

**The size bound** (section 6).
- The erasure identity, the bound 2^k−1 on surviving words, the generation lemma with its lexicographic induction, and the recursion for f all hold.
- The bound depends on r, p and x alone.

**The test calculus** (separation note, section 2). Persistence, enlarging the last coordinate, and passing an edge hold for every rank up to the height. A rank zero premise needs only X_0.

**The decision lemma** (section 3).
- The composite witness Q for T⁰ → T^(m+1) followed by the failing action J carries the full first m edges. The first k coordinates agree with the failing prefix, so the premises and the admitted tuple are the right ones.
- Openness of requirement (2) holds: q is a name, so 3p+5 is present at T⁰, and x is present at T².
- "A command is selected exactly when no named tuple satisfies its premises" follows in both directions.

**Induction** (section 4).
- The ranks are k for the rejection and k+1 for the successor command. Height h ≥ k+2 is enough for the shorter columns.
- The step from "A(i+1) is rejected at X" to "A(i) is rejected at Y" is correct, also for k = 1 and for N = 0.
- The descent runs over the actual number N of the realization and not over names, so nonstandard names do no harm.
- D keeps the original base B throughout. This matters, and the text says so.

**Arithmetic, C_r inside, and proof codes** (section 5).
- Agreement of bounded truth with the interpreted formulas follows by induction on codes.
- If the interpreted arithmetic rejected the search in (2), a named rejecting computation would be a real one in a common realization with the same r, p, q, x. That contradicts (2).
- The interpreted PA can then build the certificate itself, so C_r holds there for its own numbers, standard or not.
- The satisfaction predicate is one arithmetic formula, so one induction on proof lines covers all supplied proofs.

**The conclusion.** C_0 implies C by deleting marks. PA + C is recursively axiomatized and R(PA + C) implies Con(PA + C). Gödel's theorem applies. No base theory is changed on the way.

**Attempts to break it.**
- The step gives the theorem "C_4 implies Con(PA + C)". If PA also proved that C implies C_4, then PA + C would be inconsistent. So I looked for a way to get the four extra marks for free, and found none. The construction does use them: two more low marks (for s and S_0) and four more interior marks (b, c, m, d').
- A bound that depends on the ambient table would ruin part 3. The dependence on x alone is real. It comes from (11), not from a count of levels in the ambient table.

**By a small script of my own**, on the classical Laver tables with 3 ≤ n ≤ 8, restricted to labels whose third iterate kills them.
- The ranking is the 2-adic valuation.
- The erasure identity holds in all cases (about 75,000 instances).
- For 60 random sets of at most three generators per table, surviving words are no longer than 2^k−1, and they reach every ordinary element of the generated subtable.
- Inequality (5) was met only in ten instances of height 1. Columns of height 2 with an edge do not occur in these tables up to n = 9. So the script gives **no** evidence about the test calculus or about sections 3 to 5. Those were checked by hand only.

## Not checked

- Sections 7 and 8 of F-internal-C: the stronger theories with sets, forcing and the iteration of reflection. The separation does not use them.
- Hu's preprint was not opened. The separation note credits it, but rewrites the numerical part. I found no step here that needs a theorem of Hu beyond what the note or the table laws prove.
- The Lean proof of "F implies C" was not read and no build was run.
- A full formal derivation in PA was not written. I checked that each object is finite, and that each predicate used in an induction is arithmetic of fixed complexity.
- Gödel's second theorem was used from memory in its standard form.

## Findings

Errors: 0. Gaps: 0. Minor points: 6. None of them affects a step.

1. Place: F-C-separation, section 1, item 1, and section 3.
   Problem: minor. The actions are called a monoid without saying whether its members are maps on levels or maps on labels. The retained action J_0 is transported through the labels of its word, so each action needs a chosen word.
   Repair: say, as in section 1 of the two-copies draft, that one word is kept for each map. (6) holds for any choice, because only its images at named levels are used.
2. Place: F-C-separation, section 1, opening.
   Problem: minor. "Arbitrarily high and long" leaves the count to the reader. With C_(r+4)(n) the height is n and the chain from T⁰ has n−3 edges.
   Repair: state it.
3. Place: F-C-separation, section 4, display (3) and "height h ≥ k+2".
   Problem: minor. The rank k+1 of the third test is not stated, and the bound on h rests on it. In the first use of (3) it is also left unsaid that "i+1 is admitted" follows from i+1 ≤ N.
   Repair: one clause each.
4. Place: F-C-separation, section 5, "If the arithmetic rejected the bounded search in (2)".
   Problem: minor. The interpretation must first give g(r,p,x) a value. It does, since PA proves g total and PA is already verified there.
   Repair: say so.
5. Place: F-internal-C, section 6, "Bounding k".
   Problem: minor. The recursion uses without saying it that f(m,d) ≥ d and that the sum grows with t. It also uses that some generators may become e after the cut.
   Repair: one sentence.
6. Place: F-C-separation, section 5, the two paragraphs on the uniform formalization.
   Problem: minor. They are short, and a reader who wants the coding must go to the lower referee report. For numbers alone the templates there are more than enough.
   Repair: point to the exact passage, "L3 continued", steps 1, 2, 3 and 6.

For the orchestrator, not a finding about the proof: the principle page of F does not list this separation, and the Lean note on C says that it is open whether PA proves "C implies F". Under the consistency of PA + C this argument answers that question negatively.

## What the result depends on

- The table laws, section 1 of the two-copies draft. That file is a draft. I checked the laws used here directly.
- F implies C_4, by sections 1 to 3 of F-linear-columns and the end of section 1 of F-internal-C. Both are drafts. I checked the parts used.
- The finite claim, sections 2 to 6 of F-internal-C. A draft. I checked it.
- It does not depend on the label interpretation, graph records, forcing, or any large cardinal.

The status was not changed here, because this job may not do so. As far as this reading goes, the claims (1), "F implies R(PA + C)" and the conditional separation could carry "checked by a second reader". Sections 7 and 8 of F-internal-C could not.

## Confidence

About 93% that the claim is correct as stated. About 90% that no step needs more than a sentence of repair.

What would change it:
- a pattern of marks for which a chosen row's value is used in test (2) although that row is not in the list of the same move;
- an interval in the cut table whose companion row fails to start at s;
- a realization in which a retained datum (O, J_0 or a) is lost under the action JQ of the decision lemma.

I looked for each of these and did not find one. A machine check of sections 3 to 6 of F-internal-C would be the most useful next step.
