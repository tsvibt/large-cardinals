# Report: The fourth mark and a singular limit of measurables

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/woodin/partial-swaps/singular.md` at commit c18ea3377fb6. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), one of two separate readers of this claim; the other reader's report was not seen
other vendor: yes
claim: (1) ZFC with an infinite increasing sequence of measurable cardinals proves the full question A Family of Arrows (the third-mark version, $A_3$). (2) Over PA, the fourth-mark version $A_4$ is equivalent to $R(T_*)$, where $T_*$ is ZFC with, for each d ≥ 1, an axiom giving an increasing sequence of measurable cardinals of order type ω·d.
verdict: holds as written

Counts: 0 errors, 0 gaps, 5 minor points. The verdict takes one published theorem of Martin on trust. Its statement was looked up, its proof was not checked.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## The claim as I understood it

Fix k ≥ 4. Points are pairs of a row (2n bits) and a column (a subset of [n] that meets [k]). A diagram is a partial function with k entries that sends a point to a point of the same row. The family is so rich that, inside every 2^n rows, it contains a partition of all total functions on those rows into k-entry pieces. The question asks for one n, depending on k alone, such that every such family has a member and a pair k ≤ a < h ≤ n with three properties. Each end, cut to level h, is a cut start of the family. Each arrow stops or advances. The m-th smallest member of each advancing end has the parity of the first difference between its row and any other advancing row. $A_3$ has m = 3 and $A_4$ has m = 4.

Part 1 is a theorem of one set theory, for all k at once. Part 2 is an equivalence of two arithmetic sentences, proved in PA. In it k, d and the codes of proofs may be nonstandard. $R(T_*)$ says that a machine halts whenever $T_*$ proves that it halts. $T_*$ does not itself say "for all d". Each proof uses finitely many of the axioms.

## What was read

- In full: `singular.md`, `principles/arrows.md`, `results/measurable/arrows/Arrows.md`, `results/measurable/arrows/Stopping.md`.
- In full as text, and checked where `singular.md` uses it: `results/measurable/grid-and-path-windows/One-board-leftmost-paths.md` (§§3 to 6) and `results/measurable/grid-and-path-windows/Grid-measurable-reflection.md` (§§3 to 7).
- In part: `results/measurable/arrows/Maxima.md` (the extremal family, the forward proof, part of the reverse proof).
- Looked up: Martin, *Determinacy of Infinitely Long Games*, the definition of the difference hierarchy and Theorem 5.2.32, statement and opening of the proof.
- No earlier report on the arrows or on Leftmost Paths was read.

## Checked

### Upper bound (§2), for both versions

1. **Limit relation.** Once the projections of the start sets stabilize, they form a tree without dead ends. Its branches are E. So limits of starts lie in E, and each point of E is a limit of starts. All columns in E meet [k].
2. **Selection.** The greedy choice of next marks gives an infinite set in the closed fiber. It is the largest infinite one. So a column T above it in the fiber is finite, and only then is the answer T itself.
3. **Ownership.** If A has the strategy, compatible rows first differ at B's turns, which are the even positions. So A must own even marks. This agrees with the text. Giving the case "no infinite column" to B does no harm, because then every answer stops.
4. **Priorities.** With first mark at most k, the headers have order type ω³·k for four marks and ω²·k for three. Each run of the last mark starts at an even ordinal, so one dummy test corrects its parity. The endpoint ω³·k is even, and ω³·k + 1 is odd. Both payoffs are therefore in the class (ω²·(ω·k) + 1)–Π¹₁ in Martin's convention, where an odd first failure wins and the full length counts as a failure.
5. **Martin's Theorem 5.2.32.** It assumes that α is a countable ordinal and that the class of measurable cardinals above the size of the tree has order type at least α. It gives determinacy when the payoff and its complement both lie in (ω²·α + 1)–Π¹₁. Here the tree is countable, and α is ω·k for $A_4$ and k for $A_3$. Both payoffs are supplied. The hypotheses are met.
6. **The search.** The guaranteed members have disjoint sets of completions, each of measure |Y|^(-k), so they partition. Each pass adds a known entry to every survivor. Hence k² queries are enough, and a survivor always exists.
7. **The answers.** I checked conditions 1 to 3 separately for stopped and advancing answers. This includes a finite row that is used twice, and two different finite rows with the same limit. The order of choices is right: all queries, then a, then h, then a large dimension. Restricting to the realized diagram keeps all three conditions.
8. **Uniformity.** The argument is one ZFC proof with k a variable. So an infinite sequence of measurable cardinals proves $A_3$ for all k together, which is part 1. Given k, PA builds a $T_*$ proof from the axiom with d = k. Applying $R(T_*)$ gives $A_4$, also at nonstandard k.
9. **The two controls** at the end of §2 are right, and so is the local example in §1.

### Lower bound, finite part (§3)

10. The start set is legal for k > d + 3. The refinement uses at most 2v + 2 ≤ k entries. The refined pieces still partition, so there are exactly |Y|^k of them.
11. A start at B cannot stop, since h > a ≥ k > e. So a triple of rows with both parities is impossible. In a homogeneous block, the two prescribed rows force the right parity on every advancing end. All starts of the union lie in E₀. The contradiction by restriction is correct.
12. A homogeneous block of 2^n rows is exactly the set of plays that follow one strategy, for A when the parity is even.
13. The query {1, 2, H} beats every advancing end, so it stops, and the least good level rises above H. Each older advancing end then has more than H marks.

### Lower bound, the cut (§4)

14. The coding of (g, r, i, j) keeps the order, gives the fourth mark the parity of j, and puts every code above B. B has an odd fourth mark.
15. Neither side can commit to testing the other. I went through all four cases (clock or tree, committed A or B). In each one the committed side has at most one sustained kind of column, and the other side's columns beat it.
16. The clock gives exponential closure. The message and the answer fit below H. The two rows for z−1 and z force z−1 into two disjoint intervals.
17. The tree test returns the least branch. The coding condition on competing branches, stated before arithmetic comprehension is available, is met by the competitors actually used: a finite prefix of the returned path, one correction and a tail of defaults. This gives arithmetic comprehension and then Π¹₁ comprehension.
18. In the main game the advancing header is the first successful test, so the committed side wins it in the cut.

### Lower bound, the countable family of blocks (§§5 and 6)

19. **Order of quantifiers.** Before coordinate (q, i, l) there can be infinitely many blocks. Their opposing orders need one common bound strictly below the current endpoint. They have one, because block q starts above the supremum of everything earlier plus ω. This also covers the blocks that have no immediate predecessor, and the last block.
20. **Good endpoints.** The bound B(X) is strict. A block of ω steps closes off. The segment of type θ + 1 exists. The recursion along (d × ω) + 1 always calls strictly earlier pieces. It is total by arithmetic transfinite induction and well-founded by Π¹₁ transfinite induction, both of which the base theory has. The index order is provably well-founded also for nonstandard d.
21. **Selecting the block after the play.** This is the new step compared with the one-board proof. The predicate U, the model, badness and the choice of the least bad block depend only on the tails of the sequences. So changing the first terms of the selected block cannot change which block or function is selected. Both cases of the opening bit then refute a winning strategy for I. Against a winning strategy for II, cutting off an initial segment and choosing the bit works.
22. **The last test is analytic.** One real can hold all comparisons, all suprema, the levels and the satisfaction tables. On legal inputs the certificates are unique up to recoding. On illegal inputs an earlier test has already decided.
23. **The model.** I repeated the arguments for elementary levels, Separation, Replacement, Power Set and κ-completeness with the binary predicate U(q, x). They go through. In particular κ_q is the least ordinal ξ with U(q, ξ). So Replacement for the expanded language puts the whole sequence of type ω·d in the model. The draft is right that this step is needed.
24. **Soundness.** Satisfaction covers every formula code of the cut. The axioms with index at most d hold by restricting one sequence. The proof and the machine lie in the cut because k is above them. The halting computation found in the cut is a real one.

### Small computations

A script of my own checked the following, with no failure:

- the order, the parity and the comparison with B for 4950 header codes (d from 1 to 6);
- the order of child codes in the tree test, to depth 4 with labels up to 4;
- for n = 2, all sets of four rows: the homogeneous ones number 8 (even) and 64 (odd), which are the numbers of strategies for A and for B, and all 1748 mixed ones contain the needed triple;
- the first differences in the local example;
- the parity correction by one dummy test.

These test single steps. They do not test the principle.

## Not checked

- The proof of Martin's Theorem 5.2.32.
- The remark about LT in §1, and the historical and priority remarks in §1 and in the last section. The claim does not use them.
- The last bullet, on the m-th mark for larger m, beyond its count of priorities, which is right for m ≥ 3.
- Nothing is checked in Lean.

## Findings

No error and no gap. All five points are minor.

1. Place: §5, first paragraph, "Add a last block * at g=d+1,r=0", and the later placement of the final test at g = d+2, r = i = j = 0.
   Problem: the remaining entries with g = d+1, r > 0 and with g = d+2 are not mentioned. They must allow only the empty path. Otherwise the game is not specified.
   Repair: one sentence.
2. Place: §5, "At each new block start with the tagged sum of the earlier constructions plus ω+1".
   Problem: this clause is what gives the common strict bound across infinitely many earlier blocks. The text uses it two paragraphs later ("all earlier blocks together have a common bound") without pointing back. A reader who checks only the finite-block proof will miss the new point.
   Repair: say there that earlier row suprema lie below the start of block q, also when q has no immediate predecessor.
3. Place: §5, "All selections survive finite prefix changes in one sequence".
   Problem: what is used is stronger in wording. The selected block must also stay the same when its own sequence changes, and the other sequences must be realizable again although the strategy's replies change. Both are true, by points 19 and 21 above, but the second is not said.
   Repair: add that replies in later blocks stay below the same endpoints.
4. Place: §1, the sentence on $A_4$ ⇒ LT.
   Problem: it relies on "the project's quoted Hu equivalence" with no link, so a reader cannot check it. It is a side remark.
   Repair: give the link and the exact statement used.
5. Place: §4, "Repeat every request arbitrarily late".
   Problem: this is a leftover from the game version. Here an answer, once given, is fixed and is tested at all later good levels, so repeating a query adds nothing. Harmless.
   Repair: delete it.

## What the result depends on

- Martin, Theorem 5.2.32 (published). Only the upper bounds use it.
- `results/measurable/grid-and-path-windows/Grid-measurable-reflection.md`, §§3 to 7: draft. Used for the boundedness lemma, the names, the auxiliary structure and the axioms of ZFC in the model. I read these sections as parts of this argument and found no problem in the passages used.
- `results/measurable/grid-and-path-windows/One-board-leftmost-paths.md`, §§3 to 6: three bounds in it are checked by a second reader, for each fixed d. The new proof restates what it needs and does not use those bounds as black boxes.
- `results/measurable/arrows/Stopping.md`: draft. `singular.md` repeats the finite reversal in its own setting, so nothing is taken from there unread.
- Part 1 depends only on §2 and on Martin's theorem. It does not use the lower-bound files.

## Confidence

Part 1 and the upper half of part 2: about 97 percent. The lower half of part 2: about 85 percent. It is a long argument written in a very short style, and I am one reader. Three things would change my mind: a play in which an output of the strategy in block q is not bounded below the current endpoint; a use of the enumeration of the sequences hidden in the model or in the auxiliary structure; or a step in §4 that needs more induction than the cut has before arithmetic comprehension is proved. I looked for each of these and did not find one.

This report changes no status. The job that ordered it combines the two reports first.
