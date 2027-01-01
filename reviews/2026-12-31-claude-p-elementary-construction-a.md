# Report: The huge-cardinal triple principle has a primitive recursive construction

Written by Claude (claude-opus-5-6) on 2026-12-31 from [the construction](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md), [endpoints](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/endpoints.md) and [lift](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/lift.md) at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), first of two readers of this claim, working without contact with the other
other vendor: yes
claim: P is provable by finite induction with a primitive recursive construction, and the least number w(k) of ordinary levels for k marks satisfies w(2) = 2 and w(k+1) = 1 + 2^(w(k)-1).
verdict: holds as written

Findings: 0 errors, 0 gaps, 6 minor points. The verdict does not cover §5 of the construction (an optional size reduction), which I did not check.

## The claim in my words

A table is a finite set with one operation and an element e. It satisfies e\*x = x, x\*e = e and x\*(y\*z) = (x\*y)\*(x\*z). The relation "x\*(x\*(x\*y)) = e" must be a total preorder. Its classes other than that of e are the ordinary levels. For k levels to be marked, every three marks p < q < r must be the levels of x, x\*x, x\*(x\*x) for some x.

The claim has three parts.

1. For every k there is such a table with k marks, and a primitive recursive function produces it.
2. With k marks there are never fewer than w(k) ordinary levels, and the constructed table has exactly w(k).
3. The whole proof goes through in primitive recursive arithmetic, so P has no large cardinal strength.

One round takes a finished table B with last level N and marks M. It builds stages A_0, ..., A_N, where A_i has last level 2^i. The new marks are 0 and all 2^a with a in M.

## Checked

I followed every step of `lift.md` and `endpoints.md`, §§1 to 4 and §6 of the construction, and the parts of older notes that the proof uses. Main points:

- **Laws of levels** ([first note, §3](../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md)). I rederived from the three laws and the preorder alone that each row fixes lower levels and is strictly increasing until it saturates. Hence rows transport triples, and consecutive triples give all triples.
- **Composition of labels** ([note 4, §4](../results/huge/overlapping-triples/2026-12-26-huge-elementary-4/README.md)). Termination and the one overlap of reductions are right.
- **One doubling and the map Δh** ([note 5, §§2 to 4](../results/huge/overlapping-triples/2026-12-26-huge-elementary-5/README.md)). I checked the identifications, the projection, distributivity for each type of left factor, and the levels.
- **Extra rows** ([generator argument, §§1 to 6](../results/huge/overlapping-triples/2026-12-26-huge-elementary-7/generators.md)). The danger is circularity, since products are used before the current stage is known to be distributive. The order is sound. Only products whose left factor is a "clean" core label are used before equations (6). Full projection comes next, then (7) and (8), then full distributivity.
- **Lift, §§1 to 3.** The sets B_k are nested. The maps x̄ are well defined, and this is exactly where property (B) is needed. Tightness survives projection and transport. The bounds t-1 ≤ j < i hold, so each induction goes to an earlier stage.
- **Lift, §§4 and 5.** The three exceptional tags, and equations (5) to (10), hold for both values of the endpoint flag and in the boundary cases j = t-1, j = i-1 and t = 0.
- **Lift, §6.** Equation (12) uses only the core formula (3), equation (6) and the same statement at target m < i. It does not use distributivity at stage i.
- **Lift, §7.** Both factorizations in (15) are right. I checked that the source of P_w f is u, that u ≤ w, and that z is tight, also when f and g have equal level. The final chain uses the full projection law, which is already available there.
- **Endpoints, §§2 to 5.** I checked uniqueness of cuts and of jumps to the last level, both inclusions in (A) for every type of label, formula (2), and (B) for upper rows, lower rows and the rows Y. I checked separately the case where the map H_f clips its endpoint. The base table satisfies all of it.
- **The marks.** The round sends M to {0} together with all 2^a, and the last mark stays on the last level. The width goes from N+1 to 2^N+1.
- **Minimality, §4.** The distance bound and the doubling of chains are right for an arbitrary table, not only for the constructed ones. They give at least 1 + T_(k-2) levels for k ≥ 3, where T_0 = 1 and T_(n+1) = 2^(T_n). For k = 2, two marks need two levels and the base table has two. This is the stated recursion.
- **Strength, §6.** The label count (s+n+4)m and the bound F(n) are right. All searches are bounded. The assertions in the induction are bounded tests on explicitly computed tables, so induction on primitive recursive predicates suffices. See minor point 5.

**Small cases, with my own program.** I wrote a separate implementation from formulas (1) to (4) of the lift. I did not run the source's scripts. I ran three rounds, from the four-label table to marks 0, 1, 2, 4, 16.

| stage reached | labels | distributivity | uniqueness and (A) | (B) |
|---|---:|---|---|---|
| A_1 | 9 | all triples | all labels | all rows |
| A_2 | 42 | all triples | all labels | all rows |
| A_3, third round | 376 | all triples | all labels | all rows |
| A_4, third round | 6,859 | 300,000 random triples | all labels | all 238 rows that reach the last level |

- The preorder test passed on all pairs at 9 and 42 labels, and on random pairs at 376 and 6,859 labels.
- Equations (1), (2), (6) and (12) passed for all tight rows at stages up to 3. The homomorphism law for the maps H_x passed there too, on all pairs of small sources and on random pairs of larger ones.
- All 10 triples on the five marks occur in the last table, which has 17 ordinary levels.
- The sizes 9, 42 and 6,859 agree with those reported by the source.

These runs do not prove the general step. They would probably have exposed a wrong formula or a missed identification.

## Not checked

- §5 of the construction (keeping only the required records). The text says that it may be omitted, and the claim does not need it.
- The source's scripts and its six-mark certificate. I read `uniform.py` and the earlier `check.py` but ran neither, so the six-mark run is taken on trust. The proof does not rest on it.
- The other sections of the older notes, and the notes they link to, except that I read the tail construction in note 2. The steps needed here are restated in note 5, and I checked them there.
- No formal derivation in primitive recursive arithmetic was written out, by the source or by me.
- No published theorem is used in the construction or in the minimality proof. The remark on Con(PA) uses Gödel's second incompleteness theorem, which I know and did not look up.

## Findings

All are minor: wording, or a line the reader has to supply. None affects the result.

1. Place: lift, §4, first bullet (top cut tag).
   Problem: the reason given, "since x̄ transports the top cut", covers the case where the endpoint is kept. If the endpoint dies, the multiplier is e, and one needs x̄(U_N g) = x̄(g).
   Repair: add that x̄ sends K_N to e in that case, so x̄(K_N\*g) = e\*x̄(g).
2. Place: lift, §§3 to 5, against the generator argument, §§4 and 5.
   Problem: the generator argument is written for a finite list of records that passed a program's checks. The lift proves those checks in general, but never lists which equation replaces which check. The record's multiplier m is not named as R_j(P_j x).
   Repair: a short table of correspondences.
3. Place: endpoints, §3, the paragraph on X_p and Y.
   Problem: the sentence on coinciding exceptional tags is very compressed. What is needed is that u∘p and K_v∘p are never the bottom jump, whatever p is. Then equality of labels gives equality of tags.
   Repair: say this directly. It follows from formula (2) and its version for cuts.
4. Place: endpoints, §5, last paragraph.
   Problem: to conclude (3) one must know that the value computed on W\*Y depends only on that label, not on the chosen g and a. The text checks the exceptional tags and leaves the ordinary ones unsaid.
   Repair: add that for an ordinary proper tag the label determines both the virtual index and the tag.
5. Place: construction, §6.
   Problem: this is a sketch of a formalization, although a sound one. The word "proof" in its last paragraph could be read as more.
   Repair: call it a proof outline for the formalization. The primitive recursive construction itself is fully argued.
6. Place: construction, §3, item 1, and endpoints, §1.
   Problem: the lift and the endpoint lemma refer to each other. The text gives the order, but spread over two files.
   Repair: state it once. The endpoint properties of B give the lift of all stages from B. The endpoint properties of those stages are then proved by induction from A_0, and A_N is the next B.

## Confidence

About 96 percent that parts 1 and 2 are true and that this proof establishes them, apart from details like those above. About 94 percent for the statement on primitive recursive arithmetic.

What would change it: a failing product or a failing instance of (B) in a table built by these rules, or a pair of labels identified by a route that the case lists in endpoints §§3 to 5 omit. The likeliest place for an overlooked case is the comparison of outputs that fall into the lower copies (endpoints, §4). I checked it by hand, and by program up to 6,859 labels.

## What the result depends on

All are drafts in this repository. This report covers only the sections named above.

- [First note on P, §3](../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md): the laws of levels.
- [Note 4, §4](../results/huge/overlapping-triples/2026-12-26-huge-elementary-4/README.md): composition of labels.
- [Note 5, §§2 to 4](../results/huge/overlapping-triples/2026-12-26-huge-elementary-5/README.md): one doubling.
- [Note 7, generator argument, §§1 to 6](../results/huge/overlapping-triples/2026-12-26-huge-elementary-7/generators.md): the extra rows.
- [Lower-bound note 6, §1](../results/huge/overlapping-triples/2026-12-26-huge-lower-6/overlap.md): the same counting argument. The construction's §4 is complete without it.

I changed no status. That step is left to the job that collects the reports.
