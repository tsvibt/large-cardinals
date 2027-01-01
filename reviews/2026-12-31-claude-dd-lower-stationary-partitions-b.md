# Report: A large-cardinal lower bound for delayed deletion

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md` at commit 281dfd22b6dc. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), one of two separate readers from the same vendor
other vendor: yes
claim: PA proves that DD implies uniform arithmetic Σ₁ reflection for T, where T is ZFC with, for each n ≥ 2, the axiom that arbitrarily large κ satisfy the stationary partition property for increasing n-tuples. This is the displayed formula of §1 of the file.
verdict: holds as written

**The verdict is conditional.** It assumes the cited sections of Boyang Hu's preprint *Classical Laver tables and the Wholeness Axiom*, version 1. That preprint is not in this repository. I did not open it, and it is not peer reviewed as far as this repository says. A large part of the proof lives there (list under "Not checked"). What I can vouch for is that the changes made in this file follow from those sections as the file describes them. The verdict covers the claim above. It does not cover the growth statement of §9 as a separate claim. No status was changed with this report.

## The claim as I understood it

A mask of width s is read as the map that lists its 1s in increasing order, with s for "none left". A board is a finite set of such maps in which every J, K have an answer D with DJ = JK, and D starts moving exactly at J(d(K)), where d(K) is the first position that K moves. DD says: for every k some finite board has a map K that moves 0 and has K^k(0) < s. Nothing is said about how different answers fit together.

The claim says that this is enough to make every T-proof of a sentence "there are numbers y with θ(y)", θ bounded, a proof of a true sentence. The whole argument is meant to run in PA, for all proof codes at once. The cardinal may change with n. No single cardinal for all n is claimed.

The route:

1. A long orbit of 0 gives long "trials": chains of columns of positions, one map P that pushes each column to the next, and two cells c < Pc (§2).
2. Finite labels with two readings, R⁺ and R⁻, act as names for sets. For each formula a new kind of record gives a label that codes the formula on all labels below a given cell. The record stores a prefix of a column and the parameters, and no map (§§4, 5). Hu's record stored more, and needed different answers to agree.
3. A complete choice of facts that are realized on arbitrarily long trials gives an arithmetically defined structure with an elementary self-map h. Its segments give models N₀, N₁, N₂ of ZF, where both inclusion and h are elementary from each to the next, and N₀ is the rank V_κ of N₁ (§6).
4. In the constructible parts L₁, L₂ the test "κ ∈ j(A)" gives a stationary homogeneous set for every coloring, by PA induction on the arity. Existence of such a κ is then pulled back to L₀ (§7).
5. A T-proof is evaluated line by line in L₀. A witness found there is read off as an actual number in one finite realization (§8).

## What I read

- The file, §§1 to 8 line by line, and §§9 and 10 more quickly.
- `results/delayed-deletion/lower-bound/check-deletion-trials.py`, read and run.
- `principles/dd.md`, `definitions/stationary-partitions.md`, and §§1 and 2 of `results/delayed-deletion/statement/delayed-deletion.md`, for the statement.
- `results/delayed-deletion/commuting-squares/finite-squares.md`, §§3 to 6. It is an earlier draft with nearly the same record construction. I used it only to see what the interfaces from Hu are meant to say. The proof read here does not depend on it.

## Checked

**§2, maps and trials.** Closure under composition is correct on both sides, with the order of the two answers as stated. The two edge facts hold: images of edges under a map of the board are edges, and edges compose. The chain of inequalities for composition needs T_r < V_(r-1), which T_H < V_0 supplies. The set M of maps that fix B is closed under answers, and eligibility passes along edges (the sixth inequality uses height at least 6). In the production of trials I recomputed the following: R_j fixes everything below α_j and shifts the later orbit points; the recurrence for u_j makes the image of (LB)_(r-1) equal to (LB)_r; d(P) = (C₁)_0; c and d have the right order; the indices 4+2e and 5+2e are right; both cells are eligible at C₃. The condition H ≥ ℓ matters, because it makes long trials also high ones, which commands of large rank need.

**§3, the interfaces.** I re-derived these for actual maps in place of rows: the compression rule with its one extra edge; the comparison JX ⪯ X when J fixes the cell of X, in all later slots, for any choice of answer; the complementarity of the guarded signs B⁺, B⁻; and the closure of B^σ(u) with KB^σ(w) when u ⪯ v ⪰ w. None of them uses a relation between two different answers.

**§4, the record.** The reading (3) to (4) depends only on the query and has rank two. It grows with the input, it persists when the last bound grows, and it is carried by maps. For L that fixes positions below a_c, a witness W for Lλ gives the witness WL for λ with literally the same column and parameters. The bit argument, steps 1 to 5, holds, with the remark in finding 1. The ranks of D₁ and D₂ fit into the six positions of a cell.

**§5, the comparison.** This is the new step, and I spent the most time here.

- *First closure.* JW acts on the whole segment through T^m, since W(T^m_H) < W(F₀) ≤ W(F₁) ≤ F₂ and J(F₂) < s. The two descriptions of the parameters at JW(T₀) agree by the slot law. The comparison JWu ⪯ Ju ⪯ v₁ ⪰ v₂ is taken at one and the same time, and its middle term needs no qualification.
- *Second closure.* IT_i = QWO_i for i ≤ b. At i = 0, 1 this is also QT_i = DT_i. So the three low qualifications are tests at the same two positions. The parameters at the image are those of QW, because IQ = QW. Q is allowed in (4), because QT₂ ≤ T_(b+1) < s. The pair (ū, Iu) then contradicts (4).
- *Consequences.* I wrote out the four conflicts: two rejected readings, two opposite readings, and a reading against the opposite formula sign for each sign. Each follows from the two closures, with one more edge for each compression.

A record carries one source only, so the question "which of two lifts of the shift acts on a label that arrives later?" does not come up.

**§6, where the file argues for itself.** One answer P′ to (J, P) carries the chain, the cells and all old pairings of a realization. Pairings survive a move to a later column. A new record request uses the current column as its source. The elementarity of h, the fixing of labels below c, and comprehension for arguments named later all follow from §5 and the sign rules. The step that replaces the last use of H(6.1) is right: a label s below c₀ is fixed by h, so the existence of a code can be proved one level up, with moved parameters, and then pulled back. The universally closed statement then moves to the other levels. The equality Y_i = V_(κ_i) follows from transitivity, closure under old subsets, and elementary inclusion.

**§7, the partition property.** Every step holds.

- A member of L₂ of rank below κ₁ lies in N₁ and is constructible there, by elementary inclusion.
- κ is regular and uncountable in L₁. Large sets meet every club of L₁.
- In the induction step only the one section g(t) = j(f)(t⌢κ) has to return to L₁. The condition for κ ∈ j(B) is exactly that g is constant on [H]^n, since j(H) ∩ κ = H.
- The induction speaks about colorings and homogeneous sets in L₁ and about j on codes. The set of all large sets is never used as an object of L₁.
- Reflection to L₀ uses only elementary inclusion, also for the stronger form with closed unbounded classes.

**§8, uniformity.** The satisfaction relations are arithmetic, so the induction on the arity and the induction on proof lines are instances of PA induction. They cover arities and axiom codes that are not standard. The final step gives real numbers as witnesses, since finitely many selected facts have a common finite realization.

**Base theory and quantifiers.** I looked for a place where "for each n" becomes "one κ for all n", where elementarity of j is used for a formula that mentions j, or where a model of T is taken to be well-founded from outside. I found none.

## Not checked

Taken on trust from Hu's preprint, as this file describes it:

- H(5.2) to H(6.5): the full list of label laws, the finite enumeration of labels, the syntax recursion for the signs, and the uniform bound on the number of edges for each formula. I checked the parts named above, from the description in §3.
- H§7.2 and H Proposition 7.3: the exact form of the two exclusion conditions.
- H§8.1, H(8.2), H Lemmas 8.1 and 8.2: the arithmetic selection of facts, the truth equations, and the behavior of the bottom numbers, including which numbers a trial contains.
- H§§9.1, 9.2 and the last paragraph of H§9.3: well-founded representatives, the quotient by coded bisimulation, the remaining ZF axioms, and the identification of the bottom numbers with ω.

I could not compare the file's quotations of Hu with the preprint. A misquoted interface would not have been noticed here.

Also taken on trust: that the constructible universe of a model of ZF satisfies ZFC, uniformly in axiom codes; and that the pair case of the partition property is ineffability, which the claim does not need. The slides by Friedman and the page by Taranovsky were not opened. The proof uses neither as a premise. §9 was read for its arithmetic only, and I found no error there.

## What I verified independently

- **Orbit arithmetic**, with a script of my own that applies the shifts one at a time, for H = 6 and 7: the first column, every edge witness from B to C₁, and the witness Q for eligibility, including the exact difference of one in its last bound. All agree with §2.
- **The repository's script** `check-deletion-trials.py`: 320 cases pass, as §10 says. It tests indices only.
- **Real boards.** I built the boards that come from classical Laver tables at widths 4, 5, 6, 8 and 9 (14, 26, 42, 94 and 141 maps). Every tested pair has an answer: all pairs at widths 4 to 6, and 3,000 random pairs at widths 8 and 9. The sampled composites lie in the board. All 41 tested images of edges between columns of two positions were edges again.
- **Limit of these tests.** Such boards are too small for columns of height 2 or more, or for a chain of two edges. So no computation here tests the composition of edges or §5. Those steps I checked by hand only.

## Findings

Errors: 0. Gaps: 0. Minor: 4.

1. Place: §4, "Bits and admission", step 4. Grade: minor.
   Problem: the step says that storing S₁ contradicts the record's low qualification. Storing S₁ uses step 2, and the contradiction with S₂ uses step 3. Both steps need the record's own cell to be eligible, E_c(T). The text names only the inputs as fully qualified.
   Repair: say that the record is fully qualified too. §3 speaks of "fully qualified arguments", which seems to include it.
2. Place: §4, "Bits and admission", steps 1 and 4, with the enumeration described in §3. Grade: minor.
   Problem: a record at time v is defined from parameters that may lie in higher cells at the same time v. Its stored bits use lower labels at the earlier time WA^c_0. Read as a recursion along the enumeration (later times first, lower cells first), this looks circular.
   Repair: say that the whole finite domain of labels is built first, with no mention of records. The descending induction then shows only that each proposed record is a member of it.
3. Place: §6, "Names and pairings", "Under action by J take one transport P′". Grade: minor.
   Problem: the text says that the chain is preserved. J can send later columns to s, so only the part of the chain that stays visible is preserved.
   Repair: say "the visible initial part". The compression argument uses only such a part, with its length fixed beforehand.
4. Place: the whole file. Grade: minor.
   Problem: several letters have two or more meanings. K is the starter and also the rejection operator. R_j are maps and R^± are readings. B is the base column, a guarded sign, a segment B_i, and a set in §7. D is an answer, a formula sign, and one of the tests D₁, D₂. Each use can be recovered from its context, but §5 is hard to read for this reason.
   Repair: rename.

## What the result depends on

- No other result of this repository is used as a premise.
- Hu's preprint, version 1, §§5 to 9, outside this repository. If one of those sections fails, this proof fails with it, unless the failing part is one that the file replaces.

## Confidence and what would change it

- That §§2, 4, 5 and 7 and the new parts of §6 follow from the interfaces as described: about 90%.
- That the claim is proved outright, with Hu's sections included: about 75%. This is lower because I have not seen those sections, and because the passage to PA is described and not written out.

These would change the verdict: a law for labels in Hu's §§5 and 6 that the new records do not satisfy and that §3 does not mention; a use in Hu's §§8 or 9 of the stronger form of comprehension, other than the places that the file replaces; or a step in Hu's enumeration that needs a fixed product of rows and not just some answer. The most useful next check is a reader who puts Hu's §§5 to 9 beside §§3 to 6 of this file.
