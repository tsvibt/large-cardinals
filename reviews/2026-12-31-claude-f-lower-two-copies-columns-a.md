# Report: Two copies of a chain, part 1 (from the tables of F to columns, records and arithmetic)

Written by Claude (claude-opus-5-6) on 2026-12-31 from [F-two-copies-Mahlo.md](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md) and [F-lower-bound-audit.md](../results/f/full-domain-triples/reports/F-lower-bound-audit.md) at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated), for both files
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: F yields, by finite combinatorics, arbitrarily high and long chains of columns with two nested copies, and a system of finite records on them. If a false halting assertion were provable, these would give an arithmetically defined structure with full comprehension and induction, whose numbers cannot satisfy that assertion.
verdict: holds as written

The verdict covers sections 1 to 4 of the first file, the construction in its section 6A, and the revisions, L1 and L2 of the second file. The two files are read together, and with sections 5 to 8 of [Hu's preprint](https://hexagonmath.org/pdf/2612.03816v1), which the argument uses by reference. Without that preprint the text is not a complete proof. This report changes no status. That step is left to the coordinating job.

Errors: 0. Gaps: 0. Minor points: 7.

## The claim in my own words

Work in PA and assume F for every number of marks.

1. **Finite part.** A column is an increasing list of H+1 levels. An edge from S to T means that, for each position r from 1 to H, some word of rows fixes everything below S_0, carries the first r entries of S to those of T, and sends T_{r-1} at most to T_r. Then for all H and L some table of F has a chain of L edges starting at a column of marks. One can also find a row P that acts twice on a whole earlier chain. This gives a column O, its copy PO, and a long chain T^0, T^1, ... with edges from O to T^0 and from PO to T^0.
2. **Records.** To each time in the table one attaches finitely many labels. A label in a cell c holds two yes/no readings on pairs of labels in lower cells. For each formula with qualified parameters, the data of one early edge O to V define a label whose readings agree with the formula on every pair of lower inputs. This includes inputs that appear much later. "Agree" means that contrary answers cannot persist for more than a bounded number of edges. The bound depends on the formula and not on the table.
3. **Arithmetic.** Suppose a proof of a false halting assertion is given. A fair sequence of finite conditions, each realized on arbitrarily high and long chains, decides every test. The selected tests are a satisfaction predicate for a structure with full comprehension below each positive cell and full induction on its numbers. Every selected bounded numerical fact is true in the surrounding arithmetic, so the false assertion fails in the structure.

Turning this structure into a model of set theory is section 5 and later. It is not part of this claim.

## Checked

**Definitions.** The principle page, section 1 and the audit state the same F. The proof uses the full strength of rule 2 (all levels below c) and uses no mark more than F provides.

**Action facts (section 1, L1).** I rederived all of them: U_z is idempotent, comparison is equivalent to U_x U_y = U_x, maps are strictly increasing until saturation, the top is a single element, a row fixes exactly the levels below its own, and the two transport laws hold. They need only one chosen word per level map. No law comparing two different words is used.

**Edges.** Transport and composition follow as stated. The step that looks suspicious, Q T_r < Q V_{r-1}, is justified by T_H < V_0 and by Q V_{r-1} ≤ V_r < s.

**Fresh edge lemma.** I went through the Q and F versions line by line.

- The row A∗Z_i has level A(S_i), which lies strictly between b and c because S_0 < S_i < b. So the next transport leaves that level alone.
- In the F version the spare mark t is needed. It gives A(t) < d < M_i, hence Y_i(A(t)) < N_i.
- D_i is visible through M_{i+1}, because R_i maps M_i below N_i and N_i < M_{i-1}.
- P_i maps S_j to T_j for all j ≤ i, and P_i T_i < T_{i+1}. So P_i is a witness at position i+1.
- D_H fixes b and everything below it. Hence P²(x) = D_H A²(x) < N_1 for every x < b. No claim is made at b, and none is needed.
- The counts 2H+4 and H+1+L(2H+4) are right. Each fresh edge starts from the marked base B, so the requirement that S consist of marks is always met.

**The paired copies (section 6A, L1).** The edges O to V, O to T^0 and PO to T^0 come out as claimed, all images used are visible, and c < Pc. The last transport puts the cell above the base. The count (ℓ+3)(2H+4) is right: ℓ+1 edges, one paired step, one transport.

**The interface (section 2).** I compared it with Hu, sections 5.1 to 6.3. Hu starts from a base column on the orbit of one row. In the lemmas used here the orbit is never used. Lemma 5.2 needs only the position-H witness from B to T. Lemma 5.4 (compression) needs only edges, composition and transport. I checked that compression still works when a past O to V to T is retained: the witness Q fixes the past, and the failing action moves everything together. I recomputed the cost of closing two rejections. It is at most 2m+4 from constituent cost m, inside the stated 4m+5.

**Records (section 3, L2).**

- Input monotonicity, covariance and rollback for the new readings hold. The data contain no row, so the harder half of Hu's Lemma 7.1 is not needed.
- The two bits work as in Hu, section 7.2. I checked the direction of implication through both reversals, and that the two lower ranges agree when p_c < a_c.
- There is no circularity. The label domains are computed first. Records are then shown to lie in them by descending time.
- First closure: the chain through JWT^N is visible, the time order needed to compare JWu with Ju is correct, and only JWu, u_1 and u_2 need low qualification.
- Second closure: Q is permitted since QT_2 ≤ T_{b+1} < s. The parameters agree since Q only extends them. Low qualification uses only the first two positions, where Q, I and Q▷Q agree. All positions used are at most b.
- From the two closures one gets the exclusion of both kinds of clash, then L_0 and D_2, then full qualification in two more edges.
- The endpoint version of the bits in L2 (p_c = a_c allowed) is also correct, in both directions. In particular a pair below the old cell stays below the new one, so the failure of D_2 transfers.

**Arithmetic (section 4).** "Realizable at all heights and lengths" is one arithmetic predicate. A failed extension at height h and length m yields the command after m+1 edges, at every larger height. Histories exist by PA induction. Exactly one sign of each formula is selected. Comprehension then covers inputs named after the record. In the induction argument, one short edge per step is enough, even when the number n is much larger than the height. The height needed is at least rk(a_i)+3, which does not depend on n. Uniformity in formula codes holds because costs and ranks are computed by recursion on the code.

**Small computations of my own.**

- In the 32-element classical table, deleting label 1 leaves a closed set whose order-3 comparison is the valuation order. Rows 17, 13, 3, 2 witness the four triples on marks 0, 1, 2, 4. Row 17 passes rule 2. Row 1 witnesses Q on the full table. Left distributivity was tested on all triples.
- In the table of size 2^10 the two transport laws and strict increase held for 50,000 random pairs of words of length up to 3, with no failure. Transport of height-1 edges held in all 4,503 cases at size 2^17.
- I looked for rows satisfying the hypotheses of the fresh edge lemma with H = 1 in several classical tables of sizes up to 2^20. None has them, and no two height-1 edges compose at size 2^17. So the fresh edge lemma and composition were checked by hand only.

## Not checked

- Sections 5, 6B to 6D and 7 of the first file, except the endpoint bits as repeated in L2, and L3 to L6 of the second file, except where they repeat section 4.
- Q from any other principle, upper bounds, the remarks on G, and the 45-label example.
- The earlier Zermelo argument cited in the draft. Nothing in sections 1 to 4 needs it beyond what Hu and the draft supply.
- Hu's sections 9 to 18 were not checked. His sections 2.2 and 2.3 (proof codes and bounded truth) were read and taken on trust.
- The notes F-all-finite-subtleties.md and proof-audit.md, which the audit cites. I did not read them, and the claim does not rest on them.
- The Lean package. I did not compare this argument with it.

## Findings

1. Place: first file, section 3, the sentence defining when S_i is stored.
   Problem (minor): it asks only for an action that moves A^c between V_b and v. Read literally, this drops the condition that the action fixes everything below a_c, without which rollback fails.
   Repair: state the condition. It is in Hu (7.2), which the same passage adopts without change.
2. Place: first file, section 3, the displayed reading command.
   Problem (minor): "last coordinate enlarged to t_2" leaves the range of actions unclear when one sign has smaller rank.
   Repair: write that the command ranges over all J in M with J t_2 < s. The audit's first revision says this.
3. Place: first file, section 3, the sentence on simultaneous readings on "fully qualified inputs".
   Problem (minor): the contradiction with the first bit test uses that the recording label is fully qualified too, and not only the two inputs.
   Repair: say "all three labels". The audit's second revision says this.
4. Place: first file, section 4, "A command is therefore selected exactly when no named tuple witnesses all premises".
   Problem (minor): this is proved only for commands without bound variables and for commands whose bound variables are required to be fully qualified. It is not proved for the inner reading commands, which bind labels of low qualification.
   Repair: repeat the restriction from the preceding paragraph. Every use in section 4 respects it.
5. Place: first file, section 2, the numerical support.
   Problem (minor): the witness Q from B to T need not belong to M. The text does not say why tests may pass along the transported short chain.
   Repair: add that the transported witnesses fix everything below T_0 and so belong to M. Hu's Lemma 5.2 and the audit's L3 say this.
6. Place: first file, section 6A.
   Problem (minor): d_mark is the third image of the critical level in the argument for Q, and the second image in the argument for F. In section 1 the letters for the F version are c and d.
   Repair: use the letters of section 1.
7. Place: first file, sections 2 to 4, and its header.
   Problem (minor, but important for readers): the argument depends on long passages of a preprint dated 18 December 2026. A correction there would reach this claim.
   Repair: list the lemmas used, with the changed hypotheses. They are Hu 5.2, 5.4, 6.1, 6.2, 7.1 to 7.4 and 8.2. A self-contained version would be better.

## What the result depends on

- Hu's preprint, sections 5 to 8, as listed in finding 7. I read those passages and checked the parts used here under the weaker hypotheses. I know of no peer review of the preprint.
- No other result in this repository. The principle F is taken as a hypothesis.

## Confidence

About 88 percent that this part of the argument is correct. The main remaining risk is a shared blind spot in the slot bookkeeping of section 3, where several times and actions are suppressed in the notation. These things would change my mind: a concrete record that fails one of the three enumeration tests, a step of the second closure that needs a position above b, or an error in Hu's Lemma 5.4 or Lemma 7.2. A small table that refutes the fresh edge lemma under its stated hypotheses would also do so.
