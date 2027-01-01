# Summary of two reports: lower bound for F, part 1, from the tables to columns, records and arithmetic

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-f-lower-two-copies-columns-a.md), [report b](2026-12-31-claude-f-lower-two-copies-columns-b.md) and the two files they read, at commit 281dfd22b6dc. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for both files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: F gives, inside Peano arithmetic (PA), arbitrarily high and long chains of columns with two nested copies, and a system of finite records on them. From these one defines a structure with full comprehension at every positive cell and full induction on its numbers. A halting statement that holds in its arithmetic is true.
verdict: holds with repairs named

No step was found to be false. Two gaps stand in the draft when it is read alone. Both are missing explanations. The audit fills them in compressed form, but the draft does not point to it there. The status stays **draft**.

The files:

- **L**: [F-two-copies-Mahlo.md](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), the draft. Part 1 is sections 1 to 4 and the construction in section 6A.
- **A**: [F-lower-bound-audit.md](../results/f/full-domain-triples/reports/F-lower-bound-audit.md), the audit
- **Hu**: a [preprint](https://hexagonmath.org/pdf/2612.03816v1) whose sections 5 to 8 L uses by reference

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 7 |
| b | Claude (claude-fable-5-2) | holds with repairs named | 0 | 2 | 6 |

The readers are two models of one vendor. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no mathematical step. They judge different texts.

- Report a judges L and A together, with Hu's text beside them.
- Report b judges L. It consulted the audit only after it had its own verdict on each step.

Both gaps of report b are places where L says that something works and A says why. So both verdicts are fair for the text each one judged. The claim is stated in L, and L has to carry the argument or say where it is. I therefore keep the lower verdict.

## The two gaps that stand in L

The number of each finding in its report is in brackets.

1. **Why Hu's lemmas survive the changes: section 2, lines 102 and 119** (b1; a7 is related). L replaces classical Laver tables by arbitrary tables for F, single rows by words, and drops the shift. It then asserts that Hu's proofs use only a short list of facts. Everything later rests on this, and L gives no argument for it. Both readers went through the lemmas and found the assertion true. A supplies most of the argument: compression (Hu 5.4), the enumeration of labels (6.1), the closure bounds (6.2), the record slots (7.1) and the two bits (7.2) in its part L2, and numerical support (5.2) in its part L3.
   Repair: state the changed lemmas, Hu 5.2, 5.4, 6.1, 6.2, 7.1, 7.2, Proposition 7.3, and 8.2. Say for each which facts about actions it uses. Report b names one fact that is used silently: an action that fixes a level fixes every level below it.
2. **One proof in PA for all formula codes: section 4, lines 172 to 188** (b2). Three things are not written out.
   - Openness has two parameters, height and length. Line 176 says "sufficiently long" where it needs "sufficiently long and sufficiently high". A, L3, first paragraph, has the right quantifiers.
   - Cutting a chain, moving its start and acting on it must keep the past edges of every record. L gives this one clause. A says that past edges compose and transport.
   - Ranks, heights and costs grow with the formula code. L itself lists this uniform step as open to audit at the end of section 5. A, "L3 continued", items 1 to 3 and 6, gives a procedure.

   Repair: define a condition and a realization; write openness with both quantifiers; prove that the three operations preserve realizations; state the decision of a command with its bounds; give the bounds as functions of the code.

## Minor points that stand

3. **The range of the reading command: section 3, line 135** (a2, b3). For both signs it must range over all permitted actions J with Jt₂ < s. Otherwise the reading is not a test of rank two. A, first row of its table, says so.
4. **"Fully qualified inputs": section 3, line 144** (a3, b4). The recording label must be fully qualified too, not only the two inputs. The same repair is asked for in section 6B by the [summary for part 2](2026-12-31-claude-f-lower-two-copies-sets-summary.md).
5. **When S_i is stored: section 3, line 144** (a1, b5). The action must be a permitted one and must fix everything below a_c. Without the second condition the rollback in the same paragraph fails. L adopts Hu's bits without change, so the intent is clear.
6. **Which commands are decided: section 4, line 178** (a4). "A command is therefore selected exactly when" holds only for commands without bound variables, or whose bound variables are required to be fully qualified. The paragraph before says this. The sentence should repeat it.
7. **The witness in the numerical support: section 2, line 100** (a5). The witness from B to T need not be one of the permitted actions M. It acts only on the chain of numbers. The transported witnesses fix everything below T₀, so they are in M. A, L3, says so.
8. **Names of marks: section 6A, lines 221 to 225** (a6). `d_mark` is the third image of the critical level for Q and the second image for F. The inequalities are right. Repair: use the letters of section 1.
9. **What the start of section 4 assumes, and numerals: lines 172 and 188** (b6). The text starts from a proof of a false halting statement, but section 4 uses no proof. The contradiction comes only with section 5. Also, the facts that define the numeral of the program belong to the finite list that is realized in one table. A, "L3 continued", item 3, includes them.
10. **Dependence on a recent preprint: sections 2 to 4** (a7). L cannot be read without Hu. The repair of point 1 would reduce this.
11. **Letters with several meanings: sections 1 to 4** (b8). For example b is a mark and a rank bound, r is an exponent and a position, and F is the principle, a row and a column. No step fails because of this.

## Points judged mistaken, or narrower than reported

- **The statement of the fresh edge lemma: section 1, line 55** (b7). Not a defect of the statement. The bound N₁ is one of the marks that were unused before the step, so "bounded by an unused mark" is true as written. The growth of the chain does need the stronger fact that P keeps every level below b under N₁. L proves that fact in the paragraph just before it is used. Putting it into the lemma would help the reader, but nothing is missing.
- **Gaps 1 and 2** are gaps of L alone. They are not gaps of L and A together, apart from the detail that A leaves compressed.

## What I checked again

I went through these steps by hand. I did not write a third full report, and I did not open Hu's preprint.

- **Section 1.** Composition of edges. The fresh edge lemma in the version for F: the three values of R_i, the use of the spare mark t, P_i S_j = T_j, P_i T_i < T_{i+1}, and P² = D_H A² below b.
- **Section 6A.** The edges O → T⁰ and PO → T⁰, and that every level involved lies below b before P is applied twice.
- **Section 3, first closure.** The position-two witness is legal at F, and a failure leaves the chain through JWT^N visible.
- **Section 3, second closure.** Q is a permitted action in the command, IT_i = QA_i for i up to b, and the parameters I p and QW p agree because Q only extends p.

They hold.

## Not checked by anyone here

- Hu's preprint beyond the passages named in the two reports. Neither reader knows of a peer review of it.
- A full formal derivation in PA.
- The Lean files, as evidence for this text. Neither reader compared them with it.
- The fresh edge lemma on a concrete table. Both readers searched small classical tables for rows that meet its hypotheses at height 1. They found none.
- Section 5 and sections 6B to 7. Sections 6 and 7 belong to part 2.

## Status

The status stays **draft**. [README.md](README.md) asks for "holds as written" before it may be raised, and the combined verdict is lower. Nothing is lowered, because the claim was a draft already. I changed no header and no argument. The [page of F](../principles/f.md) gets a dated note, and a [ledger entry](../ledger/2026-12-31-claude-review-f-lower-two-copies-columns.md) asks the writer's side for the repairs. After the repairs, a reader has to look at them before the status can change. The later paper lower bounds for F rest on this part, so they keep this condition.
