# Report: Lower bound for F, part 1 (from the tables to columns, records and arithmetic)

Written by Claude (claude-fable-5-2) on 2026-12-31 from `results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md` at commit f7fa3ba3827b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-fable-5-2)
other vendor: yes
claim: Sections 1 to 4 of [the two-copies draft](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md). In Peano arithmetic, F gives arbitrarily long and high chains of columns, a system of finite records on them, and from these an arithmetically defined structure with comprehension at every positive cell and a sound bottom arithmetic.
verdict: holds with repairs named

Reviewer: Claude (claude-fable-5-2), an AI system. Not peer review by a person.

This report was written without reading any other report of this date on the same result. The principle is [F](../principles/f.md).

## The claim as I understood it

F says: for every k there is a finite table with a left identity e that is also a right zero, left distributive, in which "x is below y when the third iterate of the row of x sends y to e" is a ranking with ties. Its classes are levels. There are k marked levels below the top. Every increasing triple of marks a < b < c is the start of the orbit of some row (the row sits at level a, sends a to b and b to c). For every increasing quadruple a < b < c < d some such row also sends every level below c to a level below d.

Part 1 of the lower bound has three steps. All of them are meant to be carried out in Peano arithmetic (PA), with F as the only hypothesis.

1. **Columns and chains (section 1).** A column of height H is an increasing list of H+1 levels. An edge S → T, in the sense of Hu's preprint, says that T lies above S and that for each position r some action fixes everything below the start of S, carries the first r entries of S to those of T, and moves the entry of T at position r−1 no further than the next one. The claim: from a table with H+1+L(2H+4) marks one gets a chain of L edges that starts at a column B of marks. The row P that makes each new edge can be applied twice to every level below its first new image, and the result stays below the top level. This is the "two copies" fact. Section 6A uses it to build a column O, its image PO and a later chain that is reached from both.
2. **Records (sections 2 and 3).** Hu's finite calculus of cells, labels, tests and commands is kept, but Hu's synchronized shift (one row that moves every column of the chain to the next) is dropped, and the tables are arbitrary witnesses of F instead of classical Laver tables. The claim: for every formula, every list of parameters and every positive cell c there is a label in c, called a record, whose two readings agree with the two signs of the formula on every pair of inputs below c, also for inputs that appear later. Agreement means that a disagreement cannot survive a bounded number of further edges.
3. **The structure (section 4).** Tests are decided one at a time along a fair list, always keeping the set of decisions realizable on arbitrarily high and arbitrarily long chains. The decisions define a structure, with a satisfaction predicate that is arithmetic. The claim: its cells are directed, the comprehension scheme of section 4 holds at every positive cell for every formula code, the bottom cell satisfies induction for all formulas of the structure, and bounded arithmetic statements about bottom numbers are decided as in the surrounding arithmetic. So a halting statement that holds in the bottom arithmetic of the structure is true.

The contradiction with a proof of a false halting statement needs the interpretation of sets in section 5 as well. That section is not part of this report.

## Checked

**Section 1, every line.**

- The action facts (lines 39 and 47 of the draft): the r-th iterate U of a row is idempotent and absorbs the row; comparison is expressed by U; an endomorphism that keeps e preserves comparison; it is strictly increasing on levels until it reaches the top; the top level is {e}; every action is extensive; a row fixes the levels below its own and raises the ordinary levels from its own upward. Each step follows as written. Totality of the ranking is used where the text says "w < y".
- The two transport laws, $(J\triangleright K)J=JK$ and "K fixes below a implies $J\triangleright K$ fixes below Ja". They hold for any chosen word for K. The second uses that an extensive map whose composite fixes a level must fix it factor by factor.
- Edges under a simultaneous action, and composition of edges, including the last inequality $QT_r<QV_{r-1}\le V_r$.
- The fresh edge lemma, version for Q and version for F, all estimates: the level, first image and second image of each $R_i$; that each $D_i$ stays below $N_1$ on inputs up to $M_i$; $P_iS_j=T_j$ for j ≤ i; $P_iT_i<T_{i+1}$; that $P_i$ is a row at level $S_0$ and so is a witness at position i+1; $PT_H<N_1$. In the version for F the spare mark t is needed, because F gives no control of A at the level c itself. The count of 2H+4 marks is right in both versions.
- The extra fact $P^2(x)<N_1$ for every x < b, and the growth of a chain by prepending, with the count H+1+L(2H+4).
- The finite construction of section 6A (the column O = PS, the column V, the chain $T^i=P^2U^i$, the two edges O → T and PO → T, the cell with $p_c=a_c=S_0$, the last transport by a fresh edge from B, and the count of marks). I checked it because the claim speaks of two copies. I did not check sections 6B to 6D.

**Section 2, against Hu's text.** I fetched [Hu's preprint](https://hexagonmath.org/pdf/2612.03816v1) once and read its pages 1 to 8 and 10 to 25 (sections 1 to 3 and 5 to 8). The interface in section 2 of the draft matches Hu's definitions (5.1) to (5.4), (6.2) to (6.5) and the enumeration of section 6.1. I went through the proofs of Hu's Lemmas 5.2, 5.4, 6.1 and 6.2 and of the comparison in Hu's section 6.3 with the draft's changes in place: an arbitrary marked base column, actions taken from the monoid of level maps, transport as a chosen word, no shift. Each proof still goes through. The two-comparison closure that replaces Hu's (6.5) is correct and needs low qualification only of the two new pairs.

**Section 3, every line.**

- The record with data $\lambda=(O_{\le b},V_{\le b},\vec p,c)$: its slots compose, and an action that fixes everything below the time of the record acts as extension. Both are immediate because the data hold no row.
- The readings are tests of rank two. They are increasing in the inputs, covariant (with witness $J\triangleright W$), and satisfy the rollback (6.2) (with witness WL). The lower ranges agree because $p_c<a_c$.
- The two bits, the two halves of Hu's Lemma 7.2 and the three tests of the enumeration, all with the row removed from the data.
- The first closure. The witness at position two of O → F is a legal witness of the reading at F. A failure of its command gives, at the column JWT, the pattern $JWu\preceq u_1\succeq u_2$ with the guarded sign at the first pair and its rejection at the last. This closes within the remaining N edges.
- The second closure. Q is a permitted action in the reading command. $IT_i=QA_i$ up to position b. The rejection passes from QA to QC on prefixes only. The three pairs $Qu\preceq u\succeq Iu$ are low-qualified at QC. The command fails at the action Q.
- The passage from the two closures to the two bits and to full qualification of the record, and the last statement about fully qualified inputs.

**Section 4, every step, as an outline.** Openness; the three operations on realizations (cut the end, move the start, act); the decision of a command by compression; the record request; the rule "a command is selected exactly when no tuple of names has all its premises selected"; exactly one sign per formula; the truth clauses; equality by interchangeability; directed cells by the two-edge argument; the comprehension scheme; bottom induction along the n short edges of Hu's Lemma 5.2; successors; agreement of the bounded predicates with actual arithmetic. Each step follows from Hu's sections 8.1 to 8.3 with pairings and the shift removed. I did not expand the steps into a formal derivation in PA (finding 2).

**Small cases by machine.** These are my own scripts. Each ran for a few seconds.

- The example in section 1. In the classical Laver table on 32 residues, with exponent 4, the ranking is total, the levels are the 2-adic valuations, and row 1 runs through 0, 1, 2, 4. After label 1 is deleted the set is still closed, the laws hold, and with exponent 3 the ranking is total with the same levels. Rows 17, 13, 3, 2 witness the triples (0,1,2), (0,1,4), (0,2,4), (1,2,4). Row 17 sends every label of level below 2 to a level below 4. The full table of 32 labels with exponent 3 is not a total ranking, so deleting label 1 is needed.
- The action facts on all small tables. I listed every left distributive table with such an element e on 2, 3, 4 and 5 elements (2, 21, 652 and 43532 tables). For each exponent 1 to 4 I kept those whose ranking is total (for exponent 3: 1, 3, 25 and 363 tables). In every one of them: the top level is {e}; every row induces a well-defined map on levels; this map is extensive and strictly increasing below the top; a row fixes the levels below its own and raises the ordinary levels from its own upward; the level of x∗y is the image of the level of y under the row of x; and the level maps satisfy the transport law. No table failed.
- I searched the classical Laver tables with 16 to 1024 elements for the rows that the fresh edge lemma needs at height 1. None of these tables has them. So the lemma itself was checked by hand only.

## Not checked

- Sections 5 to 8 of the draft, except the finite construction in 6A. In particular the endpoint change of 6B, the comparison of two cutoffs in 6C, Collection and everything about Mahlo cardinals.
- Hu's preprint beyond the pages named. It is a preprint dated 18 December 2026. Its last page says that AI systems wrote the draft and that a Lean formalization of its main equivalences exists. I did not look at that formalization, and it concerns Hu's theorem with the shift, not the changed lemmas used here. I read the proofs of Hu's Lemma 7.1, Proposition 7.3 and Proposition 7.4 only as far as the draft reuses them.
- The Zermelo argument linked as "hz" in the draft. Sections 1 to 4 cite no statement from it.
- The example with 45 labels in section 1 (line 37). It comes from [the variants note](../results/f/full-domain-triples/drafts/huge-P-variants.md), which I did not read. The proof does not use it.
- [The audit](../results/f/full-domain-triples/reports/F-lower-bound-audit.md): I read its table of revisions and its parts L1 and L2 after I had my own verdict on each step, and compared. I agree with its rows 1 and 2 (findings 3 and 4 below). I read its later parts once and did not rely on them.
- The Lean files under `lean/cardinals/`. The page of the principle reports Lean results in the same direction. I did not read them and did not rely on them.
- Whether the formal arithmetic sentence F of the Lean package is the statement used here.

## Findings

No step was found to be false. Grades: error (the step is false), gap (the step is not justified as written), minor (wording, or a slip that is fixed at once).

1. Place: section 2, last paragraph (line 119), and the sentence "Keep the cells, slots, tests, commands and the entire label enumeration of Hu §§5.2–6.3" (line 102).
   Grade: gap.
   Problem: the draft asserts that Hu's proofs "use only composition, the two transport laws in Part 1, initial-segment fixation, the column witnesses and the finite enumeration". Everything after section 1 rests on this sentence. It is what allows Laver tables to be replaced by arbitrary witnesses of F, single rows by words, and a well-defined transport operation by a chosen word. The draft gives no argument for it. Hu does use more in places: the identity (3.4) and the equation for the critical point of a transported row in (3.2). When I went through the lemmas I found the assertion true. Hu's Lemmas 5.2, 5.4, 6.1, 6.2 and section 6.3 use transport only to assert that some witness exists. Identity (3.4) is used only where a row is part of the data of a record (Hu's section 7.1 and Lemma 7.1) or of a trial, and the draft removes both. One fact is used silently: an action that fixes the level $a_c$ fixes every level below it. It holds because actions are extensive and strictly increasing.
   Repair: state the changed lemmas (Hu's 5.2, 5.4, 6.1, 6.2, 7.1, 7.2, Proposition 7.3) for the monoid of level maps, and say for each which of the listed facts it uses. No new idea is needed.

2. Place: section 4, lines 172 to 188.
   Grade: gap.
   Problem: the claim is a theorem of PA, but the text that makes the construction uniform in PA is a few sentences that refer to Hu's section 8.1. Three things differ from Hu and are not written out. (a) Openness now has two parameters, height and length, where Hu has only length. The sentence "If the latter fails at some length and height, any sufficiently long realization must satisfy the command after that many edges plus one" does not say what "the latter" is, and does not say that the old realization must also be at least as high as the height at which the extension with witnesses fails. (b) The three operations on realizations must carry the past O → V → T of every record along. This is stated in one clause. (c) The truth clauses, the comprehension scheme and bottom induction are needed for all formula codes inside PA, where ranks, heights and the number of edges grow with the code. The draft itself names "the uniform arithmetization of the construction of arithmetic satisfaction in Part 4" as an obligation that is still open (end of section 5 and section 8). The audit gives templates in its part "L3 continued", items 1 to 3. I found no obstacle: openness is one fixed arithmetic predicate, the history exists by induction, and every bound is computed from the code by a primitive recursion.
   Repair: write down what a condition and a realization are (table, base column, height, chain, assignment of names, past of each record); openness as a formula "for all h and l there is a realization of height at least h and length at least l"; the lemma that the three operations preserve realizations; the decision lemma with its quantifiers over height and length; the bounds as functions of the formula code.

3. Place: section 3, definition of the reading (lines 131 to 140).
   Grade: minor.
   Problem: "with its last coordinate enlarged to $t_2$" has to mean that for both signs the command ranges over all permitted actions J with $Jt_2<s$, also when the rejection of one guarded sign has a smaller rank than the other. Otherwise the reading is not a test of rank two on the prefix $(v,t_1,t_2)$. Hu says this explicitly under (7.1). This is row 1 of the audit's table.
   Repair: write the condition $Jt_2<s$ in the definition.

4. Place: section 3, line 144, "Simultaneous readings on fully qualified inputs" and "Simultaneous rejections".
   Grade: minor.
   Problem: the argument needs the record itself to be fully qualified, not only the two inputs. It uses the first bit test and the second bit of the record, and eligibility of its cell for Hu's Lemma 7.2. Hu's test says "whenever X, x, y are fully qualified". Read with "inputs" meaning only x and y, the step would not follow. The same wording is in section 6B, and row 2 of the audit's table names it there.
   Repair: say "when the record and both inputs are fully qualified".

5. Place: section 3, line 144, "Store $S_i$ at time v when an action sends $A^c$ strictly between $V_b$ and v".
   Grade: minor.
   Problem: the restatement drops two conditions of Hu's (7.2): the storing action W must be a permitted action and must fix everything below $a_c$. The converse direction needs the second condition, since $Q\triangleright W$ fixes everything below $T_0$ only then. The sentence before says that Hu's bits are used without change, so the intent is clear. Section 6B states both conditions.
   Repair: repeat the two conditions.

6. Place: section 4, first paragraph (line 172) and last sentence (line 188).
   Grade: minor.
   Problem: the paragraph starts from a proof of a false halting statement in Zermelo set theory, but nothing in section 4 uses a proof. The structure is built from F alone, and the contradiction comes only with section 5. The last sentence needs one more step than it states: the parameter of the halting statement is given by a numeral, so the chain of successor facts that defines this numeral, which may be very long, has to be part of the finite list of selected facts that is realized in one table. Hu's Lemma 8.2 allows such lists. The draft does not say that the numeral is treated this way.
   Repair: state as a lemma that every finite list (in the sense of PA) of selected numerical facts, the numeral graph included, holds of the actual values in one realization.

7. Place: section 1, statement of the fresh edge lemma (line 55).
   Grade: minor.
   Problem: "$P^2S_H$ bounded by an unused mark". The proof bounds it by $N_1$, which is one of the 2H+4 marks that the lemma uses up. The growth step then needs more than the lemma states: that P, applied once, keeps every level below b under $N_1$. This comes from "the extra fact" three paragraphs later.
   Repair: put "$P^2(x)<N_1$ for every x < b, where $N_1$ is the highest of the 2H+4 marks" into the statement of the lemma.

8. Place: sections 1 to 4, notation.
   Grade: minor.
   Problem: several letters carry two or three meanings. r is the exponent of the ranking and a position in a column. b, c, d are marks in section 1, while b is a rank bound and c a cell in section 3. F is the principle, a row $F_i$ and a column. T is a theory, a column and the new column $T_i$ of the fresh edge. Z is Zermelo set theory, a row $Z_i$ and a record. A is a row, the coordinates $A^c$ of a cell and the prefix $WO_{\le b}$. L is a number of edges, an action and part of $L_0$. H is a height and $H_X$ a list of tests. None of this made a step fail, but it slows every check and hides which b is meant in "$QT_b\le T_{b+1}$".
   Repair: rename.

## What the result depends on

- The statement of F on [its page](../principles/f.md): open. The draft's statement in section 1 agrees with it.
- [Hu's preprint](https://hexagonmath.org/pdf/2612.03816v1), sections 3 and 5 to 8: outside this repository, not refereed as far as I know. Sections 2 to 4 of the draft are a list of changes to it and cannot be read without it. The draft is right that Hu's Theorem 5.1 cannot be applied directly, since it assumes the shift.
- No other result in this repository is used by sections 1 to 4.
- Status of the result read: draft. This report does not change it.

## Confidence, and what would change it

These are my own estimates.

- Section 1 and the finite construction in 6A are correct: about 95 percent. The argument is short, every estimate was redone by hand, and the action facts were confirmed on every small table.
- Sections 2 and 3 are correct, given Hu's lemmas as I read them: about 85 percent. Every changed step was redone. The risk is a hidden use of the Laver structure in Hu's enumeration of labels that I did not see.
- Section 4 is correct as a proof in PA: about 75 to 80 percent. The outline is sound and follows Hu's section 8. The formal side is not written out here or in Hu.
- All of part 1: about 75 percent.

What would raise it: a written version of the changed lemmas as asked for in findings 1 and 2; a second reading of Hu's sections 5 to 8 by a reader who tries to break the enumeration of labels; a machine check whose statements are compared with these steps. What would lower it: an error in Hu's Lemma 6.2 or in the enumeration of section 6.1, since every later step uses them; or a table in which a transported word behaves differently from what the two transport laws say (the search over small tables found none).
