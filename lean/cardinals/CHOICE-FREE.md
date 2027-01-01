> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/CHOICE-FREE.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 3 links remapped, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md). Reflection for iterated ineffability is still open.

# The lower bound for F via one column

27 December 2026 · Lean 4.37.1 · branch `cardinals/lean-f-choice-free`

**Checked over PA.** Full-domain triples imply the [one-column principle C](ONE-COLUMN.md). In every model of PA satisfying C, the same definable selection gives the numerical order, arbitrarily large common trials and a directed system of eligible positive cells. The construction allows nonstandard sizes, proof codes and bounds.

**Open.** The positive cells still need labels with the required readings. Until those labels and the command interpretation are built, the project has no Lean derivation of arithmetic reflection for Zermelo set theory from F. The stronger reflection claims in the research drafts also remain open.

## The finite input

For every $n$, F asks for a finite table with $e*x=x$, $x*e=e$ and $x*(y*z)=(x*y)*(x*z)$. The test $L_x^3(y)=e$ must define a total preorder $x\le y$. Mark $n$ increasing levels below the top. For every marked $a<b<c$ there must be a row starting at $a$ and sending $a$ to $b$ and $b$ to $c$. Given also a marked $d>c$, one such row must send every level below $c$ below $d$, including unmarked levels. The row can depend on $d$.

For example, in the size-32 residue table with label 1 removed, mark valuation levels $0,1,2,4$. Rows $17,13,3,2$ work for the triples in lexicographic order. Row 17 works for the quadruple. The [finite inventory](TRIPLES.md#the-finite-question) also gives a counterexample to testing just the marks.

Write $P$ for a row's action on levels. The interval clause gives $P^2(y)<d$ for every $y<b$. This allows all coordinates of a previously built chain to survive two copies. Left distributivity transports the relationships among them. The [one-column reduction](Cardinals/Triples/OneColumn.lean) retains one fixed list of length $n+1$, then uses $2n+4$ more F marks for each of $n$ moves. It keeps a **single row** for the main action and for each prefix replacement. The proof checks the second image of the accumulated bound at each step. Removing the interval test leads back to the [elementary triple variant](TRIPLES.md#verification-and-decision).

## What is now unconditional

| Lean result | Content |
| --- | --- |
| [OneColumn.f_implies_c](Cardinals/Triples/OneColumn.lean) | $\mathrm{PA}\vdash F\to C$. A bounded checker and a primitive recursive witness relation are given in [OneColumnCodes](Cardinals/Triples/OneColumnCodes.lean). |
| [OneColumn.twoHuge_proves_C](Cardinals/Triples/OneColumnBounds.lean) | The earlier upper bound passes to C. Superscript $\omega$ denotes interpreting the arithmetic sentence on the internal natural numbers of a set universe. The auxiliary $Q\to F$ belongs to that upper proof. The new lower reduction starts with F directly. |
| [certificate.paired_supported](Cardinals/Triples/OneColumnSeeds.lean) | A certificate of size at least $\max(h,l+3+r)$ gives two anchors leading into the same chain with height $h$, future length $l$ and numerical support through $r$. |
| [Ground.open_iff](Cardinals/Triples/SelectionGround.lean) and [Ground.solution_iff](Cardinals/Triples/Selection.lean) | With one-column trials, openness of the empty condition and existence of the definable selection are each equivalent to C. The previous full-triple equivalents of F are now under `Ground.Marked`. Neither equivalence reverses the reduction from F to C. |
| [Rise.simultaneous_of_column](Cardinals/Triples/RiseRealization.lean) | The numerical order, bounded searches and simultaneous numerical tests use only C. The old F statements follow by the PA reduction. |
| [PhysicalCell.directed](Cardinals/Triples/PhysicalSelection.lean) | There is an irreflexive, transitive cell order with a least cell and a common strict upper cell for every pair. Instantiating the marker construction on the numerical decoder needs no assumption about the remaining label language. |
| [PhysicalCell.reserve and simultaneous](Cardinals/Triples/PhysicalReserve.lean) | For **all** selected slots below any internal $b$, one selected index $k\ge b$ works as a strict upper cell. It can be chosen before asking for the arithmetic diagram, height, future length, margin or any other supported fact. The theorem works for any stable decoder local under record writes, including the numerical decoder. |

## Why the cell argument works

A trial has a current column and two separate arrays. [RecordStore](Cardinals/Triples/RecordStore.lean) proves that updating an unused record slot leaves the numerical array unchanged. For a condition coded by $g$, every old token is smaller than $g$. The residual test must inspect record slots only through its own code and persist under column advances. [RecordStorePrepare](Cardinals/Triples/RecordStorePrepare.lean) proves preservation under this hypothesis.

Starting at $O$, follow two edges to $V$ and then $T$. Save the pair $O,V$ with its request data in a fresh slot. [PhysicalCell.written](Cardinals/Triples/PhysicalCellStore.lean) takes the boundary $O_0$ and the six entries $V_0,\ldots,V_5$. At $T$ the second edge supplies the position witness for eligibility. Every earlier valid cell ends below $O_0$. A later trial may use different columns for the slot. The slot and its required comparisons persist.

[PhysicalCellMarker](Cardinals/Triples/PhysicalCellMarker.lean) strengthens an ordinary past-column marker with a list of lower slots. To bound even a nonstandard initial segment, collect a bound on the marker witnesses for all selected indices below $b$, then collect those chosen tokens into a single internal condition. One request can now name an upper cell for the entire segment. If its slot were below $b$, the trial would place that cell strictly below itself. [PhysicalOrder](Cardinals/Triples/PhysicalOrder.lean) proves transitivity by taking a common support for the two comparisons and placement of the middle cell.

## What remains conditional

[PhysicalRows](Cardinals/Triples/PhysicalRows.lean) uses $\langle0,i\rangle$ for a number and $\langle1,j,i\rangle$ for a positive label with cell slot $j$ and row index $i$. The constructor `Reading.raw` supplies the numerical part and cell order for any arithmetic qualification and reading. [PhysicalRecord](Cardinals/Triples/PhysicalRecord.lean) proves that the resulting ternary relation is exactly the supported reading restricted to two lower inputs. [PhysicalSigns](Cardinals/Triples/PhysicalSigns.lean) constructs a `Recording` given the local signs, denials and two exclusions. These are hypotheses. Installing a cell marker alone does not supply a formula reading.

The newer paper argument for $R(G)$ starts in an ambient universe satisfying Zermelo set theory without Choice. This makes the following division of the work useful. Write $R(T)$ for the single uniform arithmetic $\Sigma^0_1$ reflection sentence using the project's proof coding.

* [Omega.transfer_z](Cardinals/Peano.lean) interprets PA in Zermelo set theory $Z$. [FreeProof](Cardinals/Triples/FreeProof.lean) checks internal proof lines for any presented theory in the pure set language. The evaluation can be chosen after the proof code is given.
* [FreeAxioms](Cardinals/Triples/FreeAxioms.lean) checks that the two $\Pi^0_2$ sentences have the intended meanings on $\mathbb N$. Each implies the corresponding consistency statement in $I\Sigma_1$. The row argument validates internal Separation codes and, with range filtering and collection, internal Replacement codes. It covers nonstandard codes as well as quotations of standard formulas.
* [FreeLower](Cardinals/Triples/FreeLower.lean) isolates `Rise.Segment`. It requires the row requests, failed-step checks, compiler, name-reading laws, unary separation requests and two arithmetic filters, all on one history. `Segment.reflects_z` obtains $R(Z)$ in the source PA model. `Segment.reflects_zf` adds range requests and collection, which can be obtained from a comparison of cutoffs. There is no Choice or inaccessible-block premise in either theorem.
* `Rise.column_z` and `Rise.lower_z` give the PA implications from C and F **assuming** `Rise.Builds false`. The ZF versions assume `Rise.Builds true`. The [iterated ineffability route](Cardinals/Triples/RiseReflection.lean) now also starts at C, still conditional on `Rise.Interprets`. Its more demanding presentation implies the segment requirements by `Presentation.supplies`.

The draft $G$ needs an ambient $W$, a transitive ZF set $N$ closed under the relevant subsets, two separated embedding pairs and the comparison scheme. A ZF segment by itself gives none of these additional relationships. The expanded language, paired interpretation and the later forcing and reflection arguments for the recursive union have not been formalized. See the [bounded embedding draft](../../results/f/exact-structural-reflection/F-bounded-embedding.md) for the preceding argument.

## First unresolved implication

Construct one positive recording label **in a prescribed selected cell**, with two inputs that may arrive later. Start from the [two-copy draft, §§2–4](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md). Implement the two qualification bits and the reading at later slots. Prove preservation under fresh numerical and record writes and under advances. Show that the proposed signs meet `Reading.Signs`, especially the two exclusion checks. Test first on a single unary row, then build the fixed row families, induction and compiler on that same history.

## Decision

**Continue.** The finite problem remains a table question. Proof codes, selected histories and set models occur solely in the proof. The closest comparison method is [Hu, §§5–9 and 12](https://hexagonmath.org/pdf/2612.03816v1), with the project's two-copy modification for the interval condition. The forward reduction gives no evidence that C can recover all marked triples. The questions of a direct construction, the reverse implication, independence from ZFC and strict separation from LT remain open here. No priority claim is made. Recheck the [project criteria](../../method/criteria.md) before changing F or C.
