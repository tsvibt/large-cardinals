# F: full-domain triples

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

**The principle.** Take a finite table for a multiplication with the law x(yz) = (xy)(xz) and a left identity e that also absorbs on the right (ex = x and xe = e). Applying a row three times gives a comparison of elements, and it must put all of them on a line of levels. F asks: for every k, is there such a table with k marked levels and these rows?

1. For marks a < b < c, some row starts to move at level a, sends a to b, and sends b to c.
2. For each further mark d above c, some such row sends every level below c to a level below d. This covers the unmarked levels too, hence "full-domain".

**Arithmetic reflection** for a theory T, written R(T), means: every halting claim about a computer program that T proves is true. Lower bounds for F have the form "Peano arithmetic plus F proves R(T)". A cardinal is **huge** if it is the first ordinal moved by a truth-preserving map of the universe into an inner model that contains all sequences of its own elements whose length is the image of that cardinal. **2-huge** asks the same for the image of the image.

**Where it stands.**

- Upper bound: ZFC with one 2-huge cardinal proves F. The paper proof is checked by a second reader (Claude) ([report](../../reviews/2026-12-31-claude-f-tree-algebra-summary.md)). Later notes lower this hypothesis. One almost 2-huge cardinal, or the weaker hypothesis B, suffices: this is checked by a second reader (Claude), assuming the tree construction in the [upper referee report](../../results/f/full-domain-triples/reports/F-upper-bound-audit.md), which is also checked by a second reader ([report](../../reviews/2026-12-31-claude-f-upper-almost-2-huge-summary.md)). The hypotheses below B are drafts.
- Lower bound: F gives R(T) for theories T that grow stronger from note to note. Every bound past the first ones rests on the same earlier interpretation of set theory in F.
- **Open:** does one huge cardinal prove F? Does F give R(ZFC with one huge cardinal)? Most folders below work on one of these two questions.
- LT, the claim that first-row periods of Laver tables grow without bound, implies F. Peano arithmetic does not prove the converse if ZFC with one 2-huge cardinal is consistent. Both are checked by a second reader (Claude), assuming Theorem A of Hu's preprint, which is not checked here ([report](../../reviews/2026-12-31-claude-f-variants-and-growth-summary.md)).

**In Lean.** These theorems are Lean-checked as the source reports. They were not rebuilt at import. Names are in the folder [Cardinals/Triples](../../lean/cardinals/README.md).

- `twoHuge_proves_F`, in [TwoHuge.lean](../../lean/cardinals/Cardinals/Triples/TwoHuge.lean): the upper bound, with 2-hugeness stated through measures.
- `f_implies_zf_reflection`, in [InnerLower.lean](../../lean/cardinals/Cardinals/Triples/InnerLower.lean): F gives R(ZF).
- `f_implies_diagonalReflection`, in [ConstructEnumeration.lean](../../lean/cardinals/Cardinals/Triples/ConstructEnumeration.lean): F gives R for ZF with one added enumeration sentence. The Lean guide derives Mahlo cardinal consequences from this line.
- `f_implies_c`, in [OneColumn.lean](../../lean/cardinals/Cardinals/Triples/OneColumn.lean): F implies the one-column principle C.

The stronger lower bounds in the folders below are not Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

### Start here

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [full-domain-triples](full-domain-triples/README.md) | What exactly is F, and what are the first bounds on it? | The reference definition. One 2-huge cardinal proves F. F gives reflection for Mahlo cardinals, then for all finite degrees of subtlety, then for iterated ineffability. | draft; one of its drafts, on the upper bound, is marked checked by a second reader (an AI). See the note below the table | `cardinals/full-domain-triples-program` |
| [f-and-hugeness-explained](f-and-hugeness-explained/README.md) | Where does F come from, and why do the gaps between marks matter? | An explanation with a 45-element example. LT implies F. The converse fails if 2-huge cardinals are consistent, using a published preprint. | draft | `cardinals/f-and-hugeness-explained` |

Note on status. The [upper report](full-domain-triples/reports/F-upper-bound-audit.md) supports the 2-huge proof on paper, and two readers here (Claude) confirm it ([report](../../reviews/2026-12-31-claude-f-tree-algebra-summary.md)). The [lower report](full-domain-triples/reports/F-lower-bound-audit.md) supports the Mahlo and subtlety drafts on paper, asks for revisions and supplies the missing details. So those two drafts have the status draft here (status lowered at import: the second reader asked for revisions). The iterated ineffability draft had no second reader.

### Other ways to state F

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [partial-functions](partial-functions/README.md) | Can F be stated with a list of partial functions on a finite set of numbers? | Yes. Equivalent over Peano arithmetic, with a loss of one mark. | checked by a second reader (AI systems, [report](../../reviews/2026-12-31-claude-pf-equivalence-alone-summary.md); its finite checks: draft) | `cardinals/f-partial-functions` |
| [probabilistic-square-roots](probabilistic-square-roots/README.md) | Can F be stated as a random sample that almost always succeeds? | Yes. Equivalent over Peano arithmetic, with explicit bounds. | checked by a second reader (AI systems, [report](../../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md); its finite checks: draft) | `cardinals/f-probabilistic-square-roots` |
| [symmetric-coequalizers](symmetric-coequalizers/README.md) | Can F be stated with quotients in a finite category? | Yes, equivalent. Without one condition there is an elementary construction. | draft; the equivalence is checked by a second reader ([report](../../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md)) | `cardinals/f-symmetric-coequalizers` |
| [words-and-cuts](words-and-cuts/README.md) | Is there a shorter statement of F? | F is equivalent to a question on lists of words with many different lengths, with a loss of one mark each way. Other forms use terms and prefix trees. | draft; the equivalence of the question on words is checked by a second reader ([report](../../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md)), and so are the equivalence of F with [Expression Colors](../../principles/fc.md) and the step from the form on terms to F, both [inside PA](words-and-cuts/finiteness-in-PA.md) ([report](../../reviews/fc-to-f-in-pa/summary.md)) | `cardinals/f-words-and-cuts` |
| [proof-lengths](proof-lengths/README.md) | How long must a proof of F for a fixed number of marks be? | In one stated form of elementary arithmetic, seven marks need more than 10^100 symbols. Four marks fit below that. Five and six are open. | draft | `cardinals/f-proof-lengths` |
| [small-witnesses](small-witnesses/README.md) | How small can a table for four or five marks be? | Four marks: exactly 28 elements. Five marks: at least 66 levels below the top and at least 89 elements; no such table is known here. | checked by a second reader (Claude, the same model as the writer, [report](../../reviews/f-small-witnesses/summary.md)) | none, written in this repository |

### Bounds from large cardinals

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [exact-structural-reflection](exact-structural-reflection/README.md) | How much stronger can both bounds be made? | Lower: reflection for ZFC with an extendible, then an almost huge cardinal, then a rising sequence of structural reflection axioms. Upper: an almost 2-huge cardinal, and a weaker hypothesis. | draft; the upper bound is checked by a second reader | `cardinals/f-exact-structural-reflection` |
| [columns-and-reflection](columns-and-reflection/README.md) | Can the lower bound go further, and how strong is the one-column principle C used in its proof? | A higher lower bound from maps that also preserve truth in taller parts of the universe. F implies C and gives reflection for Peano arithmetic plus C. An earlier suggestion for proving C is corrected. | draft (two partial notes: open), except for reflection for Peano arithmetic plus C, which is checked by a second reader, assuming coding templates that are a draft ([report](../../reviews/2026-12-31-claude-f-one-column-separation-summary.md)) | `cardinals/f-columns-and-reflection` |
| [hod-and-hugeness](hod-and-hugeness/README.md) | How close is F to reflection for a huge cardinal? | F gives one of two things: reflection for ZFC with a proper class of superhuge cardinals, or reflection for a theory in which the HOD Hypothesis (a statement on definable sets) fails. | draft; the step to these two cases from R(T_\*), the strongest proposed lower bound, is checked by a second reader ([report](../../reviews/2026-12-31-claude-f-hod-hugeness-dichotomy-summary.md)) | `cardinals/f-hod-and-hugeness` |
| [canonical-model](canonical-model/README.md) | Can the HOD Hypothesis be avoided by using a canonical inner model? | F gives reflection for ZFC with many extendible cardinals and a model without full choice. One way to recover choice is shown impossible. Parts rest on an outside manuscript the note did not verify. | draft | `cardinals/f-goldberg-n` |
| [canonical-model-converse](canonical-model-converse/README.md) | Do the maps found in that model prove F? | No, under the earlier interpretation and consistency. One further extension of one map would be enough. | draft | `cardinals/f-goldberg-converse` |
| [variable-prefixes](variable-prefixes/README.md) | Can the upper bound for F be lowered? | Yes: maps that agree on one value at a time suffice. A much weaker hypothesis gives some of the needed rows. Whether it gives all is open. | draft | `cardinals/f-variable-prefixes` |
| [huge-one-extension](huge-one-extension/README.md) | Does one huge cardinal give what that last proof needs? | Almost: it gives everything except one longer row. Getting that row from a longer map asks for too much. | draft | `cardinals/f-rank-and-extensions` |
| [rank-and-extensions](rank-and-extensions/README.md) | Can rows be lengthened, or F be built by combining simpler tables? | A strong map hypothesis is equivalent to counting first moved points. Products, parts and quotients of the simplest tables cannot be enough. Rows from a huge cardinal get longer, and are still too short. | draft | `cardinals/f-rank-and-extensions` |

### Which part of F does the work? Finite arguments of 28 December

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [two-tests](two-tests/README.md) | Is the full interval condition in F needed? | A weaker principle with two tests already carries the main lower-bound construction. Two rows can conflict in a table of 54 elements. | draft | `cardinals/f-rank-and-extensions` |
| [compatible-rows](compatible-rows/README.md) | Do the two tests give compatible rows after choosing rows again? | Not always, on the same marks. F is rewritten as a condition on walks, with versions W_1, W_2 and so on by length. | draft | `cardinals/f-rank-and-extensions` |
| [stretched-probes](stretched-probes/README.md) | How far can a new choice of rows improve a table that passes W_1? | Some tables that pass W_1 cannot be repaired to pass W_2 or W_3 on the same marks. This says nothing on whether the general statement W_1 implies W_2. | draft | `cardinals/f-rank-and-extensions` |
| [strict-overlap](strict-overlap/README.md) | Does that obstruction survive on fewer marks? | No, it can be thinned away. Other failures may remain. W_1 implies W_2 stays open. | draft | `cardinals/f-rank-and-extensions` |
| [partial-domain-variants](partial-domain-variants/README.md) | How much of the interval between two marks can a row survive by elementary means? | A primitive recursive number of levels past the middle mark costs no more than P. A fixed fraction of the interval needs tables beyond every primitive recursive bound. Whether F follows with the last r levels exempt is open. | theorems: checked by a second reader, Theorem 2 assuming the block construction, a draft ([three reports](../../reviews/f-partial-domain/summary.md), all by the model of the writer); remarks on walks: draft | none, written in this repository |
| [common-endpoint](common-endpoint/README.md) | Can all tests be moved to one end level? | Yes for walks of one and two steps. In longer walks a remaining failure must return to an earlier mark. | draft | `cardinals/f-rank-and-extensions` |
| [returns](returns/README.md) | Can such returns be controlled at every length? | Partly. A large system gives F for n marks, or a named pattern of returns, or many different actions from few rows. | draft | `cardinals/f-rank-and-extensions` |
| [square-counterexample](square-counterexample/README.md) | Does a bound on the number of generators bound the number of levels? | No. Two generators give tables with any number n of levels from 4 on. F itself is not refuted by this. One section of thresholds.md is withdrawn in part, with the correction at its top. | the theorem that refutes the hoped-for bound: checked by a second reader (Claude) ([report](../../reviews/2026-12-31-claude-square-generators-counterexample-summary.md)). The rest: draft | `cardinals/f-rank-and-extensions` |

### Toward "F gives reflection for a huge cardinal", 29 December, in order of work

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [normality](normality/README.md) | Do the maps obtained from F give a normal measure of the kind a huge cardinal needs? | One list of measure questions realizes every pattern of answers. The goal stays open. | draft | `cardinals/f-rank-and-extensions` |
| [selector-lists](selector-lists/README.md) | What is needed to handle many choice functions at once? | This is equivalent to a weak stationary reflection statement, called W. | draft | `cardinals/f-rank-and-extensions` |
| [bounded-reflection](bounded-reflection/README.md) | Can W be reduced to something smaller? | Yes, to agreement at one point. | draft | `cardinals/f-rank-and-extensions` |
| [agreement](agreement/README.md) | Can that agreement be proved? | On bounded parts. The full inclusion is missing. | draft | `cardinals/f-rank-and-extensions` |
| [agreement-branches](agreement-branches/README.md) | What exactly is missing? | W is equivalent to a weak form of exactness with parameters. Trees without branches block one route. | draft | `cardinals/f-rank-and-extensions` |
| [common-parameter](common-parameter/README.md) | Can one parameter serve many lengths? | Yes for bounded sets of lengths, with a map that depends on the bound. | draft | `cardinals/f-rank-and-extensions` |
| [lift-barriers](lift-barriers/README.md) | Do bounded lifts give the full inclusion? | Not in general. The examples use other maps, not the original ones. | draft | `cardinals/f-rank-and-extensions` |
| [comparison-codes](comparison-codes/README.md) | Can the old answers be kept together along a chain of measures? | Yes: there is an increasing chain in the Mitchell order below the measure in question. | draft | `cardinals/f-rank-and-extensions` |
| [upper-seeds](upper-seeds/README.md) | How few tests are left? | One fine measure handles many choice functions. A single further choice function tests what remains. | draft | `cardinals/f-rank-and-extensions` |
| [normal-cut](normal-cut/README.md) | Can the order type be kept while the measure is made fully normal? | Yes. Its bounded parts show almost hugeness. One list tests the rest. | draft | `cardinals/f-rank-and-extensions` |
| [answer-set](answer-set/README.md) | How close is the set of answers to what is wanted? | It can be made stationary in a weak outside sense. The last step is open. | draft | `cardinals/f-rank-and-extensions` |

All eleven folders depend on the earlier, unverified interpretation of set theory in F. Even W would not finish the argument: a measure that is normal for all choice functions at once is a further step.
