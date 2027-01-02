# The principles

Written by Claude (claude-opus-5-6) on 2026-12-31 from the 31 pages in this folder. Not peer reviewed.

Checked against the pages by a second reader, Claude (claude-opus-5-6), 2027-01-01: 0 corrections.

Each page here states one principle about finite objects, tells where it came from, and lists what is known about its strength. What "finitary principle" and "strength" mean is explained in [definitions/finitary-principle.md](../definitions/finitary-principle.md).

There are 31 pages: 29 on principles of this project, and 2 on questions from the literature. One project page, JI, is about a countably infinite object and is there for comparison.

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `98842fc4` and their build records. Not peer reviewed.

## How to read the tables

- **Code** is a short name for the principle. The codes **PS** (Partial Swaps) and **A** (A Family of Arrows) were assigned by Claude for this repository, not by the sources. The sources call Partial Swaps P, and use A only with an index.
- **Tied to** names the large cardinal notion that the principle came from or was aimed at. It is not a claim about strength. Several principles turned out much weaker than their origin.
- **Above** is the best assumption listed on the page that suffices to prove the principle. **Below** is the strongest consequence listed there. The strength of the principle lies between the two.
- **Con(T)** says that the theory T proves no contradiction. **R(T)** says more: whenever T proves that a mechanical search succeeds, it does succeed.
- **PA** is Peano arithmetic. **ZFC** is the usual set theory.
- **T** is ZFC with the [finite subtlety scheme](../definitions/finite-subtlety-scheme.md): for each standard number d, an axiom that there is a d-subtle cardinal. These cardinals lie far below measurable ones.
- **Status** is the status of the bounds in the row, in the words defined in [AGENTS.md](../AGENTS.md#status-words). "Draft" means an argument on paper by an AI system, not independently checked. "Checked by a second reader" means by an AI system; [the index of reviews](../reviews/INDEX.md) lists the reviews made here. The [build record](../lean/README.md#build-state) identifies the revision for each Lean-checked result.
- The principles themselves are open unless the row says otherwise: no proof from ZFC alone and no refutation is known here.

The pages give the sources, the exact base theories and the weaker bounds. How many quantifiers each statement has, and which ones build pieces of a model, is listed in [complexity and kind](../method/complexity-and-kind.md).

## Project principles

### Full-Domain Triples and its relatives (huge cardinals)

| code | name | tied to | best bounds in one line | status | page |
|---|---|---|---|---|---|
| F | Full-Domain Triples | [huge](../definitions/huge.md) and [2-huge](../definitions/n-huge.md) | Above: one [almost 2-huge](../definitions/almost-2-huge.md) cardinal, or a weaker rank hypothesis. Below: R(ZFC + an [almost huge](../definitions/almost-huge.md) cardinal), and more. In Lean, above: one measure of 2-huge type; below: R(ZFC + a [diagonal Mahlo](../definitions/diagonal-mahlo.md) iteration). The [union of all finite stages](../lean/cardinals/STAGE-BOUNDS.md) is Lean-checked at `a170965d`. | checked by a second reader: the upper bound on paper, with the tree construction it assumes, the growth of the tables, and the comparison with LT, which assumes a theorem from Hu's preprint. draft: the lower bound on paper. The two Lean bounds are Lean-checked | [f.md](f.md) |
| Q | Marked Quadruples | [2-huge](../definitions/n-huge.md) | Above: one 2-huge cardinal. Q implies F, so it has every lower bound of F. | the upper bound in Lean's form, and Q ⇒ F, are Lean-checked. checked by a second reader: the upper bound on paper, the growth of the tables, and the comparison with LT, which assumes a theorem from Hu's preprint. The rest is draft | [q.md](q.md) |
| PF | Partial Functions | the same as F | Equivalent to F over PA. | the equivalence is checked by a second reader (AI, [summary](../reviews/2026-12-31-claude-pf-equivalence-alone-summary.md)); the bounds are draft | [pf.md](pf.md) |
| FC | Expression Colors | the same as F | Equivalent to F over PA. | checked by a second reader ([summary](../reviews/fc-to-f-in-pa/summary.md)). The [equivalence with F](../lean/cardinals/EXPRESSION-COLORS.md) for ordinary natural numbers is Lean-checked at `98842fc4`. | [fc.md](fc.md) |
| P | Bare Triples | [huge](../definitions/huge.md) | Provable by elementary means, so it has no large cardinal strength. | checked by a second reader: the construction, assuming parts of earlier notes that are drafts. draft: that the proof can be carried out in Peano arithmetic | [p.md](p.md) |

### Replay Windows and its relatives (Woodin cardinals)

| code | name | tied to | best bounds in one line | status | page |
|---|---|---|---|---|---|
| RW | Replay Windows | [Woodin](../definitions/woodin.md) | Above: [infinitely many Woodin cardinals](../definitions/infinitely-many-woodins.md). Below: Con(ZFC + one Woodin cardinal). | checked by a second reader: the upper bound on paper, and the [comparison of all fixed depths together with projective determinacy](../reviews/2026-12-31-claude-rw-fixed-depths-projective-determinacy-summary.md). [The later lower bound on paper](../reviews/rw-coded-woodin/summary.md) gives Π⁰₂ soundness, checked by a second reader assuming Koellner and Woodin, Theorem 6.10. The original proof is draft. Lean-checked: the upper bound for the ordinary numbers. The [formal derivation](../lean/replay-windows/steel/DERIVATION.md) is Lean-checked at `d76841c3`. The lower bound holds **only with a theorem of Koellner and Woodin as an unproved hypothesis** | [rw.md](rw.md) |
| ET | Extremal trees, also Conflicting Trees | the same as RW | Equivalent to RW over PA. | checked by a second reader: the equivalence and the upper bound. The lower bound is draft | [et.md](et.md) |
| 3Q | Three Questions | the same as RW | Equivalent to RW over PA. | checked by a second reader: the equivalence and the upper bound. The lower bound is draft | [3q.md](3q.md) |
| FP | Finite pile | the same as RW | Equivalent to RW over PA. | checked by a second reader: the equivalence and the upper bound. The lower bound is draft | [fp.md](fp.md) |
| S | One public game | the same as RW | ZFC proves it. It is a control: it shows which rule RW needs. | checked by a second reader, assuming Martin's published Borel determinacy theorem | [s.md](s.md) |
| PS | Partial Swaps, also Moving words | [virtually Woodin](../definitions/virtually-woodin.md), much weaker than Woodin | Above: ZFC + [0♯](../definitions/zero-sharp.md). Equivalent over ZFC to the consistency of ZFC with the scheme "at least m virtually Woodin cardinals", one axiom for each standard m. One failed finite search would refute it. Not a relative of RW. The sources call it P. | checked by a second reader (AI), assuming published theorems ([summary](../reviews/2026-12-31-claude-ps-virtually-woodin-summary.md), and [summary for Moving words](../reviews/2026-12-31-claude-moving-words-virtually-woodin-summary.md)) | [partial-swaps.md](partial-swaps.md) |
| BM | Boolean matrix copies | [Woodin](../definitions/woodin.md) | Above: one Woodin cardinal. Equivalent over PA to the consistency of a class theory with a [weak form of the Vopěnka principle](../definitions/ord-is-woodin.md). Line stopped: too close to a model of set theory in disguise. | draft | [bm.md](bm.md) |

### Jumps and words (Vopěnka and supercompact cardinals)

| code | name | tied to | best bounds in one line | status | page |
|---|---|---|---|---|---|
| UNF | Unique normal forms | [Vopěnka](../definitions/vopenka.md) | Above: one Vopěnka cardinal. Below: reflection for ZFC with [proper classes of strong and of Woodin cardinals](../definitions/strong-and-woodin-classes.md). | checked by a second reader: both bounds, each assuming a published theorem. The [reduction from Deletion](../lean/cardinals/DELETION.md) for ordinary natural numbers is Lean-checked at `98842fc4`. | [unf.md](unf.md) |
| D | Deletion (not delayed deletion DD) | [Vopěnka](../definitions/vopenka.md), by way of UNF | Above: one Vopěnka cardinal. Below: Π⁰₂ reflection for ZFC with, for each standard d, at least d [supercompact](../definitions/supercompact.md) cardinals, conditional on earlier drafts. D implies UNF. | draft; the lower bound is checked by a second reader, assuming earlier drafts ([report](../reviews/2026-12-31-claude-deletion-lower-supercompact-summary.md)). The [implication to UNF](../lean/cardinals/DELETION.md) for ordinary natural numbers is Lean-checked at `98842fc4`. | [deletion.md](deletion.md) |
| JI | One infinite jump system (not a finite statement) | [Vopěnka](../definitions/vopenka.md) | Above: one Vopěnka cardinal. JI implies UNF. | draft | [ji.md](ji.md) |
| BJ | Blocks of Copying Jumps | [supercompact](../definitions/supercompact.md) | Above: one Vopěnka cardinal, by way of a hypothesis on iterated supercompactness. Below: nothing known. | upper bounds checked by a second reader (AI), the one from a Vopěnka cardinal assuming a published theorem ([summary](../reviews/2026-12-31-claude-bj-upper-vopenka-summary.md)); lower bound open | [bj.md](bj.md) |
| GW | Greedy Words, with m intervals | [Vopěnka](../definitions/vopenka.md) | Above: m Vopěnka cardinals. Below: Con(ZFC + m−1 Vopěnka cardinals). | Draft on paper. The [implication from the family property](../lean/cardinals/GW-CARDINALS.md) is Lean-checked at `d76841c3`. checked by a second reader (AI): the equivalence with its other forms ([summary](../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md)) | [gw.md](gw.md) |

### Copying and prices (strongly compact and supercompact cardinals)

Drafts show that all five need less than the cardinals they were aimed at.

| code | name | tied to | best bounds in one line | status | page |
|---|---|---|---|---|---|
| EC | Rank Exact and Cover | [supercompact](../definitions/supercompact.md) (Exact), [strongly compact](../definitions/strongly-compact.md) (Cover) | Above: R(T). Below: Con(T). | checked by a second reader: the upper bound over ZFC, assuming published theorems. draft: the lower bound | [ec.md](ec.md) |
| XM | Crossed Matchings | the same two | Above: R(T). Below: Con(T). | checked by a second reader: for 2k+1 marks, one (2k+1)-ineffable cardinal suffices, assuming published theorems. draft: R(T) suffices, and the lower bound | [xm.md](xm.md) |
| CS | Common-Source Copies | the same two, by way of EC | Above: an inaccessible cardinal with the [regressive ω-Erdős property](../definitions/omega-erdos.md). Below: Con(T). | checked by a second reader: the upper bound. draft: the lower bound | [cs.md](cs.md) |
| PV | Private Team Prices | [strongly compact](../definitions/strongly-compact.md) | Above: R of a [scheme of finite degrees of compactness](../definitions/finite-degree-compactness.md). Below: Con(T). | checked by a second reader: the upper bound. draft: the lower bound | [pv.md](pv.md) |
| SH | Shared Team Prices | [supercompact](../definitions/supercompact.md) | Above: R of the [matching scheme with normal measures](../definitions/finite-degree-compactness.md). Below: Con(T). SH implies PV. | checked by a second reader: the upper bound and SH implies PV. draft: the lower bound | [sh.md](sh.md) |

### Questions around the Laver tables

The Laver tables are finite multiplication tables that come from [rank-into-rank](../definitions/rank-into-rank.md) embeddings. LT is a statement about them; see the literature section below.

| code | name | tied to | best bounds in one line | status | page |
|---|---|---|---|---|---|
| DD | Delayed deletion | rank-into-rank, by way of LT | Above: LT. Below: R(ZFC + [stationary partitions in every finite arity](../definitions/stationary-partitions.md)); this bound stays a draft after a [reading here](../reviews/2026-12-31-claude-dd-lower-stationary-partitions-summary.md), because it rests on a preprint not checked here. Whether DD gives LT back is open. | draft; checked by a second reader: LT implies DD, and, assuming a published theorem of Freund, DD implies R(PA) ([report](../reviews/2026-12-31-claude-dd-laver-upper-pa-lower-summary.md)) | [dd.md](dd.md) |
| D₂ | Square-root descent | [rank-into-rank](../definitions/rank-into-rank.md) | Above: LT. Below: very fast growth, but no consistency bound. | checked by a second reader: the upper bound from LT and the growth bounds ([report](../reviews/2026-12-31-claude-root-descent-bounds-summary.md)). open: a lower bound in consistency strength | [root-descent.md](root-descent.md) |
| Conjecture F (not the F above) | Simultaneous filtering of Laver rows | [huge](../definitions/huge.md) | No strength is claimed. One of two inclusions has a paper proof. | open; the one inclusion is draft | [laver-filtering.md](laver-filtering.md) |

### Others

| code | name | tied to | best bounds in one line | status | page |
|---|---|---|---|---|---|
| LP+ | Leftmost Paths, two grids plus | [measurable](../definitions/measurable.md) | Above: [two measurable cardinals with a Ramsey cardinal above](../definitions/two-measurables-and-a-ramsey.md). Below: R(ZFC + one measurable cardinal). | checked by a second reader: both bounds, assuming parts of an earlier note that is a draft and, for the upper bound, published theorems of Martin | [lp-plus.md](lp-plus.md) |
| A | A Family of Arrows | [measurable](../definitions/measurable.md) | Above: an infinite increasing sequence of measurable cardinals. Below: R(ZFC + d measurable cardinals) for each standard d. Equivalent over PA to "for every d, L_d", where L_d is the game of LP+ with d grids and no extra entry. | draft; for each fixed level d, the equivalence of A_d and L_d and the bounds R(ZFC + d measurable cardinals) below A_(d+2) and above A_d are checked by a second reader, assuming the bounds for Leftmost Paths. The bound above the full question is checked by a second reader too, assuming a published theorem of Martin. The [fourth-mark difference bound](../lean/cardinals/FOURTH-DIFFERENCE.md) is Lean-checked at `d76841c3`. | [arrows.md](arrows.md) |
| CD | Bounded descent in Cᵢ terms | [measurable](../definitions/measurable.md) | Above: an inner model with a measurable cardinal, resting on a claim of Taranovsky. Below: nothing known. | draft; lower bound open | [cd.md](cd.md) |
| DS | Insertion on disjoint stars | [subtle cardinals of finite degree](../definitions/n-ineffable-and-n-subtle.md), by way of Friedman's work | Above: ZFC + [all degrees of subtlety in one axiom](../definitions/all-subtle-degrees.md). Below: Con(T); the source calls this a proposed reduction. | checked by a second reader: the upper bound, assuming a published theorem of Friedman. draft: the lower bound | [ds.md](ds.md) |

## Literature principles

These two are not ours. They have pages because the project measures its own principles against the Laver tables. More known principles are reviewed in [literature](../literature/README.md).

| code | name | tied to | best bounds in one line | status | page |
|---|---|---|---|---|---|
| LT | The Laver period statement | [rank-into-rank](../definitions/rank-into-rank.md) | Above: the rank-into-rank axiom I3 (published, Laver). A 2026 preprint by Boyang Hu claims that LT is equivalent over PA to R(ZFC + [all finite degrees of hugeness](../definitions/finite-hugeness-scheme.md)). | draft here: this project has not verified the preprint | [lt.md](lt.md) |
| L2 | Periods of rows one and two, a question of Dmitriy Volynkin | the Laver tables | None known in either direction. | open | [l2.md](l2.md) |

## Principles without a page

Some variants and candidates have write-ups but no page here. They are listed in [the results](../results/README.md). Candidates that failed are in [the history](../history/README.md).
