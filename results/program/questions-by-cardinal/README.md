> **Provenance.** Imported 2026-12-31. Source: branch cardinals/program-questions, commit 54647c2d617d, path jobs/2026-12-26-cardinals-program-questions/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: open. Changes at import: 15 links remapped, 1 link to unpublished material reduced to text, 1 reference to unpublished material cut, 1 link pointed to the public criteria. Not peer reviewed.

# Which large cardinals have a finite analogue of the Laver period problem?

Research questions for the large cardinals project · 26 December 2026

**Can we find several short questions about ordinary finite objects whose answers have substantially different large-cardinal strengths?** For each one, which interaction accounts for the strength? In the Laver example, embeddings act on one another. Left distributivity and the cyclic successor rule $a * 1 = a+1$ determine a table of size $2^n$ for each $n$. The hard question (LT) is whether the first-row periods are unbounded as $n$ grows.

## Where to look

| Part of the hierarchy | First question to investigate |
| --- | --- |
| [Weakly compact](#weakly-compact) | What makes local choices fit together along a whole tree? |
| [Erdős and Ramsey](#erdős-and-ramsey) | Can one set stay homogeneous as its own elements generate tests of new arities? |
| [Measurable and Mitchell order](#measurable-and-mitchell-order) | Can the answer to a matching problem become the bound for the next one? |
| [Strong](#strong) | What can two simultaneous choices force that two independent choices cannot? |
| [Woodin](#woodin) | Can a winning strategy give up information when its moves generate its future tests? |
| [Superstrong](#superstrong) | What happens when an operation determines its own cutoff? |
| [Strongly compact](#strongly-compact) | Can local choices on overlapping sets be combined without a largest set? |
| [Supercompact](#supercompact) | Can the combined answer also agree with many locally preferred answers? |
| [Extendible](#extendible) | Can a copy carry the operation for constructing further copies? |
| [Vopěnka](#vopěnka) | What forces two different members of a family to become comparable? |
| [Huge at a fixed order](#huge-at-a-fixed-order) | Can a fixed number of simultaneous changes of scale support arbitrarily many iterations? |

**Where I'd start.** For a concrete experiment, try first matches at a measurable cardinal or shared choices at a strong cardinal. For a fresh comparison, try strongly compact and supercompact on the same trees. For a different kind of finite object, try the Woodin games.

I chose familiar hypotheses where a successful calibration could leave a substantial gap to the [known examples](#which-strengths-are-already-represented). I grouped nearby variants when a change to one rule might separate them. The list assigns no precise consistency rank to strong compactness.

## Ask these questions in order for each hypothesis

1. **Has someone already done it?** Specify the theory $T$ first. Is there a natural finite statement equivalent over a stated base to its consistency or arithmetic soundness? Search both by cardinal and by the proposed operation, including consequences of the hypothesis far from its definition. Give the actual statement, theorem number, directions proved, base theory and proof status. Does checking a witness require an infinite ambient object or an external standard of adequacy? If there is a satisfactory example at this strength, record it as a benchmark and move to a different gap.
2. **What mathematics does the hypothesis enable?** Collect several genuinely different relationships among objects. What can be composed, copied, projected, chosen simultaneously or reused? Which step would fail for weaker objects? An application of the cardinal can be a better starting point than its definition.
3. **Which relationships survive in finite objects?** For each promising one, try a restriction, quotient or new combinatorial realization. Give the whole finite rule and a small example. What would someone studying it independently ask about periods, stabilization, minimum size, or the length of a game? Prefer a statement such as $\forall k\,\exists w\,D(k,w)$ with a primitive recursive check. A universal finite assertion is also welcome.
4. **What explains the surprising behavior?** Point to the rule carrying the original relationship. Remove it and solve the easier problem if possible. Can elementary counting, ordinary Ramsey thinning or a familiar ordinal descent explain the full version too? Inspect what is supplied for free. Reconstructing a universe in a proof is legitimate. Requiring the puzzle to supply arbitrary predicates, witnesses, collection and correct arithmetic builds the desired conclusion into the task.
5. **For every surviving principle $F$, how strong is it?** How strong a theory $L$ can we reach by proving $\mathrm{PA}\vdash F\to\operatorname{Con}(L)$? Can we recover uniform arithmetic soundness as well? What is the weakest identified theory $U$ proving *all* of $F$? Does the upper proof use a stronger axiom as $k$ grows? Which implications to and from the nearest known principles can we prove or rule out? [Tests for a new strength](#how-to-recognize-a-new-strength) are below.

## Which strengths are already represented?

Write $C(T)=\operatorname{Con}(T)$ and $R(T)=\operatorname{RFN}_{\Sigma^0_1}^{\rm arith}(T)$. The latter says uniformly that a $T$-proof of a numerical existential assertion with a bounded check yields a genuine witness. It implies $C(T)$. Throughout, a named cardinal as a theory means ZFC plus existence of one such cardinal unless specified otherwise.

- **Laver periods.** Write $T_H$ for ZFC with a separate existence axiom for each standard positive order of hugeness. Witnesses may vary. [Hu's preprint, Theorem A](https://hexagonmath.org/pdf/2612.03816v1) gives, over PA, $\mathrm{LT}\leftrightarrow R(\mathrm{ZF}+\mathrm{WA}_0)\leftrightarrow R(T_H)$. Laver proved LT from the stronger rank-into-rank axiom I3. The single axiom “for every $n$ there exists an $n$-huge cardinal” also suffices. Its quantifier ranges over the model's natural numbers, unlike the separate axioms of $T_H$. Set aside another route to the full scheme unless it isolates a different strength.
- **Friedman's finite functions.** In Proposition B, a suitably decreasing assignment of functions on finite sets of $k$-tuples yields a function with at most $k^k$ distinct regressive values on an arbitrarily large grid. Let $S$ be ZFC with separate existence axioms for each positive finite degree of subtlety, and let $S^+$ use one internal universal quantifier. [Friedman, Annals 1998](https://annals.math.princeton.edu/articles/13028), [Theorems 3.14, 4.18 and 5.91](https://www.maths.tcd.ie/EMIS/journals/Annals/148_3/friedman.pdf), gives $S^+\vdash B$ and $\mathrm{ZFC}\vdash B\to C(S)$. The introduction conjectures the stronger 1-consistency equivalence. Leave the finite subtle hierarchy and its close variants as comparisons.
- **Other Friedman results worth checking first.** [FOM 216, Theorem 3](https://fomarchive.ugent.be/2004-June/008250.html) announces a finite equivalence with consistency of the finite Mahlo scheme. [FOM 406, Theorem 3.2](https://www.fomarchive.ugent.be/2010-March/014488.html) announces a finite tower principle between Ramsey and measurable consistency. [FOM 761, §6](https://fomarchive.ugent.be/2017-April/020444.html) announces a finite greedy construction at $C(\mathrm{HUGE})$. Check the exact theories, corrected formulations and complete proofs before using these claims. The [prior-art review, §§B3–B4][prior] documents problems with several related formulations. Keep Mahlo as a comparison and ask specifically what remains open at the two ends of the Ramsey–measurable interval.
- **Delayed deletion (DD).** The [integrated guide, §2][guide] identifies the old commuting-square principle $P$ with DD and gives $\mathrm{LT}\Rightarrow\mathrm{DD}$. Neither a reversal nor a separation over PA has been established in the project. The proposed reflection lower bounds need review. Keep DD as a comparison until its strength is better understood.

## Questions by cardinal

Each section starts with a literature question. The ideas after it are experiments to try if a gap survives. The infinite characterizations below are starting points for that search.

### Weakly compact

1. **Prior work.** Between the Mahlo and subtle comparisons, is there a finite tree, graph or compactness theorem calibrated specifically to one weakly compact cardinal? Compare the [tree, partition and compactness characterizations](https://jdh.hamkins.org/wp-content/uploads/2015/05/Weakly-compact-embedding-property-CMU-2015.pdf) and Friedman's [tree insertion problems](https://fomarchive.ugent.be/1998-March/001512.html).
2. **Experiment.** At an inaccessible $\kappa$, weak compactness guarantees a cofinal branch through every tree of height $\kappa$ with levels of size below $\kappa$. Can the choices themselves determine which restrictions must agree next? How long can incompatible partial colorings survive repeated tests on overlaps? A finite tree with a last nonempty level already has a branch to that level. Identify precisely what prevents that trivial solution.
3. **Bounds.** Can one recover the consistency of a weakly compact cardinal? For the upper bound, try one weakly compact cardinal, then test whether a Mahlo or even an inaccessible cardinal suffices. Compare any weaker result with the finite-order Mahlo work.

### Erdős and Ramsey

1. **Prior work.** Does an arithmetic principle isolate $\omega$-Erdős or Ramsey strength? Check [Wilson on Erdős cardinals](https://arxiv.org/pdf/1807.02207), [Gitman on Ramsey-like embeddings](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/ramseylike-cardinals/2DA3A9DBB58192B78025E950E9601742), the [flipping literature][flip] and FOM 406. Which results give just one side?
2. **Experiment.** In the partition picture, one set works for every finite arity, with the color allowed to vary by arity. Compare a set of order type $\omega$ with one of size $\kappa$. Can substitutions among indiscernibles preserve previously computed answers as those answers generate higher-arity questions? If the finitely many tests and their arities are fixed in advance, one can apply the ordinary finite Ramsey theorem repeatedly. What breaks that argument?
3. **Bounds.** Can one separate these two targets, or Ramsey from measurable, by varying whether a successful set can supply all the parameters for the next round? Does either variant get beyond the subtle benchmark?

### Measurable and Mitchell order

1. **Prior work.** Does any refinement of FOM 406 reach one measurable exactly? Compare normal measures, filter games, diagonal agreement and Friedman's positive classes in [the first-match survey][flip]. Has anyone calibrated a finite operation to the Mitchell order, where $U\mathrel{\triangleleft}W$ means $U$ belongs to the ultrapower by $W$?
2. **Experiment.** Compare diagonal intersection, interchanging two iterated choices, and reusing a successful choice as the bound for another. In a bit matrix, take the first column matching a pattern at the inspected positions. When equalities of earlier answers generate more positions, does that same column still win? Can these equalities generate the partitions needed to make a regressive choice constant? Can the operation itself force a match to exist?
3. **Bounds.** Separate one measurable, order at least two, and the scheme with a separate $\exists\kappa\,(o(\kappa)\ge r)$ for every positive standard $r$. Can a single normal measure supply finite witnesses for every requested size? Can reuse recover an internal measure in an ultrapower? Test the [column swap and cut-and-singleton construction, §§7–8][mitchell] before relying on the draft reflection argument in §6.

### Strong

1. **Prior work.** Is there a finite reversal for a single strong cardinal using [Wilson's bounded projections](https://arxiv.org/pdf/1907.00284), [product structural reflection, Theorem 1.22][patterns], or coherent families of measures? Compare the project's [extender selectors, §§1–6][selectors].
2. **Experiment.** A strong embedding can have a target containing a prescribed rank. An extender records compatible answers on different coordinate sets. Can one finite copy preserve two rows of answers when the first witness determines which part of the second row to inspect? Compare one row, two independent copies, and two rows sharing a copy. When does the shared choice first change the answer?
3. **Bounds.** Can one strong cardinal prove arbitrarily long runs, and do they imply more than measurable or finite Mitchell strength? Check [why finite predecessor sets are too easy][three] and [why full Boolean closure forces restriction in the unary example, §5][root]. Does the operation generate useful new tests between those extremes?

### Woodin

1. **Prior work.** Compare [local product reflection, Theorem 1.28][patterns], [Steel's flipping lemma 2.1](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf), and [Taranovsky's finite games, Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html). Can adequacy of the finite tests be decided inside the problem? Check additional measure hypotheses and the differences among one Woodin, each fixed finite number, infinitely many Woodins, and projective determinacy in [the review, §§A1–A4][prior].
2. **Experiments.** Can a family of choices preserve a supplied coloring below one common bound as the tested region grows? Separately, a flip reverses well-foundedness of suitable towers while respecting prefixes. In a game that is easy with full information, can a winning strategy forget part of the history? Can two histories meeting exactly the same present demands become distinguishable when the witnesses themselves generate the next demands?
3. **Bounds.** Can the colored version distinguish a Woodin from a strong cardinal? For games, which precise determinacy or Woodin theory suffices and which can be recovered? Try deleting the measure interaction. The [strategy calculations, §6][games] explain why ordinary projection and intersection lose the distinction. Long descent alone could have a much weaker explanation.

### Superstrong

1. **Prior work.** What does [higher superstrongness][huge] give for a **single** image cutoff? Check [Van Name, §9 and Problem 10.2][van] and the [comparison of schemes, §§1–2][root] before varying a Laver table.
2. **Experiment.** Compare a target containing a preassigned $V_\theta$ with one containing $V_{j(\kappa)}$, where $\kappa$ is the critical point. Can the first change of an operation determine the entire region on which another operation must agree? Can the resulting restrictions be reused? Test whether every composite just reduces to a decreasing list of generators.
3. **Bounds.** Can one superstrong cardinal handle unbounded finite complexity while keeping only one image cutoff? Does the reversal see the dependence of the cutoff on the map, or merely strongness? If the number of images grows, compare immediately with LT.

### Strongly compact

1. **Prior work.** Are there finite consistency or reflection results using filter extension, compactness of infinitary logic or the [strong tree property][trees]? Compare [fine ultrafilters and covers of the pointwise image](https://www.logic.univie.ac.at/2020/Yair_Hayut_research_seminar_2020_03_05.pdf).
2. **Experiment.** Replace the linearly ordered levels of a tree by overlapping sets of coordinates. Each set carries a short list of allowed bit assignments, compatible under restriction. What operation on the lists forces one global choice? Try joining assignments on overlaps and using disagreements to choose the next overlap. A largest domain makes the problem trivial. For a counterexample to pairwise checks, ask for three bits that differ on every pair. Any two demands agree on some assignment, but all three cannot hold.
3. **Bounds.** Does a fine $\kappa$-complete ultrafilter suffice without normality? Fineness says each specified coordinate is included almost everywhere. Does a reversal recover filter extension or only a weak compactness phenomenon?

### Supercompact

1. **Prior work.** On the same trees, check the [super tree property and ineffable branches][trees], [normal fine measures](https://www.math.ucla.edu/~ineeman/uflc.pdf) and [structural reflection][patterns]. Has the difference from strong compactness already been made into a finite problem?
2. **Experiment.** Mark one preferred answer on each domain. At the infinite level an ineffable branch agrees with the preferences on a stationary set of domains. Can a finite rule generate new domains from disagreements and still force repeated exact matches? Normality makes a function choosing a member of each nonempty sample constant on a measure-one set. Can one detect that effect while ruling out the trivial sample of the entire ground set? As a separate approach, can one fixed [Laver function](https://arxiv.org/abs/math/0211419) anticipating many targets under different embeddings inspire a finite prediction rule that resists simple enumeration?
3. **Bounds.** Is normality used essentially in the upper proof? Can a reversal recover it from the matches? Compare both finite variants over PA. If one reduces to the other, what does the reduction lose about the local preferences?

### Extendible

1. **Prior work.** Compare [structural reflection][patterns], [Van Name's truncated embedding algebras][van] and [Bagaria–Goldberg, Corollary 2.4 and Theorem 2.5](https://math.berkeley.edu/~goldberg/Papers/ReflectingMeasures.pdf). Bagaria and Goldberg's 1- and 2-reflecting measures suggest a direct comparison of supercompactness with extendibility. Is there a finite theorem at the strength of one extendible cardinal?
2. **Experiment.** An extendibility embedding maps a rank into another rank and moves its critical point beyond the source height. Can the image of a finite copy carry the very operation that made it? Try restricting a copy, copying the restriction, and comparing with restriction after copying. How many nested copies can preserve a marked discrepancy? Compare [square-root descent, §§3–4][root], whose motivation uses stronger hypotheses.
3. **Bounds.** Can extendibility alone give arbitrary depth? Does the rule need more than the closure available from supercompactness? Identify any step that quietly assumes a self-embedding.

### Vopěnka

1. **Prior work.** Which finite comparability results reach a [Vopěnka cardinal, Definitions 1–3](https://arxiv.org/pdf/1003.4707)? Check separately the proper-class principle, its definable versions and [weak Vopěnka](https://arxiv.org/abs/1907.00284).
2. **Experiment.** At a Vopěnka cardinal $\kappa$, every family of $\kappa$ structures in $V_\kappa$ in the specified language contains distinct members with an elementary embedding from one to the other. Can a natural operation generating finite graphs or algebras force a comparable pair under a meaningful weaker map? How long can the process avoid one? Full elementary embeddings between finite structures give only isomorphisms. Arbitrary cycles of distinct lengths already defeat comparability by graph embeddings.
3. **Bounds.** Does a finite termination proof use anything beyond an ordinary well-quasi-order? Can variation across the family force a lower bound beyond one extendible cardinal?

### Huge at a fixed order

1. **Prior work.** Check [sequential exact structural reflection][huge], higher Chang transfer, [the Friedman comparisons][prior] and [Van Name][van]. Does any finite theorem distinguish **one huge** or **one 2-huge** from the scheme of all finite orders?
2. **Experiment.** Hugeness gives closed substructures meeting several initial segments in prescribed order types. Can the same selected elements be inputs at one scale and outputs at another? Keep the number of scales fixed and increase the number of uses. Freely selected rows in [simultaneous filtering][filter] admit an elementary construction. What changes when every answer must itself handle new challenges in both roles?
3. **Bounds.** Can one fixed order give every number of passes, for DD or a different rule? In DD each mask filters a list. The mask that answers a challenge must itself belong to the collection. The [generated-filter draft][generated] gets $h+1$ passes from almost $h$-hugeness, so the hypothesis still grows. For DD, compare the independent [orbit-splitting route back to LT][orbit]. A proof for one extra pass matters here if it explains how to repeat the step without increasing the order.

## How to recognize a new strength

The ideal result is $\mathrm{PA}\vdash F\leftrightarrow R(T)$ for a previously unrepresented $T$, or a precise consistency equivalence. A narrow interval can already answer the main question. Here is a concrete test for a candidate aimed between Friedman's $B$ and LT.

| Try to prove | What it would settle |
| --- | --- |
| $\mathrm{PA}\vdash F\to C(S^+)$ | If $S^+$ is consistent, PA cannot prove $B\to F$. Otherwise $S^+$, which proves $B$, would prove its own consistency. |
| $T_H\vdash F$ | If $T_H$ is consistent, PA cannot prove $F\to\mathrm{LT}$. Otherwise $T_H$ would prove LT and hence its own consistency by Hu. |
| $\mathrm{PA}\vdash\mathrm{LT}\to F$ and $\mathrm{PA}\vdash F\to B$ | Together with the two exclusions, these give strict implications over PA. For a $\Pi^0_2$ principle, the first follows from the preceding upper proof by formalizing instantiation and applying $R(T_H)$. |

For a $\Pi^0_2$ candidate there is a particularly useful pair of goals. Prove $T_H\vdash F$ and $\mathrm{PA}\vdash F\to R(S^+)$. Then $R(S^+)$ supplies $B$ by the same instantiation argument, since $B$ asks for a sufficiently large finite size for each pair of parameters, with all assignments at that size checkable by finite search. This places $F$ strictly between the examples under the consistency assumptions above, even before identifying its exact strength.

Substitute the nearest available comparisons for a different region. A lower bound at $C(S)$ alone leaves a gap to $C(S^+)$. An upper proof of each standard instance separately can leave the universal assertion open. A very large first example settles neither issue. See the [consistency-gap note][gaps].

**What to record about each candidate.** Give the closest prior theorem, the short standalone problem, one worked instance and the result of deleting the distinctive rule. List proved lower and upper implications with their bases, separate conjectures from proofs, and name the first unresolved step. If the idea collapses, keep the counterexample.

## Program notes

This agenda draws on the [original research map][map], the [project's criteria][method], the [December 25 overview][start] and the [integrated guide][guide]. References to project drafts identify arguments to check. The questions above make no claim of priority or of a complete literature search.

[prior]: ../../../literature/woodin-hugeness/woodin-hugeness-prior-art.md
[guide]: ../early-guides/cardinals-summary.md
[flip]: ../../../literature/first-matches/first-matches-literature.md
[mitchell]: ../../measurable/first-matches/mitchell-order-research.md
[patterns]: https://arxiv.org/pdf/2210.07120
[selectors]: ../../strong/extender-selectors/extender-selectors.md
[three]: ../../strong/three-points/three-points-and-directed-families.md
[root]: ../../laver/root-descent/large-cardinals-and-root-descent.md
[games]: ../../woodin/integrating-strategies/integrating-strategies.md
[huge]: https://arxiv.org/pdf/2106.01462
[van]: https://arxiv.org/pdf/1812.02761
[trees]: https://www.lacl.fr/~lfontanella/papers/JSL2014.pdf
[filter]: ../../laver/simultaneous-filtering/filtering-and-flipping.md
[generated]: ../../delayed-deletion/upper-bound-attempts/DD-generated-filters.md
[orbit]: ../../delayed-deletion/orbit-splitting/README.md
[gaps]: ../consistency-strength-gaps/RESEARCH.md
[map]: ../early-guides/laver-large-cardinal-research.md
[method]: ../../../method/criteria.md
[start]: ../early-guides/START-HERE-large-cardinals-and-finite-principles.md

