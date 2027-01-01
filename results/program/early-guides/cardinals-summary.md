> **Provenance.** Imported 2026-12-31. Source: branch cardinals/research-guide-and-manifest, commit 07c04853ff3b, path jobs/2026-12-25-cardinals-research-guide/cardinals-summary.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 110 links remapped, 9 links to unpublished material reduced to text, references to unpublished material cut, criteria passages restated, 2 links pointed to the public criteria. Not peer reviewed.

# How much large-cardinal strength survives in a finite operation?

**Integrated research guide · 25 December 2026**  
[Short introduction](START-HERE-large-cardinals-and-finite-principles.md)

**The project seeks several analogues of the Laver period theorem at different strengths.** The strongest lead is delayed deletion (DD). It takes two identities from the application of elementary embeddings and asks how many times a bit mask can filter a list before it empties. The central question is whether those two identities alone recover the full strength of unbounded Laver periods (LT). The notes give the forward implication $\mathrm{LT}\Rightarrow\mathrm{DD}$. **Both the reverse implication over PA and a strict separation remain open.**

One finding changes how to read the earlier notes. **The early commuting-square principle $P$ is DD.** The two lines of work use different language for the same finite objects. The early orbit estimates and proposed reflection proof therefore belong in the DD investigation. The stronger labeled principle $Q$ adds hypotheses.

| If you have time for one problem | First document | What would count as progress |
| --- | --- | --- |
| Reverse DD to LT | [Paired transports, §4 (12)](../../delayed-deletion/laver-reversal-attempts/DD-paired-transports.md#L155) | Compare two histories with different leading factors, keeping one witness fixed before either challenge arrives. |
| Establish a reliable lower bound | [Stationary partitions, §5](../../delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md#L166) | Check whether one move preserves every earlier record and still supports extraction of arithmetic witnesses. |
| Separate DD from LT | [Finite generation, §6](../../delayed-deletion/upper-bound-attempts/DD-generated-filters.md#L192) | Give a repeatable way to gain passes while keeping the large-cardinal assumption fixed. |
| Try a different cardinal | [Mitchell order, §10](../../measurable/first-matches/mitchell-order-research.md) or [Extender selectors, §10](../../strong/extender-selectors/extender-selectors.md) | Generate the tests needed by normality or shared copying from the operation itself. |
| Try a different mechanism | [Strategy integration, §6](../../woodin/integrating-strategies/integrating-strategies.md#L180) | Find histories indistinguishable by present demands that become distinguishable when they generate future questions. |

**Evidence.** Hu's result below is the external benchmark. Section links elsewhere report the arguments and computations in research drafts. I have not independently proved the drafts, formalized them in PA or rerun the numerical searches. “Open” describes the state of this project.

## 1. What makes a candidate interesting?

The standard is explained in the [December 24 research map](laver-large-cardinal-research.md) and in the [project's criteria](../../../method/criteria.md). The hypothesis should enable some relationship, and the finite operation built from it should consume its own results. Natural questions then concern repetition, growth, or whether the process settles down. The upper bound is a proof from stated hypotheses. The lower bound is a derivation, over a weak base theory, of consistency or soundness from the finite statement.

The best diagnostic is to remove the distinctive rule. In DD, dropping the first-deletion constraint makes every length easy. In several graph drafts, removing the operation associated with the large cardinal still leaves enough general machinery to interpret ZFC. The second outcome warrants a different question about the underlying operation. It is legitimate to reconstruct models in the proof. Requiring the puzzle itself to supply witnesses, arbitrary predicates, collections and correct arithmetic in advance obscures the source of its strength. See [First hits and partners, §9](../../strong/first-hits-and-partners/first-hits-and-partners.md#L243) alongside [the criteria](../../../method/criteria.md).

### The benchmark

In the classical table of size $2^n$, cyclic successor and left distributivity determine multiplication.

$$
a*1=a+1,\qquad a*(b*c)=(a*b)*(a*c).
$$

LT says that the least periods of row 1 are unbounded. Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection for $T$. Whenever $T$ proves an existential numerical assertion with a bounded check, a genuine witness exists. This implies consistency. Let $T_H$ be ZFC with a separate existence axiom for each standard finite order of hugeness $n\ge1$. Witnesses can differ.

[Boyang Hu, *Classical Laver tables and the Wholeness Axiom*, v1, Theorem A and §18](https://hexagonmath.org/pdf/2612.03816v1) gives

$$
\mathrm{PA}\vdash \mathrm{LT}\ \longleftrightarrow\
R(\mathrm{ZF}+\mathrm{WA}_0)\ \longleftrightarrow\ R(T_H).
$$

For a visual orientation see the [hierarchy diagram](../hierarchy/large-cardinal-hierarchy.svg). The [root-descent note, §§1–2](../../laver/root-descent/large-cardinals-and-root-descent.md) argues that the analogous schemes for finite higher superstrongness and sequential exact structural reflection reach the same benchmark by shifting the finite indices. This comparison allows a different bound for every finite level. It leaves room for a phenomenon specific to **one fixed level**, a distinction that matters throughout the DD upper-bound work.

## 2. Two paths to the same finite principle

The first path starts with an application square. Where elementary embeddings admit application, the copy $j(\ell)$ satisfies $j(\ell)\circ j=j\circ\ell$, and its critical point is $j(\operatorname{crit}\ell)$. The second path starts with simultaneous filtering at several scales. With $r$ freely chosen rows, the [filtering note, §2](../../laver/simultaneous-filtering/filtering-and-flipping.md#L60) obtains minimum width $\sum_{i=0}^{r-1}i!$ for any positive number of rounds. The width can be large for elementary reasons. The important change is to require that **every new answer can immediately challenge or be challenged** on the same board.

### DD, precisely

A mask of width $s>0$ keeps the 1-positions of a list in order. Close up the list after filtering and use the corresponding prefix on a shorter list. Write $a(i)$ for the original position of retained item $i$, counted from zero, with $s$ for all missing entries and $a(s)=s$. Let $d(a)$ be its first moved input, or $s$ for the identity. Write $ab=a\circ b$.

A board is a set of masks of the same width. For every ordered pair $a,b$ on it, including equal masks, it must contain some $c$ satisfying

$$
ca=ab,\qquad d(c)=a(d(b)).
$$

Applying $a$ then $b$ leaves the same list as applying $c$ then $a$. The first item $c$ removes must be the first one that survived $a$ and was lost to $b$. If no such item exists, $c$ is the identity.

**DD** asserts that for every $k$ some such finite board contains $h$ with $d(h)=0$ and $h^k(0)<s$. Width and board can depend on $k$. This is $\Pi^0_2$ because a proposed board is decidable by finite checks. DD imposes no joint choice law across the pairs.

**Why $P$ is exactly DD.** Compare [Finite squares, §1](../../delayed-deletion/commuting-squares/finite-squares.md#L9) with [Delayed deletion, §1](../../delayed-deletion/statement/delayed-deletion.md#L11). Listing a subset gives precisely an increasing map up to saturation. The first omitted position equals the first moved input. Once $h(0)>0$, strict increase before saturation forces $h(i)>i$ for every $i<s$. Hence $h^k(0)<s$ already gives the entire strictly increasing orbit in $P$. Conversely that orbit gives both DD starter conditions. These translations are elementary in PA. The labeled $Q$ of [Square upper bounds, §§3–4](../../delayed-deletion/commuting-squares/square-upper-bounds.md#L59) carries extra agreement and rank data.

**A small check.** The mask **01101** sends $(0,1,2,3,4)$ through $(1,2,4)$, $(2,4)$ and $(4)$ before emptying. Against itself it admits **10101**, which removes 1 first and leaves $(0,2,4)$ for the last pass of **01101**. The [checker](../../delayed-deletion/statement/check-delayed-deletion.py) supplies a complete 26-mask board. Without the first-deletion law, the mask dropping only the first item answers itself at width $k+1$.

**Why LT suffices.** Record the levels at which each Laver row doubles its period. Their increasing enumerations are the masks. Row multiplication supplies the required answers, and raising the level preserves previously visible positions. LT lets the next orbit point become visible as often as needed. See [Delayed deletion, §2](../../delayed-deletion/statement/delayed-deletion.md#L38). The stronger question about both zeros and ones in [Filtering and flipping, §3](../../laver/simultaneous-filtering/filtering-and-flipping.md#L125) asks for exact intersection. DD itself only prescribes the copied action on the retained positions and the first move.

## 3. Reversing DD to LT

### The obstruction and the current proposal

The [algebraic overview, §§4–7](../../delayed-deletion/laver-reversal-attempts/DD-research-handoff.md) explains the logical problem. Hu's argument uses a finite record for the graph of a shift. That record must still answer correctly about an argument introduced **later**. If $P^0$ was the original shift and $K$ the product of moves already made, a transported shift $P$ satisfies $PK=KP^0$. This specifies $P$ on the image of $K$. A new argument can fall in a gap.

The [latest draft, §§2–3](../../delayed-deletion/laver-reversal-attempts/DD-paired-transports.md#L61) makes the ambiguity quantitative. For any $m$, the composition closure of a sufficiently long board allows at least $2^m$ transports agreeing on the image of $K$ and on a common long trial. Their values on $m$ new eligible cells separate them. A record required to accommodate all those choices fails.

There is a useful positive result in [§3, (6a)–(6b)](../../delayed-deletion/laver-reversal-attempts/DD-paired-transports.md#L106). Factor $P^0=A B_*$ and transport its two factors separately. The second factor fixes a lower segment, so the first factor controls the entire segment, including holes in the image of $K$. This already excludes the nonempty-subset competitors in that example. When two histories share the transported first factor, a common intermediate label compares both images there. **Different transported first factors remain the issue.**

The proposed escape is to defer part of the choice until a pair of readings actually has to be compared. Two logically distinct obligations remain.

1. **Finite existence.** Get arbitrarily long trials satisfying [§4, condition (12)](../../delayed-deletion/laver-reversal-attempts/DD-paired-transports.md#L155) from bare DD. For each positive presentation, pick **one** $W$ before seeing the multiplier $J$ or any matching negative presentation. Only then may the option and interpolating action $V$ depend on both. The target is $V\simeq_{F_0,w}MJ$ and $VW\simeq_{U_0,z}JWP$, with the two slot relations defined there. The identity $MJWK=JWPK$ alone does not permit right cancellation.
2. **Logical sufficiency.** Audit [§§5–7, especially (13)–(14)](../../delayed-deletion/laver-reversal-attempts/DD-paired-transports.md#L232) against [Hu, §§5–9](https://hexagonmath.org/pdf/2612.03816v1#page=10). Check the two comparison directions separately, then show that a single move preserves all older records and that the transformation of proof codes is uniform in PA. [§8](../../delayed-deletion/laver-reversal-attempts/DD-paired-transports.md#L327) shows how the classical tables meet the condition assuming LT. This leaves the first obligation untouched.

**Best next test.** Fix a common cumulative multiplier and allow different histories for the leading factor. Seek a chain of comparisons whose length is bounded independently of the histories, or a counterexample surviving every permitted selection of moves with the factor data retained. A conflict between two freely chosen bad transports has already been exhibited.

### What the algebraic attempts rule out

| Attempt | What survived | Where to resume |
| --- | --- | --- |
| Label a given board by Laver rows | Width 9 defeats internal labeling even after closing under composition. Widths 16 and 12 defeat enlargement that keeps all old masks at the same width and retains the starter for the labeled part. | [First obstruction, §3](../../delayed-deletion/laver-reversal-attempts/dd-versus-laver-tables.md#L75) · [width 16](../../delayed-deletion/laver-reversal-attempts/dd-enlargement-counterexample.md) · [width 12](../../delayed-deletion/laver-reversal-attempts/dd-trimming.md#L36) · [checker](../../delayed-deletion/laver-reversal-attempts/check-dd12.py) |
| Trim and coordinate answers | The selection result covers trimmed boards generated from $(1,2,4,s-1)$ for $9\le s\le256$. At width 13 taking all lifts fails where coordinated choice can work. | [Trimming, §3](../../delayed-deletion/laver-reversal-attempts/dd-trimming.md#L86) · [Selection, §§4–6](../../delayed-deletion/laver-reversal-attempts/dd-selection.md#L133) |
| Recover only composition | It suffices to distinguish consecutive powers of tag 1 in suitable representations of classical composition monoids. For a starter beginning $1,2$, the representation already forces a classical action on a suborder. | [Overview, §6](../../delayed-deletion/laver-reversal-attempts/DD-research-handoff.md) · [Rigidity, §§4–6](../../delayed-deletion/laver-reversal-attempts/dd-rigidity.md#L85) |
| Choose just a successor | On names, $f(xy)x=xf(y)$ with the stated first-move and starter laws recovers a table by quotient. On visible masks alone the bound is three passes. Eighteen steps of one update procedure work. The obstruction at 19 applies to that procedure. | [Successor, §§2–5](../../delayed-deletion/laver-reversal-attempts/dd-successor.md#L34) · [checker](../../delayed-deletion/laver-reversal-attempts/check-dd-successor.py) |
| Compare orbit lengths directly | A PA-provably total cost for passing to a classical level with unbounded survival would suffice. Pointwise comparison fails at width 8 off the starter orbit. | [Extensions, §§5–7](../../delayed-deletion/commuting-squares/square-extensions.md#L149) · [Orbit split, §5](../../delayed-deletion/commuting-squares/orbit-split.md#L138) · [Overview, §9](../../delayed-deletion/laver-reversal-attempts/DD-research-handoff.md) |

**An audit opportunity from identifying $P$ with DD.** The least widths for one through three passes are $2,3,5$. [Trimming, §5](../../delayed-deletion/laver-reversal-attempts/dd-trimming.md#L144) gives a direct four-pass bound $s\ge263$. The earlier [Orbit split, §§2–4](../../delayed-deletion/commuting-squares/orbit-split.md#L34) proposes the much larger $h^4(0)\ge 2^{2^{2059}}$ by transferring a split and iterating interval counts. These estimates can coexist. Check that each transported endpoint used in the induction stays visible before quoting the stronger estimate. The [symbolic checker](../../delayed-deletion/commuting-squares/orbit_split.py) covers the split and numerical calculation, leaving the general induction for review. Neither bound decides the unbounded implication.

## 4. How much soundness can one recover without the full graph?

There is a useful intermediate goal between the arithmetic of fast growth and the entire Hu reversal. An external shift can decide a question about one set $X$ at a time by testing $\kappa\in j(X)$. These separate decisions can produce sets homogeneous for a given coloring. Collecting the decisions into an internal measure, or collecting the shift on a whole rank, costs additional coherence. This is where the lower-bound drafts diverge.

| Target in the notes | Proposed mechanism and precise point to check |
| --- | --- |
| $R(\mathrm{PA})$ | [Delayed deletion, §§4–7](../../delayed-deletion/statement/delayed-deletion.md#L87) builds finite growth diagrams by copying arrows. The claimed argument still works when the challenger specifies just three output ranks per pair. One rank gives width $k+1$. Two force at least a tower. Separating particular boards at adjacent arities leaves their uniform strength open. |
| $R(\mathrm{ZFC}+\text{a proper class of strongly uplifting cardinals})$ | [Finite squares, §§5–6.2](../../delayed-deletion/commuting-squares/finite-squares.md#L144) proposes replacing Hu's record lemma and using the external embedding on predicates. Compare its handling of new parameters and proof codes directly with the next draft now that $P=\mathrm{DD}$ is explicit. |
| $R(T_P)$ for stationary partitions | [Large-cardinal lower bound, §§4–8](../../delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md#L110) uses ordinary comprehension, obtains adjacent models, and uses the shift externally. $T_P$ extends ZFC by a separate axiom for each standard $n\ge2$ asserting arbitrarily large regular uncountable $\kappa$ where every two-coloring of increasing $n$-tuples has a stationary homogeneous set. At arity two this is ineffability. Audit §5 first, preservation in §6 second, and uniformity in §8 third. [The trial checker](../../delayed-deletion/lower-bound/check-deletion-trials.py) only concerns finite indices. |
| $R(\mathrm{ZFC}+\exists 0^\#)$ | [Derived measure, §9](../../delayed-deletion/lower-bound/DD-external-measures.md) asks for short lists of possible answer strings. [Trace bounds, §§4–8](../../delayed-deletion/lower-bound/DD-trace-bounds.md) narrows this to a fixed sequence of constructible batches. In the proposed adjacent models even at most $\kappa$ possibilities per batch on a cofinal set of indices would suffice. §7 gives a forbidden configuration using one fresh paired name. Its uniform exclusion from DD is missing. |

These are separate proposed arguments. In particular the last row assumes the adjacent-model construction and adds another unsolved step. A useful audit would write the ordinary comprehension comparison once, mark exactly where each proof uses it, and isolate every extra assertion needed for an image, predicate or graph. A consistency argument alone does not supply a numerical witness for every existential theorem.

## 5. Can a weaker theory prove DD?

A sufficient separation would be a proof of **all** DD in ZFC with one fixed order of hugeness. Then $T_H$ would prove DD. A PA proof of the reversal would let $T_H$ prove LT, hence its own consistency by Hu's theorem. Assuming $T_H$ consistent, this contradicts second incompleteness. The order must stay fixed as $k$ grows. Weakening a particular embedding assumption while retaining enough to prove LT, as in [Square upper bounds, §2](../../delayed-deletion/commuting-squares/square-upper-bounds.md#L24), does not decide strictness.

### Why the construction is difficult

There are three different requirements. A starter needs a long orbit. All pairs must admit answers that remain usable on **both** sides. The part generated by the chosen starter must reduce to a finite board. Several drafts solve different pairs of these problems.

- **Rounds versus closure.** [DD versus Laver tables, §§4–5](../../delayed-deletion/laver-reversal-attempts/dd-versus-laver-tables.md#L145) constructs any prescribed finite number of rounds in ZFC. The last round has no obligation to answer itself. If $t$ rounds introduce only $q$ visible first moves and $t\ge 2^{q+1}-2$, the note gives a stabilization criterion. [Fixed starter, §§3–6](../../delayed-deletion/upper-bound-attempts/DD-fixed-starter.md) even fixes an initial sequence of answers on a countable order. The missing bound concerns what further rounds introduce.
- **One embedding and sparse positions.** [Upper-bound overview, §§3–6](../../delayed-deletion/upper-bound-attempts/DD-upper-bound-handoff.md) explains why full intervals and arbitrary thinning each cause trouble. [Fixed hugeness, §§2–6](../../delayed-deletion/upper-bound-attempts/DD-fixed-hugeness.md#L29) distinguishes closing under images from searching for preimages. [Factor gaps, §§4–7](../../delayed-deletion/upper-bound-attempts/DD-factor-gaps.md) rules out the attempted Silver-indiscernible repair that names the whole finite orbit. A new construction should specify which preimages it really needs.
- **Extracting finiteness.** [Returns, §§3–4](../../delayed-deletion/upper-bound-attempts/dd-returns.md#L56) locates a forced three-step return at the first infinite sequence of generated critical points. [Stopping points](../../delayed-deletion/upper-bound-attempts/DD-stopping-points.md) counts stops for masks with the starter's first entry. [Terminal intervals](../../delayed-deletion/upper-bound-attempts/DD-terminal-intervals.md) allows many final outputs when few can move again. [Terminal predecessors, §8.1, Theorem 10](../../delayed-deletion/upper-bound-attempts/DD-terminal-predecessors.md) proposes a criterion for finite words of huge ultrapowers. Each needs a family meeting its hypotheses at arbitrary lengths.
- **Reusing a new answer on the left.** [One measurable, §§3–6](../../delayed-deletion/upper-bound-attempts/DD-probe-threshold.md#L151) separates large simultaneous tests from a finite board with prescribed left operands. [Left promotion, §§5–8](../../delayed-deletion/upper-bound-attempts/DD-left-promotion.md) handles saturation by the first output. [Late prefix, §§5–9](../../delayed-deletion/upper-bound-attempts/DD-late-prefix.md) preserves a longer initial computation when changing a left generator. Test the equality case in §6 before trying to iterate the improvement.

### The furthest recursive construction

1. [Recursive filtering, §§3–5](../../delayed-deletion/upper-bound-attempts/DD-recursive-filtering.md) gets both roles on an infinite board. [Generated filters, §§2–6](../../delayed-deletion/upper-bound-attempts/DD-generated-filters.md#L43) stores a well-founded tree of responses with each label. Right inputs factor through smaller systems, giving finitely many relevant children. This proves local finiteness without assuming left distributivity. The resulting draft bound is **almost $h$-huge gives $h+1$ passes**. The parameter still grows.
2. [One extra pass, §§3–5](../../delayed-deletion/upper-bound-attempts/DD-extra-pass.md) reduces a step to finding an old label extending a prescribed prefix and hitting finitely many values. It works for $h=1$ and under extra closure assumptions in general. Repeating the step demands more labels at the original critical point.
3. [Two-huge interpolation, §§2–4](../../delayed-deletion/upper-bound-attempts/DD-interpolation.md) reduces the remaining value requirement to length $q$ in a modified family. Here $\lambda=\kappa_2$, $P$ is the seed label and $q=((P*P)*P)(\kappa_1)$ lies strictly between $\lambda$ and $\kappa_3$. [Second interval, §§1, 8–10](../../delayed-deletion/upper-bound-attempts/DD-second-interval.md) reaches $\nu+\theta+\lambda$ for the first two inaccessibles $\theta<\nu$ above $\lambda$. A variant reaches the first Mahlo above $\lambda$, still below $q$. The same note identifies unboundedly many forced gaps.

**Decision point.** A fourth pass by that two-huge construction remains open. A longer ordinal interval is useful if it shows how to preserve response trees across the forced gaps and explains how to repeat the extension at a fixed order. Otherwise the direct reversal and record audit have clearer success tests.

## 6. Other directions worth retaining

### Measures and Mitchell order · Can a successful copy become the next bound?

Normality ties together answers to many questions. In the Mitchell order one measure belongs to the ultrapower by another. A finite analogue should retain some reason why **the same choice** survives new tests and can then govern another choice.

The early [ultrafilter tests](../../measurable/delay-tests/finite-ultrafilter-tests.md) and [one-round proof](../../measurable/delay-tests/one-round-reflection-proof.md) ask what changes when a sample has to survive one more round. [Graph colors](../../measurable/delay-tests/graph-colors.md), [pair refinement](../../measurable/delay-tests/pair-refinement.md) and [first witnesses](../../measurable/delay-tests/first-witness.md) successively compute more of the required tests from graph structure. [Commuting matrices, §10](../../measurable/commuting-matrices/commuting-matrices.md#L304) associates interchange of two sampling operations with an edge and proposes a calibration by $\chi(G)-1$ measurables. The edgeless background already carries a proposed ZFC reflection argument. Use these as comparisons when simplifying the operation.

The more focused sequence is [row reuse](../../measurable/copying/measure-copying.md#L207) → [unique paths](../../measurable/copying/unique-path-copying.md#L270) → [first matches](../../measurable/first-matches/first-matches.md). Pick the first column matching a bit pattern on observed positions. Generate more positions by that same operation. Does the first answer persist, and can the successful row become the next bound? [Mitchell order, §§2–6](../../measurable/first-matches/mitchell-order-research.md) proposes equivalence to reflection for ZFC with separate axioms asserting Mitchell order at least $r$ for each finite $r$. The uniform transfer still needs audit. Allowing missing full products admits a cut-and-singleton construction in ZFC, even if every existing output is retained ([§9](../../measurable/first-matches/first-matches.md)).

**Next experiment.** Follow [§10 B–C](../../measurable/first-matches/mitchell-order-research.md). Generate partitions by equality of outputs. Can composition alone produce the Boolean tests and the disjoint tagged fibers needed for normality? Can adding a vertex for a new pattern preserve previous matches? Test any candidate on the cut-and-singleton example and the column swap in §7. Compare [the first-matches literature review](../../../literature/first-matches/first-matches-literature.md) before claiming novelty.

Three controls explain why the exact form of reuse matters. [Branch counts and overlap](../../measurable/interacting-measures/measure-branching.md#L94) have small witnesses. [Equality of selector outputs](../../measurable/interacting-measures/measure-selector-equality.md#L76) can see more, but an arbitrary selector can encode a computation. [Forest countdown](../../measurable/interacting-measures/measure-forest-countdown.md) and [collapse forests, §7](../../measurable/interacting-measures/measure-collapse-forests.md#L146) obtain substantial ordinal behavior that can survive removal of the measures. A proposed new statistic should distinguish the measure interaction from those simpler explanations.

### Strong and Woodin cardinals · What changes when two rows share a copy?

[Extender selectors, §§2–5](../../strong/extender-selectors/extender-selectors.md) proposes a progression from strong unfoldability for one selector to strongness for two simultaneous selectors, then Woodinness with arbitrary color preservation below a common bound. The second row can pack a much larger family of questions for comparison **after** the earlier answers have been fixed. The finite translation in §§7–9 still relies on supplied set formation.

[Three points, §§2–4](../../strong/three-points/three-points-and-directed-families.md#L32) tests the two-row idea with two yes-or-no questions. Restricting to finite predecessor sets makes the extension cheap. The same note explains why the naive finite size cutoff in the Jónsson approach fails. [Hit products, §7](../../strong/hit-products/hit-products.md#L230) extracts reversed NAND and a restricted two-step path product. [First hits and partners](../../strong/first-hits-and-partners/first-hits-and-partners.md) shows how much logic can reenter through one external column.

**Next experiment.** Use [Selectors, §10](../../strong/extender-selectors/extender-selectors.md) and [Structural reflection, §5](../../laver/root-descent/large-cardinals-and-root-descent.md) together. Generate a tagged bit, a bounded choice with visible fallback, and a way to pack two lists without losing their labels. Let a previous witness choose the next bounded projection. Check whether new tests arise before Boolean closure separates all points. On finite transitive bases full closure already forces restriction maps in the unary example.

### Determinacy · Can information be discarded while a winning strategy survives?

Woodin flipping transforms coherent towers of measures while reversing well-foundedness. [The prior-art survey](../../../literature/woodin-hugeness/woodin-hugeness-prior-art.md) and [Filtering and flipping, §4](../../laver/simultaneous-filtering/filtering-and-flipping.md#L194) explain what is lost when only an order reversal remains. [Window games, §§3–7](../../woodin/window-games/woodin-window-games.md#L54) recasts the problem as inserting entries into a permutation and asking for a decreasing subsequence meeting specified windows. The difficult quantifier concerns which entire collections of tests a single strategy can meet. [Finite strategy tables](../../woodin/finite-strategy-tables/finite-strategy-tables.md) retains that quantifier through staged tables with proposed calibrations up to reflection for second-order arithmetic with projective determinacy. The tables supply substantial background logic.

There are simpler finite results. [Arrow insertion, §§6–8](../../other/arrow-games/arrow-insertion-and-determinacy.md#L127) and [one-bit feedback, §6](../../other/arrow-games/arrow-lookahead.md#L181) give proposed Goodstein calibrations. [Moving digits, §8](../../other/arrow-games/moving-digits.md#L199) gives stronger ordinal examples, including a proposed calibration at arithmetic reflection for $\mathrm{ATR}_0$. In each case a rank can explain the growth without the original measure interaction.

**Next experiment.** Choose a game in which infinite play is easy. Ask whether a successful strategy can lose access to particular information. [Integrating strategies, §6](../../woodin/integrating-strategies/integrating-strategies.md#L180) shows why ordinary projection and intersection cannot distinguish histories with identical future demands. Try using the witness of descent to generate the next demand. Apply [the window-game controls](../../woodin/window-games/woodin-window-games.md#L179) by deleting unused entries and ruling out arbitrary waiting or independent pairs.

### Structural reflection, coloring and autonomous dynamics

- **Nested roots.** [Square-root descent, §§3–4](../../laver/root-descent/large-cardinals-and-root-descent.md) chooses $r*r=x$, passes to the smaller table of size $p(r)$ and marks $r\bmod p(r)$. Each step finds a copy inside the previous one. Ask for arbitrarily long chains with a fixed number of initial self-squares still nonzero. LT suffices and the zero-depth case is easy. Investigate $D_2$ using overlapping orbit segments from [Orbit split](../../delayed-deletion/commuting-squares/orbit-split.md). A witness-size estimate alone leaves reflection open.
- **Shared faces.** [Five vertices, §7](../../other/edge-identities/five-vertex-identities.md#L154) and [Two deletion maps, §8](../../other/edge-identities/two-deletion-maps.md#L242) distinguish finite patterns on an infinite ambient set from genuine finite principles. Plain finite colorings admit counting or Ramsey arguments. [Face countdown](../../other/edge-identities/finite-face-countdown.md) retains shared faces and gives a proposed Goodstein lower bound. Look for an intrinsic operation enforcing that sharing.
- **An independent period puzzle.** [Arrow periods](../../other/arrow-periods/arrow-periods.md) reverses every arrow and toggles the qualifying two-step hits. Check whether the first-to-last arrow acquires a period failing to divide the previous full period infinitely often. The [orbit program](../../other/arrow-periods/arrow-orbits.cpp) gives experiments. No large-cardinal implication is known here.
- **Comparisons to keep separate.** [Greedy dictionaries](../../other/subtle-cardinals/greedy-dictionaries.md) and [greedy replies, §§4–5](../../other/subtle-cardinals/greedy-replies.md#L126) explicitly use Friedman's interpretation in the finite-subtle hierarchy. They are useful controls for whether a proposed new direction has really isolated a different relationship.

## 7. Recommended order of work

1. **Audit the common argument first.** Compare [the square proof, §5](../../delayed-deletion/commuting-squares/finite-squares.md#L144), [ordinary comprehension, §5](../../delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md#L166) and [paired readings, §6](../../delayed-deletion/laver-reversal-attempts/DD-paired-transports.md#L273) on the same late-arriving parameter. Write out which choices precede that parameter and which previous records a move must preserve. This also tests the foundation of the proposed stronger lower bounds.
2. **Then attack the finite gap.** Try to prove (12) for distinct leading-factor histories, or exhibit an obstruction that survives restricted choices. Keep direct orbit comparison as a separate route if the graph approach fails.
3. **Keep one independent candidate active.** The first-match partition problem has a specific small set of tests to generate and an explicit cheap countermodel. It provides a way to pursue a genuinely different strength even if DD turns out to equal LT.
