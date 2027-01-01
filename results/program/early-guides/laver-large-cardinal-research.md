> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/reading/laver-large-cardinal-research.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 22 links remapped, 1 link to unpublished material reduced to text, passages reporting private messages restated or cut. Not peer reviewed.

# Laver tables and large cardinals · Research program

**Checkpoint · December 24, 2026**  
State of the work on that date. Earlier drafts are linked below.

## The question to pursue now

Can the distinctive power of another large cardinal be exercised repeatedly, in a way that leaves behind a simple finite process whose continued success implies consistency or arithmetic soundness for strong set theory?

Two kinds of example are known, Laver's and Friedman's, and the program looks for one of a different kind. The region of subtle cardinals, which Friedman's work covers, is set aside. By the [project's criteria](../../../method/criteria.md), a good statement is very short, belongs to ordinary combinatorics, and gives no hint of its strength. Finite copies of an axiom list or of a proof checker do not count as good statements.

**What the finite version has to keep.** The large-cardinal witness can do something that weaker objects cannot. That ability should act on rich data, and each use should feed the next one. A symmetry that only relabels indices can lose the whole effect. Operations that act on operations, as in Laver tables, are one way to get such feedback, and not the only one.

## Literature comparison · December 24

Read [first-matches-literature.md](../../../literature/first-matches/first-matches-literature.md) before making novelty claims or trying another simplification. The 1977 flipping properties of Abramson, Harrington, Kleinberg and Zwicker, Kirby's 1982 arithmetic transfer, and Holy's Ramsey-like operators already cover much of the idea of matching a row below its own index. Friedman has especially close precedents in his theory $T_5$ (a point realizes the definable positive classes) and FOM #406 (finite towers encoding partial self-embeddings, with announced Ramsey to measurable consistency bounds). Kripke–Quinsey fulfilment and Switzer's partial models bear directly on §8. I found no exact match for the first-match rule and finite Mitchell calibration. The proof remains a draft.

**Useful test for future simplifications.** For a uniform ultrafilter on an uncountable cardinal, normality is equivalent to the following partition rule. Either some cell is large or the set of cell minima is large. Section 4 of the comparison gives the short proof and equivalence to copying on unique paths. Try to make the partitions intrinsic to the finite operation. On a finite set the literal ultrafilter version is vacuous since all ultrafilters there are principal.

## Latest result · First matches · December 24

Read [first-matches.md](../../measurable/first-matches/first-matches.md) and [first_matches.py](../../measurable/first-matches/first_matches.py). Section 1 is the complete definition. Sections 2–8 are the proposed equivalence over PA with arithmetic $\Sigma^0_1$ reflection for ZFC with a separate axiom for each finite Mitchell order. Section 9 has the separate negative result.

The same operation generates the questions and computes the observed value. It returns the least column matching an arrow pattern on a set of observed positions. Form the full products $P(S)$ on old parameters. A row $p$ succeeds below $b$ if its positive first match on the single position $b$ stays unchanged on the entire set of products formed with the old parameters plus later points below $p$. The first match at $b$ is forced to be its first outgoing neighbor. This removes the extra ultrafilter labels. In the upper bound put the transferred normal measure first at rank $\kappa+1$. The symmetric difference reading recovers equality. An arrow between two path readings, with a self-loop at the missing output, gives NOR. The old answer-retention rule follows because all actual lookup values are themselves products.

**Limit of the result.** Dropping only mandatory existence of full products, even while keeping and testing all existing ones, admits a ZFC construction at every height by consecutive blocks consisting of a cut and a singleton. No product on the tested parameters can pick out a point strictly between the returned cut and the old bound. In the other direction a 291-vertex height-one example keeps its first match at 90 when expanding to 228 questions. Swapping columns 90 and 91 keeps all ordinary products and destroys stability. The checker also verifies height two and three for the relaxed version.

The unresolved issue is how to get totality from more intrinsic properties of the objects while keeping the first match meaningful. A second question is whether canonical finite objects can replace the graph search. The results are mathematical drafts. The arithmetic uniformity argument in §8 deserves special scrutiny.

## Previous result · A unique path asks the question · December 24

Start with [unique-path-copying.md](../../measurable/copying/unique-path-copying.md) and [unique_path_checks.py](../../measurable/copying/unique_path_checks.py). The first part of §1 is the complete sharp definition. Sections 2–8 prove an auxiliary version. Section 9 proves the simultaneous simplifications for the sharp problem. The proposed calibration over PA is uniform arithmetic $\Sigma^0_1$ reflection for ZFC with a separate axiom for each finite Mitchell order. This is a research argument, especially the passage through a finite universal theory and a cut-free first-order proof in §8.

The decisive change is that only a **unique two-edge path** $x\to z\to F$ asks a question at a proposed copy $p$, where $F$ is old and $x<p$. Compare row $x$ to zero on column $F$. If the sole discrepancy is $z$ and its column is supported below the bound $b$, require $pEz\leftrightarrow zEu$. For a regressive function $f$ on a large set, take a large color class $A$ with $A$ and $f[A]$ disjoint, by alternating colors down the regressive arrows. Use the disjoint family of its fibres with their indices adjoined. The question at $x=f(p)$ then selects precisely the tagged fibre containing $p$. This recovers normality. The successful row becomes another marked bound, providing repeated concentration.

The tuple colors and formal top mark are gone. One comparison of two unnested readings generates a bounded column. Missing path outputs are zero, so equality of the two outputs from different singleton families implements NOR. Records use a unique marked parent and shared tagged fields, with temporary vertices for atomic comparisons. This gives bounded separation. Normality then yields Collection inside the first marked interval. The checker constructs a 114-vertex height-one example for the sharp version and checks a failing perturbation. The finite tests do not establish the unbounded conclusion.

**Next challenge.** The questions now come from comparisons themselves. Existence of a vertex coding the comparison column, rule (S), is still independently required. Try to force that existence from the same operation which produces the new marked pair. A canonical finite construction and an observable comparable in simplicity to a Laver period remain open here.

## Previous result · Reusing a copy · December 24

Read [measure-copying.md](../../measurable/copying/measure-copying.md) and [measure-copy-check.py](../../measurable/copying/measure-copy-check.py). The one-page finite definition is §1. The simpler infinite operation is in §2. For a class $Y$ of ordinals, let $D(Y)$ contain $\lambda$ if there is one binary evaluation $u$ on columns such that every binary square matrix on $\lambda$ has arbitrarily late rows $p\in Y$ agreeing with $u$ on all columns of index less than $p$. For infinite limit ordinals this is exactly existence of a normal measure containing $Y\cap\lambda$. To prove normality, if a regressive function on a large set has all fibres small, put the domain minus the zero fibre into column zero and each other fibre into its own column. The column numbered by the function value contradicts any positive matching row. Iterating this operation on all ordinals gives the finite levels of Mitchell order.

The finite counterpart makes a row copy a column on a region of questions. The successful row then becomes the bound for a new copy. The same ordered-graph rules have three proposed arithmetic calibrations. If inner copies use no extra parameter the target is uniform $\Sigma^0_1$ reflection for ZFC. Allowing one extra point below a fixed mark gives reflection for ZFC plus a measurable. Allowing one extra point below the copy itself gives reflection for ZFC with a separate axiom for each finite Mitchell order. A cardinal of Mitchell order at least $\omega$ suffices for all heights. The latter upper bound separates this problem from LT under the stated consistency assumption and Hu’s theorem. A checker verifies a 12-vertex height-one example. The arithmetic reductions are research arguments with the formalization still to be checked.

**Assessment.** This adds a measure-specific recursion to the older graph experiments. The graph colour and column operations still do a great deal of the work, including formation of bounded definable sets. It remains open here how to generate the test regions from the copying operation alone, ideally with a canonical finite algebra and a simple observable. The key feature to preserve is access to the fibre at the returned value $f(p)<p$.

## Follow-up · Moving indices and a shared selector · December 24

**The main result is in [measure-collapse-forests.md](../../measurable/interacting-measures/measure-collapse-forests.md).** A coherent sequence with sufficiently long rows can interpret hereditary base expansions at the candidate cardinal itself. The first point carrying the resulting measure index obeys the Bachmann–Howard comparison exactly. A separate operation closes a small initial segment under earlier retained answers from several ranges. It asks for a measure whose index is the order type of the visible earlier requests. The selected measure accepts visibility of the current request exactly when the minimum changes at the next input.

On finite expressions this gives Buchholz’s branch test. For a node labelled $i$ with child forest $A$, explore descendants, cutting off every branch when a label falls below $i$. Every reached node’s child forest must be strictly smaller than $A$. Use ordinary descending lexicographic ordering. With natural labels and outermost labels zero the proposed finite countdown is unprovable in $\Pi^1_1\text{-}\mathsf{CA}_0$ via Buchholz’s Theorem 3.1 and corollary. Allowing a greatest label also gives unprovability in $\mathsf{ID}_\omega$. Letting labels themselves be positions reaches the least positive fixed point of the labelled order-type operation. ZFC can reproduce this using closure points, so there is still no large-cardinal lower bound. The branch test has no single finite compositional recognizer even for two labels.

**A separate result is in [measure-selector-equality.md](../../measurable/interacting-measures/measure-selector-equality.md).** Read one selector of local measures repeatedly in different ultrapowers. With a predecessor and one shared selector, Boolean tests of path existence have computably bounded finite witnesses. Adding equality of two paths in one commuting square permits an encoding of arbitrary finite computation histories. This defeats the old pruning obstruction, but varying the selector and the local tests supplies the computing power.

**Next question.** Can the operation itself generate a specific selector that makes essential use of measure decisions beyond membership of a tail or club? A useful test is whether changing those decisions without changing ranks or the ordinal closure structure could alter a later finite observation. For the forest direction, identify the fixed point in §5 against established ordinal analyses before claiming a stronger named lower bound.

## Previous work · Interacting measures

**Earlier results.** Two mechanisms from normal measures have now been tested. Neither reaches the desired large-cardinal lower bound. These are proposed deductions with small finite checks, not independently verified theorems.

- [measure-forest-countdown.md](../../measurable/interacting-measures/measure-forest-countdown.md) and [measure-forest-check.py](../../measurable/interacting-measures/measure-forest-check.py). A coherent sequence gives $F(a,b)$, the element of index $b$ among cardinals above $a$ carrying a measure of index $a$. Earlier rows fix every output of each later row. Under natural sum this gives a forest calculus with separating finite quotients. The countdown appears equivalent over PA to primitive recursive well-ordering of $\Gamma_0$, hence to 1-consistency of $\mathsf{ATR}_0$ using the cited calibration. Ordinary Veblen functions reproduce all comparisons. An exact decoder for $a\mapsto F(a,0)$ collapses every finite quotient. Reading the index back one observation level lower works.
- [measure-branching.md](../../measurable/interacting-measures/measure-branching.md) and [measure-branching-check.py](../../measurable/interacting-measures/measure-branching-check.py). A set operation counts the normal measures on each cardinal that accept a previously generated set. It translates to predecessor counts in the Mitchell order. Counting up to two gives $1,3,13,62163$ profiles through the first four heights. Testing for shared predecessors sees more. Yet any nested test built from Boolean operations and existential patterns solely among strict predecessors has a finite witness of size at most $1+B+\cdots+B^m$ whenever it succeeds, with $m$ tests and $B$ the sum of their arities. For a primitive recursive family, existence on some finite order for each input therefore cannot imply uniform $\Sigma^0_1$ reflection even for PA, assuming consistency of PA plus the principle. The bound leaves consistency lower bounds and statistics of the whole tower open.

**Original experiment.** Look for an operation where the inner observation retains a parameter from the outer one. Require a natural set-theoretic reason for that retention. Test first whether the minimal-witness pruning argument in the branching note still applies, then whether the behavior reduces to ordinal ranks as in the forest note. A map that consumes one level of observation may work where an inverse at a fixed level cannot. Keep separate the question of recognizing individual finite patterns and that of how long a distinguished statistic can keep growing.

## Why Laver works as a benchmark

For $s\ge1$, the classical table $A_s$ on residues modulo $2^s$ is uniquely specified by $a*1=a+1$ modulo $2^s$ and $a*(b*c)=(a*b)*(a*c)$. Let $p_s$ be the least positive column where row $1$ returns to zero. The strong statement is

$$
\mathrm{LT}:\qquad \forall k\,\exists s\ge1\quad p_s\ge 2^k.
$$

The individual tables are elementary finite constructions. What needs explaining is why their first rows keep acquiring longer periods.

Start with $j:V_\lambda\to V_\lambda$ as in I3. The universe contains bounded pieces of its embeddings. This enables application $a*b=\bigcup_{\alpha<\lambda}a(b\restriction V_\alpha)$, with $(a*b)\circ a=a\circ b$ and $\mathrm{crit}(a*b)=a(\mathrm{crit}(b))$. Let $\gamma_0<\gamma_1<\cdots$ enumerate the critical points of the generated algebra, with $\gamma_0=\mathrm{crit}(j)$. This list is much richer than the orbit of the original critical point under $j$.

Identify $a,b$ when $a(x)\cap V_{\gamma_s}=b(x)\cap V_{\gamma_s}$ for all $x\in V_{\gamma_s}$. This membership test respects the operations. The ranks remain infinite, while the quotient has exactly $2^s$ elements and gives $A_s$. The period records

$$
\log_2 p_s=\bigl|\{m:j(\gamma_m)<\gamma_s\}\bigr|.
$$

Each finite list of these images eventually fits below a cutoff. This is the bridge from the embedding to LT. The reverse direction requires a different argument that extracts arithmetic witnesses from sufficiently large finite tables.

**Calibration.** [Boyang Hu, v1, Theorem A](https://hexagonmath.org/pdf/2612.03816v1) gives, over PA, LT equivalent to uniform arithmetic $\Sigma^0_1$ reflection for each of $\mathrm{ZF}+\mathrm{WA}_0$, $\mathrm{ZFC}+\mathrm{WA}_0$, and $T_H=\mathrm{ZFC}+\{H(n):n=1,2,\ldots\}$, where $H(n)$ asserts an $n$-huge cardinal. Reflection here says uniformly that proved existential arithmetic claims with bounded matrix have actual witnesses. Keep the separate axioms of $T_H$ distinct from the single internally quantified axiom in $U_1$. Also distinguish reflection from bare consistency. For the classical construction see [Laver](https://arxiv.org/abs/math/9204204) and [Dehornoy, §§1 and 3](https://dehornoy.lmno.cnrs.fr/Surveys/Dgs.pdf).

## What the recent attempts taught us

**Silver indiscernibles and $0^\#$.** Order-preserving shifts on the first $\omega$ indiscernibles, fixing the later ones, induce elementary maps of $L$. At the cutoff $i_n$, the proposed quotient records which of the first $n$ positions are skipped. If $e_A$ enumerates the complement of the skipped positions $A$, the composition law is $A\cup e_A[B]$, truncated at $n$. This explains the enticing $2^n$ count by elementary bookkeeping alone.

The missing information can be located precisely. For $j:L\to L$ with critical point $\kappa$, the restriction of $j$ to $\mathcal P^L(\kappa)$ cannot belong to $L$. Otherwise $L$ could form the measure $\{X\in\mathcal P^L(\kappa):\kappa\in j(X)\}$, contradicting Scott's theorem. This blocks direct Laver application. Conversely, for the shift $j(i_n)=i_{n+1}$, the tests $(i_0,\ldots,i_{m-1})\in j^m(R)$ can recover the theory of the indiscernibles when supplied relations $R$ defined by satisfaction in $L_{\omega_1}$. The challenge is to generate useful relations intrinsically. Putting arbitrary satisfaction tests in the input would defeat the purpose. See [Martin, Chapter 3, §4](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf) and [Scott's theorem](https://www.math.toronto.edu/weiss/Set_Theory.pdf).

**Strong-cardinal traces.** For $j_i:V\to M_i$ with $V_\theta\subseteq M_i$, consider $T_i(X)=j_i(X)\cap V_\theta$ on subsets of $V_\theta$. Our observation is that if $j_i^{d_i}(\kappa_i)\ge\theta$ for every generator, each word reduces to length at most $\sum_i d_i$. Indeed $X$ and $T_i(X)$ agree below $\kappa_i$. Earlier factors raise this agreement, and $d_i$ earlier occurrences of $T_i$ suffice to make the difference invisible. With critical points in increasing order and every $d_i=1$, $T_iT_j=T_i$ for $i\le j$. The remaining words are just decreasing lists. This provides a finiteness argument but no strong unboundedness principle. [Wilson, §§2–3](https://arxiv.org/abs/1907.00284) gives a richer algebra of relations whose homomorphisms recover elementary embeddings.

## Next directions, in suggested order

1. **Measurable cardinals and interacting measures.** Compare two ways of iterating or transporting measures. Track what happens to a relation, its projections, or its witnesses when the order changes. Identify an output that can be fed back into the same process. Test early whether an ordinary free ultrafilter or arbitrary shifts reproduce the phenomenon. Normality, completeness or well-founded iteration should do identifiable work.
2. **Strong and Woodin cardinals.** Explore Wilson's relation operations, especially bounded projection and the preservation of well-foundedness. Look for a small generated family on which observing less commutes with the operations. Replacing the underlying space by a finite set immediately makes every Boolean ultrafilter principal. Arbitrary finite graph chains also fail as a direct analogue, since odd cycles give arbitrarily long strict chains under homomorphism.
3. **Superstrong and finite higher superstrong embeddings.** A cutoff with $V_\theta\subseteq M$ and $\kappa<j(\kappa)<\theta$ keeps part of the dynamics visible and already implies superstrongness. Several visible iterates suggest [higher superstrongness, Definition 8.8](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf). Seek an interaction beyond ordinary composition. Check early whether the idea simply regenerates LT at the same cost.

For each candidate, check prior work, isolate the operation, give an explicit finite observable, and explain why an infinite witness would force its unboundedness. Then attempt a lower bound. A useful early test is to replace the large-cardinal structure by a cheap example and see exactly which step fails. No new example above has yet passed the full test.

## The commuting-square branch, currently parked

For $s\ge1$ a map on $[0,s]$ increases strictly until reaching $s$, then stays there, with $f(s)=s$. Let $c(f)$ be the first moved point, default $s$. A family $F$ is admissible if

$$
\forall f,g\in F\ \exists h\in F\qquad
h\circ f=f\circ g,\qquad c(h)=f(c(g)).
$$

$P$ says that for every $n\ge1$ there exist a ceiling $s$, an admissible family $F$, and a map $f\in F$ with $0<f(0)<\cdots<f^n(0)<s$. The stronger $Q$ uses labels for maps, chosen completions, an agreement inequality, and a decreasing rank. Different labels may have the same point map.

- The notes argue $\mathrm{LT}\Rightarrow Q\Rightarrow P$. The proposed reduction $P\Rightarrow\mathrm{RFN}^{\rm arith}_{\Sigma^0_1}(\mathrm{ZFC}+\text{a proper class of strongly uplifting cardinals})$ needs independent checking, especially the replacement record lemma and formalization in PA.
- **Open in this investigation.** Does $P\Rightarrow\mathrm{LT}$? Can a theory genuinely below LT prove $P$ or $Q$? The weaker alternatives to $U_1$ found so far still prove LT. Local failure of distributivity does not settle global strength.
- The sharp conjecture bounds every orbit at ceiling $s$ by the classical first-row orbit under $J_s(t)=v_s(1*_s2^t)$, with capped two-adic valuation $v_s(0)=s$. A stronger pointwise comparison fails at $s=8$. The four-step split argument proposes a gap of at least $2^{2^{2059}}$. The finite checker verifies the split and counterexample. The induction and unbounded comparison require separate proofs.

## Earlier working notes

These are research drafts. Read the relevant proof before relying on a claimed reduction.

| Saved note | What to retrieve |
|---|---|
| [finite-squares.md](../../delayed-deletion/commuting-squares/finite-squares.md) | Definition of $P$, proposed reflection reduction, §§5–6 for audit |
| [square-upper-bounds.md](../../delayed-deletion/commuting-squares/square-upper-bounds.md) | Full $Q$, finite extraction, upper bounds and gap lemma |
| [square-extensions.md](../../delayed-deletion/commuting-squares/square-extensions.md) | One-point extensions, threshold hypothesis and local obstructions |
| [orbit-split.md](../../delayed-deletion/commuting-squares/orbit-split.md) | Most recent attempt at $P\Rightarrow\mathrm{LT}$ and counterexample |
| [first-witness.md](../../measurable/delay-tests/first-witness.md) | First-witness graphs and proposed ZFC / measurable reflection results. The rules still do substantial logical work. |
| [five-vertex-identities.md](../../other/edge-identities/five-vertex-identities.md) | Five-vertex patterns at successors of singular cardinals |
| [two-deletion-maps.md](../../other/edge-identities/two-deletion-maps.md) | Two deletion maps, coherence and the gap between finite patterns and finite ambient sets |
| [finite-face-countdown.md](../../other/edge-identities/finite-face-countdown.md) | Finite countdown with a proposed Goodstein lower bound, short of the target strength |
| [greedy-replies.md](../../other/subtle-cardinals/greedy-replies.md) | Greedy shifts that depend on Friedman's work. Set aside. |
