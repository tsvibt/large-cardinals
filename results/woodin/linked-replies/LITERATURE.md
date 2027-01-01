> **Provenance.** Imported 2026-12-31. Source: branch cardinals/woodin-replies, commit ec684dfba33f, path jobs/2026-12-26-cardinals-woodin/LITERATURE.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Literature review for the Woodin reply games

26 December 2026 · [Main statement](README.md) · [All finite lengths](TRIPLES.md) · [Earlier pair proof](PAIRS.md)

## Verdict

The target is a short finite problem near the strength of one Woodin cardinal. Write $W=\mathrm{ZFC}+$ “there exists a Woodin cardinal.” There are two distinct standards here.

* **Same arithmetic strength.** A natural finite $P$ with a reversal over PA to $\operatorname{Con}(W)$ or arithmetic reflection for $W$, proved from a stronger theory if necessary.
* **A consequence of $W$.** A numerical $F$ proved in $W$, with a substantial lower bound sought below $W$. If $W$ is consistent, PA cannot prove such an $F$ implies $\operatorname{Con}(W)$.

I did not find a verified example meeting the first standard specifically for one Woodin, or a statement of the full word rule. This is a bounded search result. **There is prior art for each of the separate ideas** of finite games using earlier responses, asking one strategy to constrain multiple outcomes, simplifying payoffs by reflection, and using finite tests for projective games. The conjunction to search for is a common cut chosen after a tuple of public outcomes, private defenses linked by their actual responses on a fixed attack, and no external adequacy predicate.

**Update after the three-play investigation.** [The new proof](TRIPLES.md) gives ZFC for every finite list length. The earlier graph argument below remains an independent proof for pairs. The candidate can no longer give the proposed PA reversal to consistency of ZFC or a stronger theory, assuming ZFC is consistent. The one-Woodin calibration below concerns the honest infinite game.

## Finite statements and determinacy

### Taranovsky's estimators

[D. Taranovsky, *Finitistic Properties of High Complexity*, §§4–6, especially Definitions 6.3–6.4 and Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html) ([arXiv record](https://arxiv.org/abs/1707.05772)). This is the closest determinacy comparison I found. For a primitive recursive predicate $P(n,X,Y)$ and a sufficiently good estimator $s$ of level $q+2$, $q>0$, two players produce bits $X,Y$. To succeed, player I must have
$$
\forall b\in s\ \exists a\in b\ P(a,X,Y).
$$
Player II uses the same condition with $\neg P$. Success can overlap. For given finite data there is a finite bound on the inspected bits and a primitive recursive winner test. Theorem 6.7(a) gives an equivalence with lightface projective determinacy when all levels and predicates are used. Part (b) treats the extra real parameter with one more estimator level.

The key distinction is in the **quantification over tests**. Already at level zero a valid notion depends on a function bounding how large the second number must be relative to the first. Higher validity quantifies over competing valid notions. One cannot substitute an arbitrary finite bag or the mere existence of a bag for “sufficiently good.” The subsequent *Axiomatization* section proposes a theory with extra predicates. The author describes the intended further equiconsistency as an expectation. I found no PA reversal for a parameter-free numerical principle at exactly one Woodin there.

There is real overlap with the compactness step here. Taranovsky takes a finite subcover of opposing strategies by successful tests, and in the other direction extracts an infinite strategy from compatible finite fragments. In our argument compactness runs over tuples of outcomes and the bounded *first* input. We get to bound the board size, with no converse extraction of an honest infinite defense from successes at successive cuts.

### Friedman's self-generated tests

These comparisons matter because merely having earlier moves generate later demands is well established.

| Source and status | Rule and reported strength | Comparison |
|---|---|---|
| H. Friedman, [FOM 363, §§1–3](https://fomarchive.ugent.be/2009-September/014014.html), announcement | Alice may form later tuples from factorials and integers in Bob's previous partial functions. Bob extends a function and must keep promises checkable against the final function. The strong game adds a bound on its values on a prescribed initial domain. Theorem 1.3 reports an equivalence over ACA with $\operatorname{Con}(\mathrm{SMAH})$ in his notation. | Direct precedent for replies generating later attacks. The choices are made online in one game. Our private witnesses may see the whole list, and the fixed public strategy must work across counterfactual plays. I did not verify the much stronger “wild” claim in this post. |
| Friedman, [FOM 391, §2](https://fomarchive.ugent.be/2010-February/014397.html), announcement | The vector reduction games have a prescribed finite survival length and explicit bounded variants. Theorem 2.8 reports equivalences with $\operatorname{Con}(\mathrm{SRP})$ over $\mathrm{RCA}_0$ for Propositions 2.2–2.7. | A survival requirement alone is familiar. Here one party's responses must be passed together with the requirement of a single cut across several tests. |
| Friedman, [FOM 433, §§3–5](https://fomarchive.ugent.be/2010-June/014848.html), announcement | In a downward order-invariant game on rational tuples, find a chain of finite positions closed at the next stage under forming tuples of earlier coordinates and zero. The winning sets must persist together with their upper shifts. Proposition 5.1 is $\Pi^0_2$. Proposition 5.2 adds an explicit norm bound. Theorem 5.3 reports equivalence of both with $\operatorname{Con}(\mathrm{SRP})$ over EFA. | Here whole winning sets are linked across stages. The winning set is a kernel of a finite directed graph. There is no choice of a public strategy with an output word hidden until after the play. |
| Friedman, [*Finite Tangible Incompleteness*, December 2023, §§2–4](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2023/12/TangIncFin121323.pdf), manuscript | A choice function for a reflexive symmetric relation has free range. Its own coordinates and midpoint generate the inputs of bounded term depth where it must work. There is also a lower-shift invariance requirement. Theorem 4.5 states equivalence of the two finite versions with $\operatorname{Con}(\mathrm{SRP})$ over PRA. | This is the clearest comparison for a witness generating its own test domain. It includes an argument through an infinite invariant maximality result, with dependencies on other manuscripts. I have not audited that chain. |

Here $\mathrm{SRP}$ is the scheme over ZFC asserting for each positive standard arity a limit ordinal with the stationary Ramsey property at that arity. It is distinct from the single internally quantified $\mathrm{SRP}^{+}$.

Further checks on neighboring strengths. [FOM 406, Theorem 3.2](https://www.fomarchive.ugent.be/2010-March/014488.html) reports a Ramsey-to-measurable consistency interval for a finite tower problem over SEFA. Its printed Proposition 3.1 uses an unbound size parameter $r$ and a reference to $A_4$ for variable tower length. [FOM 761, Theorem 6.1](https://fomarchive.ugent.be/2017-April/020444.html) reports an EFA equivalence of FUGE/2 with consistency of HUGE. I treat both as leads. I found no proof of a Woodin-specific result in these sources.

For comparison, [Hu's preprint, Theorem A](https://hexagonmath.org/pdf/2612.03816v1#page=2) states the PA equivalence of unbounded Laver periods with *uniform arithmetic reflection* for the separate finite-order hugeness axioms and for the indicated wholeness theories. That conclusion is stronger than equivalence with ordinary consistency. Here we have no corresponding arithmetic reversal. No transfer of the Laver lower bound follows from the presence of an operation on strategies.

## The infinite game is equivalent to lightface determinacy

There is a sharper identification than the equiconsistency recorded in the first two drafts. In ZFC let $G$ assert that for every parameter-free arithmetical infinite rule in the word version, some side has a public strategy ensuring honest defensibility on each outcome. The same result holds for the whole-table version and also on restricting to recursive local rules. An honest defense must work indefinitely for every opposing input, with the choice of the private input and defense made after seeing that opposing input and the completed public outcome.

**Corollary of the published determinacy results and the tree coding.**
$$
G\quad\longleftrightarrow\quad\mathrm{Det}(\Delta^1_2)
\quad\longleftrightarrow\quad\mathrm{Det}(\Sigma^1_2)
\qquad\text{(all lightface).}
$$

1. For the forward direction use complementary lightface $\Sigma^1_2$ payoffs. Write each as existence of a word selecting a well-founded tree. Blue advances in the tree selected by Red and Red advances in the tree selected by Blue. The two paths are independent. When one side can select a well-founded tree for the opponent, its own tree has an infinite path for every opponent selection. This implements the payoff without requiring the rule to attest complementarity. The tree normal form reads synchronized prefixes. Dummy moves or delayed checking of prefixes preserve paths. Coding integer games by runs of bits with a loss for a permanent stall preserves the pointclasses. See [the detailed construction](woodin-cardinals-and-bounded-replies.md#3-calibration-of-the-infinite-question).
2. Martin's theorem in [Koellner and Woodin, *Large Cardinals from Determinacy*, Theorem 6.3, p. 147](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=147) gives the less obvious implication from lightface $\Delta^1_2$ to lightface $\Sigma^1_2$ determinacy over ZF + DC.
3. Let $P$ be the plays on which Red fails honesty and $Q$ those on which Blue fails. Both are lightface $\Sigma^1_2$, since failure says that some incoming input defeats every proposed choice and reply table at a finite stage. Open determinacy and intersection of adverse inputs give $P\cap Q=\varnothing$. Apply $\Sigma^1_2$ determinacy to the **single** Blue payoff $P$. If Blue wins, Blue avoids $Q$. Otherwise Red avoids $P$. This also handles draws.

[Neeman, *Determinacy in L(R)*, Corollary 6.12, p. 55](https://www.math.ucla.edu/~ineeman/detLR.pdf#page=55) gives lightface $\Delta^1_2$ determinacy in the extension collapsing one Woodin to countable. [Koellner–Woodin, Theorem 6.1, p. 145](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=145) gives an inner model of $W$ in the other direction. Hence $G$ has exactly the consistency strength of $W$. The full numerical upper bound follows because a tree of bad boards at every size for fixed $k$ would have a branch computable in $0'$, and hence an arithmetically definable code. Apply $G$ in the extension and use compactness there. The conclusion is arithmetic. See [the detailed compactness proof](woodin-reply-table-relay.md#4-why-a-single-woodin-proves-the-finite-assertion) for the independent route through Neeman's Corollary 6.10. This reasoning does not infer that the generic strategy already existed in the ground model.

### A smaller bound encountered en route

With a fixed initial word and two plays the earlier payoff has the form
$$
A\setminus\{y:\exists x\in A\ \neg O(x,y)\}
$$
with $A$ analytic and $O$ open. For the arithmetically selected bad board both sets in this difference are **lightface** analytic. In particular, for the all-ones input this fits level two of the lightface coanalytic difference hierarchy by taking complements in reverse order. [Martin, §5.3, Exercise 5.3.1 with $\alpha=0$](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=269) and the explicit [statement of Martin's result in Le Sueur, p. 2](https://arxiv.org/pdf/1411.1106#page=2) give determinacy from $0^\#$. This improves the earlier measurable bound even while keeping the payoff method. The [pair proof](PAIRS.md) bypasses that method entirely and gives ZFC.

## What one strategy must do across several outcomes

**Synthesis from hyperproperties.** The abstract outer condition has an exact established description. Fix $k,N,D,T$ and precompute the relation $R_D$ of lists which succeed for every bounded start. The public assertion for this side is
$$
\exists\sigma_D\quad [\sigma_D]^h\subseteq R_D.
$$
This is universal trace synthesis on a finite horizon. For example one can write a finite disjunction over the accepted lists and, within each disjunct, specify every bit of each trace by its time index. A finite action schedule encodes which player sees the current bit. Repetition of traces is allowed. The disjunction can be enormous. This is a semantic translation, with no bound on the $N$ needed to make the assertion true.

* [Finkbeiner, Hahn, Lukert, Stenger and Tentrup, *Synthesis from hyperproperties*, Theorem 7](https://doi.org/10.1007/s00236-019-00358-2) proves undecidability for unrestricted universal HyperLTL synthesis with more than one universal trace quantifier. This concerns a different input problem on infinite traces. For fixed $k,N$ our check is finite. It would be erroneous to infer an independence result here.
* [Maubert and Pinchinat, *Uniform Strategies*, §2](https://www.bastien-maubert.fr/Publications/loft2012.pdf) distinguish requirements quantified over the outcomes of a proposed strategy from those over all plays. The first distinction is essential here. The linked game asks for a joint existential certificate on a list of outcomes. It does not ask that private replies form one observation-based public strategy.
* [Galvin and Scheepers, *Baire spaces and infinite games*, §§1–2, Lemma 5 and Theorem 6](https://arxiv.org/pdf/1401.6061#page=5) discuss multiboard Gale–Stewart games and a game of Laver's. In the latter, the set of coordinate plays must contain every outcome of some strategy for the second player. Ordinary multiboard games permit decisions based on several coordinates at once. Our public strategy sees just its own history. The tuple enters later.

### Descriptive graph theory supplies the earlier pair proof

* [B. D. Miller, *A generalization of the $\mathbb G_0$ dichotomy and a strengthening of the $\mathbb E_0^{\mathbb N}$ dichotomy*, Theorem 1](https://glimmeffros.github.io/publications/E3.pdf#page=2) is the crucial theorem. It gives a countable Borel cover or a simultaneous continuous homomorphism for a double sequence of analytic digraphs increasing in the second index. Repeating the two conflict graphs alternately and holding the second index constant gives the required color-sensitive alternative. Ordinary countable Borel coloring of the union of our two graphs would demand more than necessary.
* [Conley, Marks and Tucker-Drob, *Brooks's theorem for measurable colorings*, Proposition A.1](https://arxiv.org/pdf/1601.03361#page=19) is a close precedent for upgrading regularity to Borel two-colorability using odd walks and the graph dichotomy. Its statement concerns locally countable Borel graphs and ordinary two-colorings. The present forbidden pairs can be different for each color and have uncountable sections. Our analogue of odd walks is reachability between signed literals.
* [R. Thornton, *An algebraic approach to Borel CSPs*, Theorems 1.11 and 5.7, Corollary 6.4](https://arxiv.org/pdf/2203.16712) places the problem among Borel constraint satisfaction problems. An arbitrary solution to a Borel instance need not give a Borel solution. The input used here is a **canonical** solution definable again in every forcing extension. Effectivizing an already existing Borel solution would by itself be insufficient. The majority operation helps explain the difference between two and three entries, as illustrated in [§6 of the pair proof](PAIRS.md#6-triple-constraints-really-can-occur).
* The analytic enlargement in the finite-transmission argument has a standard interpretation. For an analytic hypergraph, an analytic independent set lies in a Borel independent set by first reflection. See [Zapletal, *Hypergraphs and proper forcing*, §6](https://people.clas.ufl.edu/zapletal/files/actionable2.pdf). Apply this to the complement of the open joint-success test. For finite powers, successive Lusin separations suffice and are given in [the earlier proof](woodin-reply-table-relay.md#6-which-changes-bring-the-upper-bound-down). For the full word the output space is uncountable. Projecting a Borel relation over those outputs can lose Borelness.

## Other comparisons and remaining gap

* [Bagaria and Lücke, *Patterns of Structural Reflection*, Theorem 1.28](https://arxiv.org/pdf/2210.07120#page=9) characterize a Woodin $\delta$ by product reflection below $\delta$ for each family of structures in $V_\delta$. A common cutoff works for the family. Factors, products, and maps can be infinite. The [first note](woodin-cardinals-and-bounded-replies.md#1-benchmarks-and-choice-of-target) explains the obstruction from cycles of distinct prime lengths to a direct finite version.
* [Steel, *A stationary-tower-free proof of the derived model theorem*, Lemma 2.1](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf#page=4) takes fewer than $\delta$ many $\delta^+$-complete input measures and a target completeness $\gamma<\delta$. The output transformation of towers respects prefixes and reverses well-foundedness, including in small extensions. Our delayed error test exploits a related quantifier reversal on paths. It does not construct or recover towers of measures, and one should keep track of the supplied input family.
* [O. Finkel, *The Determinacy of Context-Free Games*, Theorem 3.3](https://arxiv.org/pdf/1112.1186#page=7) obtains equivalence to effective analytic determinacy already for real-time one-counter Büchi game languages. Finite machines can describe infinite winning conditions of high strength. The acceptance of an infinite run is essential there. A primitively checkable board-size assertion needs a further argument.

**Search coverage.** I used web and arXiv full-text searches, followed chapter and theorem references, and checked FOM postings and author manuscripts. Query families included arithmetic and finite combinatorial consequences of a Woodin, finite approximations to projective determinacy, estimators, finite game incompleteness, invariant choice and greedy games, multiboard and uniform strategies, hyperproperty synthesis, Borel constraint satisfaction, two-colorability, and simultaneous graph dichotomies. I distinguished statements in the source, research announcements, and deductions made in these notes. I did not audit all cited proofs, search unpublished correspondence, or establish priority.

**What resolved the finite problem.** The [proof for all finite lengths](TRIPLES.md) uses [Lusin separation](https://people.clas.ufl.edu/zapletal/files/notesset3.pdf#page=60) and [Martin's Borel determinacy theorem](https://doi.org/10.2307/1971035). [Splitting a long Boolean clause into triples](https://www.cs.dartmouth.edu/~deepc/Courses/S19/lecs/lec19.pdf#page=4) is standard. The additional argument checks compatibility with the analytic tests for prefixes and obtains a Borel assignment by two nested iterations. I found no source giving that particular argument in the comparisons above. The result for these boards uses more information than arbitrary satisfiability of a Borel constraint system.
