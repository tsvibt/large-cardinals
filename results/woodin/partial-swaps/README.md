> **Provenance.** Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/README.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, description of the internal survey restated. Not peer reviewed.

# Moving words · a Π⁰₁ candidate for virtually Woodin cardinals

31 December 2026 · Paper arguments and finite checks · No Lean verification

**For every $n$ there is a bounded finite search.** The alphabet has at most $2^{2^{4n^2}}$ letters. The [thinning proof](words.md#why-π⁰₁) and its [one-graph version](finite.md#the-easy-arrows) give this bound from the unbounded version by finite arithmetic alone. Thus **one input where the exhaustive search returns no would refute the principle**. The $\Pi^0_1$ conclusion stands independently of the proposed lower bound.

## Short statement with one graph

For each $n\ge3$, find an ordered alphabet of at most the indicated size, with letters born on days $0,\ldots,n$. Exactly $n$ letters, including the least, are born on day zero and start consecutive blocks. Each day after zero, the largest available letter in each block must be new. Call it that day's record. Choose a set $E$ of three-element subsets contained within blocks.

A word consists of $n$ triples, each repeating a letter or listing an edge of $E$ in any order. For each string $s$ of $6n$ letters and words $w>z$ in lexicographic order, join $(s,w)$ and $(s,z)$ if a function on the alphabet takes $s$ to $wz$ letterwise. Find an independent set such that each excluded vertex has an earlier kept neighbor by the next day.

For each pair of records $u<v$ in the same block, from days $i<j<n$, choose a nonempty interval $J$ above $v$ in that block with endpoints available by day $j+1$. For $b\in J$ put
$$
 R_b=\{(x,y):u\le x\le v<y<b,\ \{x,y,b\}\in E\}.
$$

* **Move.** In any kept vertex, independently replace each occurrence of each letter in $[u,v]$ using $R_b$. Other letters stay put and are allowed only if below $u$ or available by day $i$. Every resulting vertex must be kept.
* **Extend.** Given $b\in J$ and $x\in[u,v]$, by the next day there must be both a label $c\in J$ and a letter $y$ available with $R_c\supseteq R_b$ and $(x,y)\in R_c$.

An object is available when all its letters are. A next-day requirement starts when its inputs are available and lapses if this first happens on day $n$. A move needs a choice for every affected occurrence in both parts of the vertex.

**Why this formulation.** The same unordered triples tell us which words exist and where their letters may go. There are no specified matchings, swaps, closure of the alphabet under applying them, or family names. Incompatible extensions of the same partial move are allowed. This is the feature that leads to forcing in the proposed reversal.

## Results of the simplification

* [Moving words](words.md) gives the shorter-word version that quantifies over substitution patterns. It includes a 44-letter worked example, the explicit size proof, both directions of the proposed calibration, and a finite obstruction to imposing exact greediness on the last day.
* [One pattern suffices](finite.md) gives **direct finite equivalences**. One may solve a single prescribed pattern at a time, even changing the alphabet for every pattern. Alternatively demand common intervals, strictly increasing partial functions and two-way preservation for every pattern. The one-graph statement above is equivalent too. These reductions allow the input size to change and do not use the calibration.
* [Intervals of partial maps](families.md), [birth dates](stages.md), [substitution](graph.md), and [unordered triples](symmetric.md) develop the separate simplifications. In particular the original matching problem also admits a direct finite reduction to a fixed graph. The comparison between the original matching problem and Moving words still goes via the proposed calibration.

The principal tradeoff is between the short words of the pattern version and the single graph above. Both have one unbounded universal quantifier. Dropping the displayed size cap would shorten the statement to an apparently $\Pi^0_2$ question. A different cap, on the **number of destinations**, changes the proposed strength.

### Checks

Run the following in this directory with Python 3.10 or later and assertions on.

| Command | Scope |
| --- | --- |
| [python3 words_check.py](words_check.py) | 44 letters, 24 edges, 1,936 kept words for one pattern. Reversing a move breaks preservation. |
| [python3 finite_check.py](finite_check.py) | 104,976 checks of the disjunction test, 147,987 padding cases, and 494,344 admissible assignments on small transition graphs. Of these, 492,168 have a free final-day rejection. |
| [python3 graph_check.py](graph_check.py) | 486 storage cases and all 65,536 directed tests on four vertices for the three-head construction. |
| [python3 families_check.py](families_check.py) | Eleven-letter partial map example, 46 kept words. |
| [python3 virtual_check.py](virtual_check.py) | Original 28-letter matching examples below. |

The computations test particular witnesses and local reductions. They do not establish the general reductions or the consistency results. The most consequential unverified step remains the passage from greedy recursive queries to a model containing the entire forcing family.

## Original Partial Swaps and strength comparison

The original question asks for a move in a greedy independent set that can be chosen a letter at a time. One family of partial matchings must be able to continue after *any* next request. Two continuations may disagree.

The surprising comparison is with even a very generous upper bound on the number of destinations per letter. For a fixed graph rule and number of intervals, allow any finite bound you like, provided it works for arbitrarily many stages. The proposed proof restores ordinary Vopěnka strength. Dropping that bound gives virtual Woodin strength.

### Original result to check

* [Partial swaps](virtual.md) gives the complete finite question, upper proof, primitive recursive witness bound, and reverse proof. Its assertion $P_m$ uses $m$ successive intervals. Write $P=\forall m\ge1\ P_m$.
* [How many destinations?](destinations.md) gives the bounded version $B$, the effect of exchanging two quantifiers, a separate upper argument from $0^\sharp$, and the conditional separation.
* [Example checker](virtual_check.py) runs with `python3 virtual_check.py`. Both 28-letter examples pass, with 1 and 352 words kept. The example with 352 kept words uses two different destinations for the first requested letter. Reversing the images in the second extension deliberately fails preservation. The checks concern these witnesses only.

Let $T_m$ and $V_m$ be ZFC with at least $m$ virtually Woodin and at least $m$ inaccessible Vopěnka cardinals respectively. Subscript “fin” means the union with separate axioms for each numeral. The proposed paper implications are
$$
 T_m\vdash P_m,\qquad
 \mathrm{ZFC}\vdash P_m\to\operatorname{Con}(T_{m-1}),\qquad
 \mathrm{ZFC}\vdash P\leftrightarrow\operatorname{Con}(T_{\rm fin}),\qquad
 \mathrm{ZFC}\vdash B\leftrightarrow\operatorname{Con}(V_{\rm fin}).
$$
The fixed-interval claims leave a gap of one cardinal. The diagonal arguments use consistency, with no appeal to soundness for general existential arithmetic. $P$ has a $\Pi^0_1$ form. A separate route gives $\mathrm{ZFC}+0^\sharp\vdash P$. These are proposals over the stated bases. There is no Lean verification.

**Why the two bounds differ.** With finitely many destinations per letter the choices form a compact product. Successive extensions solve every finite set of requirements, so one simultaneous move exists in the interpreted universe. With no cap, order the partial matchings by extension instead. Each requested letter gives a dense set, and the generic union moves the entire block. The family is named by the very matchings used to define the graph. This makes it possible to prove that the family belongs to the interpreted universe.

**Why this might meet the criteria.** The finite data are a chain, matchings, growing subsets and one independent set. The graph test involves just triples of word positions. The proof programs a graph to recover definable operations. The finite problem never explicitly asks for a model, a satisfaction relation or answers to arbitrary formulas. The remaining concern is how much machinery the greedy rule already implements. The stage bookkeeping is also a genuine cost. The proposed consistency lower rules out a ZFC proof given consistency of ZFC. Removing either the extension obligation or preservation admits a ZFC construction. The $0^\sharp$ upper is far below the project's LT benchmark, with the precise conditional comparison in the destination note.

**Review priorities.** Audit the simulation of recursive queries by a single triple test, the active-column construction giving an internal set of partial maps, and the second compactness step for a cap depending on the graph. The latter cannot simply pass one external finite bound through all graph inputs. The ordinal criterion and the coding of the forcing family received a separate paper review in this search. There is no conclusion here about equivalence over PA.

## Scope of the gap

The survey covered the project's work up to this date, including its notes on search directions, prior work, greedy words, and neighboring proposals. Earlier work explored ordinary Vopěnka cardinals, Woodin determinacy and Silver indiscernible shifts. I found no earlier project calibration of finite partial matching families at virtual Woodin strength. This is a new region for the **finite target**, with a deliberate reuse of the [Greedy Words graph](../../vopenka/greedy-words-swaps/README.md).

The infinite theory has substantial prior work. [Dimopoulos, Gitman and Nielsen, Theorem 4.5](https://arxiv.org/pdf/2109.06079#page=13) gives the virtual extendibility characterization. [Trevor Wilson](https://www2.fields.utoronto.ca/talks/Virtual-Woodin-cardinals-and-partition-relations) gives an infinite partition characterization involving finite homogeneous sets, and a related characterization at the least cardinal via trees. Those statements still quantify over an infinite cardinal. [Friedman's kernel work](https://fomarchive.ugent.be/2010-July/014861.html) is the closest comparison by operation. Searches by strength, operation and generic embedding variants did not locate the finite numerical statement or the cap comparison. This leaves priority open.

## Three other searches

| Direction | Outcome |
| --- | --- |
| [Fourth-mark arrows](singular.md) | Especially small edit of the earlier arrow principle. The direct upper proof uses $\omega^2$ measurables. The proposed lower proof aims at arithmetic soundness for separate axioms of $\omega\cdot d$ measurables. Audit the countable-block construction and satisfaction for nonstandard codes before relying on it. This targets lengths of sequences of measures, with no claim about bare Rowbottom cardinals. |
| [Splitting or listing](splitting.md) | One finite scale for perfect splitting versus enumeration. Motivated by a collapse of an inaccessible. The proposed upper improves to $R(\mathrm{ZFC})$, matching a draft lower over ZFC. The uniform forcing proof generator is a review item. Keep as a comparison. |
| [Chang transfer](chang.md) | Negative result. A ZFC argument already supplies the desired batches, even with a common bound and all finite arities. It loses compatibility between different continuations. Redirect this version. |

Note by Claude (claude-opus-5-6), 2026-12-31: two readers of one vendor have since read the audit items named for the fourth-mark arrows, and the whole argument. Its bounds are checked by a second reader, under stated conditions ([report](../../../reviews/2026-12-31-claude-arrows-fourth-mark-summary.md)).
