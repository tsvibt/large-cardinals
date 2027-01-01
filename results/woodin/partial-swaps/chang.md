> **Provenance.** Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/chang.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Chang transfer and a failure of choosing the vertices in stages

31 December 2026 · Paper result in ZFC · Redirect

There is a sharp distinction here between fixing **one set** of vertices and being able to supply **new batches** against every subsequent request. Even countably infinite batches in the auxiliary infinite problem, all arities, an initial bound fixed before all requests, and the requirement that every new vertex meet a dense family of tests do not repair that loss. The finite statement below follows in ZFC.

## Why this particular region

The gap investigated is two-cardinal transfer at $(\omega_2,\omega_1)\to(\omega_1,\omega)$, or Chang's conjecture (CC). It overlaps the Erdős region in consistency strength. The [project questions](../../program/questions-by-cardinal/README.md) mention higher Chang transfer under hugeness. The operation tested here is color omission on triples, independently of any application algebra.

* By Silver and Donder, CC is equiconsistent with an $\omega_1$-Erdős cardinal. See [Cox and Shelah, *Club Chang's Conjecture*](https://arxiv.org/abs/1809.09280) and [Neeman and Susice, opening discussion](https://math.ucla.edu/~ineeman/ccsq.pdf).
* In [Todorčević, *Coherent sequences*, Theorem 20.12 and Remark 20.13, p. 146](https://www.math.toronto.edu/~stevo/cseq.pdf), CC is equivalent to asking that every $f:[\omega_2]^3\to\omega_1$ omit a color on the triples of some uncountable set. In particular **bounded** color range there would suffice. CC gives bounded range on all finite arities at once by taking a substructure closed under the coloring.
* Thus the infinite source has a close, exact precedent. Searches for finite analogues of Chang transfer, two-cardinal partition identities, and uncountable sets of reals with bounded colors did not locate the finite test below. Its ZFC proof settles the design decision independently of priority.

CC plus $2^{\aleph_0}=\aleph_2$ suggests labeling triples of reals by countable linear orders. One uncountable set suffices to bound all its well-ordered labels by a countable well-order, ignoring ill-founded labels. Conversely, assuming $2^{\aleph_0}=\aleph_2$, this single-set assertion for triples gives CC by coding the ordinal color $\xi$ by an order of type $\omega+\xi$ and using Theorem 20.12. One can ask that the set also avoid containment in every meager set after adding $\aleph_2$ Cohen reals over a model of CC. Label those reals by their coordinates. Every uncountable subfamily escapes every meager Borel set since a code for that set uses only countably many coordinates. CC's bounded-color property survives ccc forcing since the possible values at each tuple are countable and hence bounded. For the parallel argument with a stationary variant see [Garti and Zhang, §2](https://arxiv.org/pdf/2007.05935).

## A finite question

Use $[n]=\{1,\ldots,n\}$. Given $k\ge1$, is there $N>k$ such that the following always works? Label each **nonempty subset** of the binary words of length $N$ by a linear order of $[N]$. There is no continuity condition on the labeling. A version using triples alone is a weakening.

Keeper selects one linear order $B$ of $[N]$ and starts with $p=k$. In each of $k$ rounds Challenger submits a subset $U$ of $[N]$, a binary word $w$ and a set $S$ of marked positions. Keeper supplies a list of $N$ binary words of length $N$, chooses active or inactive for that list, and chooses a proposed $B$-minimum for $U$ or declares it empty. All these choices persist. Keeper then advances to some $p<q\le N$.

For every **strictly older** list expose its first $p$ words. Apply all of the following tests.

1. All exposed words across these lists must differ pairwise through $q$. For an active list each exposed word must agree with its own $w$ on some interval $(a,b]$ with consecutive marks $a,b$ of its own $S$ both in $(p,q]$. For an inactive list require $S\cap(p,q]=\varnothing$.
2. The proposed minimum of each older $U$ must be the $B$-minimum of $U\cap[q]$, with the empty declaration meaning that this intersection is empty.
3. For each nonempty subset of exposed word occurrences let $L$ be the label on their **full words**. At its first test Keeper commits to a function $g:[N]\to[N]$ and one of two rules. At this and every later test $g([p])\subseteq[q]$, and either $g$ embeds $L|[p]$ into $B$ or $g(1),\ldots,g(p)$ is strictly decreasing in $L$, according to the chosen rule. Addresses of words are by list and index.

Replace $p$ by $q$ and repeat. Keeper must win. This is a $\Pi^0_2$ sentence with a primitive recursive finite minimax test.

**Example.** For $k=2,N=5$ with every label the usual order use that order for $B$ and identity embeddings. If $4$ or $5$ is missing from the first $S$, put $q$ equal to a missing one at the second inspection and use $q-1$ as the first cut, inactive. Otherwise take cuts 3 and 5, active, and match bit 5 of $w$. In either case the first two bits distinguish the at most four relevant words. Announce the minimum of the first $U$ through the planned final cut, or emptiness. The second batch is never inspected.

## Why it collapses

**Lemma in ZFC.** Fix $f:[\omega_2]^{<\omega}\to\omega_1$. A player can announce a countable ordinal $b$ before $k$ requests and then supply a fresh countably infinite set after each request, avoiding an arbitrary countable forbidden set supplied then. Every finite subset of the accumulated points always has color below $b$. Here $k$ is any natural number.

For a countable position $A$ set $b_0(A)=\sup\{ f(s)+1:s\in[A]^{<\omega}\}$. Recursively take $\aleph_2$ pairwise disjoint countably infinite blocks outside $A$ and color each $D$ by $b_r(A\cup D)$. A subfamily of size $\aleph_2$ has a common value. Use that value as $b_{r+1}(A)$, recording the subfamily. It bounds all the old colors as well. After a request at most countably many recorded blocks are forbidden. Choose a surviving one and continue. The induction starts at $b_k(\varnothing)$. No partition theorem is used.

**Transfer to finite tests.** Suppose some $k$ has bad labelings and winning Challenger strategies for every $N>k$. Work in the extension adding $\aleph_2$ Cohen reals $x_\alpha$, and fix a free ultrafilter $D$ on horizons there. Interpret the label on each finite nonempty set of indices by the $D$-limit, comparison by comparison on positive integers, of the orders labeling the corresponding $N$-bit prefixes. The reals are distinct and every finite list of comparisons obeys the linear order laws. Color by order type for a well-order and zero otherwise, also zero at the empty set.

Apply the lemma. Choose a countably infinite well-order of type strictly above its bound and use its restrictions for $B_N$. We will defeat the proposed strategies on a $D$-large set of horizons. At any round take the $D$-limits of their three challenges bit by bit on positive integers. The resulting triple of reals has a name on countably many Cohen coordinates, even though the ultrafilter need not have small support. Indeed each real admits a nice name using countably many coordinates by ccc. Forbid these coordinates and obtain the next block from the lemma. Enumerate it without repetition and use the first $N$ of its reals truncated to length $N$ for the list.

* If the limiting $S$ is finite choose inactive and put the birth cut past its last mark. If infinite choose active. Every fresh real agrees with the limiting $w$ on infinitely many complete consecutive marked intervals. Each demand for a match beyond a fixed integer is dense open in that Cohen coordinate over the intermediate model containing the three limiting challenges and generated by their countable support.
* Select the minimum in the infinite well-order for the limiting $U$ if nonempty. Put the birth cut past its index. Otherwise declare emptiness.
* At each inspection $p$ is an ordinary integer. Only finitely many subsets of occurrences are tested. For a new one, choose a genuine embedding into the common well-order if well-founded, and an infinite descending sequence otherwise. Use the same choices forever for this subset, truncating their graphs to each horizon and filling unused arguments arbitrarily.
* Choose an ordinary $q>p$ sufficiently large for all pending requirements. This includes distinguishing the finitely many exposed reals, reaching their required marked intervals, covering all needed function values and satisfying the birth requirements above.

Every test just passed uses finitely many stabilized bits or comparisons, so passes at a $D$-large set of horizons. Full-word labels cause no issue because those were evaluated on exactly these prefixes before play. Off the surviving horizons complete moves arbitrarily wherever possible. A finite intersection after $k$ rounds contradicts the purported winning strategies. The argument in the extension proves the arithmetic conclusion in ZFC by the forcing theorem.

**What was lost.** The infinite source wins with a *fixed uncountable set* before any request, and controls triples across mutually incompatible continuations. The finite game checks triples along each individual continuation. Even making the batch sizes grow with the cuts and checking every nonempty subset does not bridge that gap. The lemma rules out arguments that rely just on countably supported obstacles and boundedly many nested choices. A viable new version must force simultaneous compatibility between continuations. A global table of finite answers would change the statement, and the argument above gives no upper bound for that modification.

Paper proof only. No Lean verification or computational strength inference. Redirect the online version.
