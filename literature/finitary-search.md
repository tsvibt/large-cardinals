> **Provenance.** Imported 2026-12-31. Source: local working notes of the Codex sessions, file notes/2026-12-30-finitary-search.md. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped, notes on local search tools restated or cut. Not peer reviewed.

# Finite large-cardinal principles beyond the first list

## What the wider search changed

**I would add five comparisons to the working list.** The strongest find is the 1998 tree manuscript. It has enough detail to extract a short rule on disjoint stars and to test the lower-bound argument. The most interesting one for games with memory is the free reduction rule. It asks how many times an answer must survive reuse. The other three isolate a single closure condition, the number of sample points inspected together, and a forbidden coordinate.

**Outside Friedman**, Finkel gives a genuine finite matrix example at inaccessible-cardinal strength by encoding proof search. Williamson gives a useful published variant in the Friedman line. The Laver line remains the clearest independent source of natural finite candidates. I found no comparable finitary large-cardinal lower bound by Shelah. I'm more confident in that assessment after the citation and author searches, but would make no claim of exhaustiveness.

I count principles where each instance, play, test and proposed witness uses finite data. The size sought can be unbounded. A relation specified by a finite list of order types counts. An arbitrary coloring of an infinite cardinal with only the *output* finite does not. I separate proof encodings because their strength can be chosen in advance.

| finite problem | what changes | evidence for strength |
|---|---|---|
| [tree insertion](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=9) | equal depth versus identical ancestors lying completely below the vertex | detailed draft, Zermelo versus a lower bound of consistency of finite degrees of subtlety. See the [proof issue and proposed repair](finite-stars.md#getting-all-order-types) |
| [free reductions](https://fomarchive.ugent.be/2010-March/014468.html) | a map must still work when its outputs become legal inputs | announced equivalence to $\mathrm{Con}(\mathrm{SRP})$ |
| [four nested independent sets](https://fomarchive.ugent.be/2010-April/014526.html) | add one implication between increasing tuples in the first two sets | announced equivalence to $\mathrm{Con}(\mathrm{SRP})$ |
| [stable richness](https://u.osu.edu/friedman.8/files/2014/01/CMI_ExplicPi01042018-2ilxsqy.pdf#page=4) | sample two selected points jointly with an arbitrary point | upper-bound sketch and claimed equivalence to $\mathrm{Con}(\mathrm{SRP})$ |
| [induced copies](https://u.osu.edu/friedman.8/files/2014/01/Pi01013006-2gf3fze.pdf#page=3) | forbid one number in a copy while preserving designated power vectors | abstract claims equivalence to $\mathrm{Con}(\mathrm{MAH})$ |

Several of these problems aim at the same strength. Here SRP adds a stationary Ramsey witness at each standard positive arity to ZFC, and MAH adds a strongly $j$-Mahlo cardinal for each standard positive $j$. The [earlier review](finitary-literature.md#shifts-kernels-and-invariant-choice) explains the correspondence of SRP and the finite subtlety schemes. EFA and SEFA denote arithmetic with exponentiation and with superexponentiation respectively.

## The tree result worth checking first

This concerns growing a tree by choosing parents. It is unrelated to the usual finite Kruskal problem of finding an embedding between two trees in a sequence.

In [Friedman, March 22, 1998, §§A2 and A4](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=5), fix $k,p$ and seek $n$. Vertices are $k$-sets from $0,\ldots,n-1$. Compare by the largest differing element, with a special root last. Start with the root. Choose vertices to insert in increasing order, allowing skips. An arbitrary table proposes a parent for a new vertex given a tree of earlier vertices. Consult it on every subtree obtainable by keeping the root and preserving each retained vertex's parent edge. Attach the new vertex to the **least** proposed parent. The whole current tree competes too.

The target is to have inserted all $k$-subsets of one $p$-set $E$.

- **Theorem A2.1′** asks for equal depths. [Theorem C.12](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=34) gives a proof in Zermelo set theory.
- **Proposition A2.2′** asks for the same set of ancestors $y$ satisfying $\max y<\min x$ for each target vertex $x$. This excludes the root. Equal depths can also be requested. [D.24–25](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=56) report that even dropping equal depths gives consistency of the finite subtlety scheme over $\mathrm{ACA}_0$. The upper theory has a single internally quantified subtlety assertion. The lower claim concerns consistency. The exact reflection strength remains a separate question.

**Why the example matters.** In [D.15](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=49), every tree used to encode the hard instances has height at most two. Remove the root. A new vertex either becomes a center or points to a center. We can even ask just for a common numerical label, the maximum of the target if completely below the new vertex, blank otherwise. This leaves a simple rule with a large-cardinal argument that can actually be inspected.

I found a problem with D.22 as written. Picking the first eligible type may **raise** the output when a history is extended. The last point of a comparison may also lie outside the permitted earlier history. The [separate note on disjoint stars](finite-stars.md) gives a counterexample to that monotonicity step and a proposed fix. It derives the upper bound directly from published Proposition B and works back to the statement of published Lemma 5.2. This is a proposed argument, with the external dependency identified. The original manuscript has much better evidence than a bare announcement, and still deserves checking.

## Four other finite tests

### When may old answers be reused?

[FOM 402, §§1–2, Proposition 2.5 and Theorem 2.7](https://fomarchive.ugent.be/2010-March/014468.html) takes positive $k,r,p$ and a board $\{1,\ldots,t\}^k$, with $t$ above a tower of twos of height $8krp$. Give **any** binary relation $R$ on the board.

1. Choose an alphabet $A$ of size $r$ and a map $f:A^k\to B^k$ on board alphabets. At each $x$, either fix $x$ or move along $R$ to a point of strictly smaller maximum.
2. No output can move by such a strict step to another output.
3. Extend the map $p$ times, each time retaining all old values, taking the previous codomain as the new domain and meeting the same two rules.
4. On the **initial** map count all distinct integers $v$ which occur as a coordinate of $f(x)$ for some $x$ with $v<\min x$. At most $k^k$ such integers are allowed.

This counts individual low coordinates. The Annals finite-function principle counts different output **tuples** whose entire maximum lies below the input. Another important difference for Replay Windows is that the obligation here is existence of a compatible chain of maps. No adversary picks the next query.

**A useful simplification.** For every stage with a successor one can take the next alphabet to be exactly the current alphabet together with all coordinates of its outputs. Given any chain, keep its initial domain, choose this smallest next alphabet and restrict the next map to it. Continue inductively. Each restriction retains the previous graph because the new alphabet contains the previous input alphabet, and its outputs fit because we included their coordinates. Freeness passes to restrictions. Conversely the smaller choices are allowed in the original problem. Thus the obligation is precisely to service the new tuples generated by one's own answers.

The post claims equivalence over SEFA to $\mathrm{Con}(\mathrm{SRP})$. It even claims a result with just **two** extensions in Proposition 2.3, with a differently printed bound on low coordinates. I used the unambiguous bound of 2.5 above. The two-extension claim does not settle the same question at the 2.5 bound.

### Four nested sets without a shift

[FOM 409, §§3–4 and 6, Proposition 6.1, Theorem 6.5](https://fomarchive.ugent.be/2010-April/014526.html) takes an arbitrary digraph on $\{0,\ldots,t\}^k$. Arrows start at tuples with every coordinate positive and strictly decrease the maximum. The stated threshold for $t$ is above a tower of twos of height $8k$.

Find independent sets $S_1\subseteq S_2\subseteq S_3\subseteq S_4$. Exactly $k$ distinct positive numbers occur among coordinates of $S_1$. For $i<4$, every tuple built from coordinates of $S_i$ and missing from $S_i$ must have an arrow into $S_{i+1}$. For $x<y_1<\dots<y_k$, impose just this extra condition

$$
(y_1,\ldots,y_k)\in S_1,\quad
(x,y_1,\ldots,y_{k-1})\in S_2
\quad\Longrightarrow\quad
(x,y_2,\ldots,y_k)\in S_2.
$$

This is the increasing-property variant. It needs neither rational coordinates nor a prescribed shift. It separates extension to four stages from the additional rule, which only mentions two stages. The equivalence over SEFA is announced there.

### Two samples in a finite approximation

[Friedman, April 20, 2018, Definitions 1.1–1.4 and §3](https://u.osu.edu/friedman.8/files/2014/01/CMI_ExplicPi01042018-2ilxsqy.pdf#page=4) uses $D=\{0,\ldots,kn\}^k$ and marks $n,2n,\ldots,kn$. An order-invariant relation depends only on comparisons and ties among the concatenated coordinates. Let $U(A)$ be the targets reached from $A$ by that relation with strictly increasing maximum. Find **nonempty** $A$ disjoint from $U(A)$ such that

- membership of $(q,n,2n,\ldots,(k-1)n)$ agrees with membership of $(q,2n,3n,\ldots,kn)$ for every $0\le q<n$,
- $A^2\times D$ and $A^2\times(A\cup U(A))$ realize exactly the same order types relative to the marks.

Both sample points may move in the matching realization. This detail avoids accidentally demanding the exact image equation. The source states the bound $n\ge(8k)!!$ in its own notation. Theorem 3.1 claims equivalence over EFA and §4 sketches the upper direction.

**Version control matters.** The [April 29 version, §4, FUIS/3](https://u.osu.edu/friedman.8/files/2014/01/CMIstatus042918-1qbagkz.pdf#page=5) changes the marks and compares $U(S)\times S^2$ with $(D\setminus S)\times S^2$. With $S=\varnothing$ both products are empty and stability holds. As printed, that formulation is trivial. The earlier text above explicitly requires nonemptiness. For a nonempty variant, matching even one sample already forces $S\cap U(S)=\varnothing$, since repeating a common point in the two slots would force equality between a point of the complement and one of $S$. I would test **one versus two samples** with all other clauses held fixed. The two texts do not settle that comparison.

### A copy that avoids one number

[Friedman, January 30, 2006, Proposition C and Theorem 3](https://u.osu.edu/friedman.8/files/2014/01/Pi01013006-2gf3fze.pdf#page=3) takes an order-invariant digraph on $\{1,\ldots,n\}^k$ with strictly increasing maximum along every edge. Put $b=(8kr)!$. Find an independent set $A$ such that every set of at most $r$ vertices outside $A$ has an isomorphic induced copy among the outgoing neighbors of $A$. Require the copy to have the same vectors made entirely of powers of $b$ (including $b^0$), and to avoid $b-1$ in **every coordinate**.

Without the forbidden coordinate, greedily include each vertex not hit by an earlier chosen one. The outgoing neighbors then equal the complement and each set is its own copy. The abstract attributes the jump to $\mathrm{Con}(\mathrm{MAH})$ over ACA to that exclusion. It supplies no proof there. This differs from the 2005 path-length and iterated-image tests already in the atlas.


## Outside Friedman

### Finkel gives a real example if encodings count

For each $p\ge0$, take a suitably constructed finite list of integer $3\times3$ matrices. Can any nonempty finite product equal the zero matrix? For this list the answer **no** is equivalent to consistency of ZFC plus at least $p$ inaccessible cardinals. Under the stated consistency assumption, $p+1$ inaccessibles suffice to prove the absence of a zero product, and $p$ do not. There are also versions with two automata on finite words.

This is a clean $\Pi^0_1$ example. The construction encodes a machine looking for a contradiction through a correspondence problem. Changing the theory changes the list. It is therefore less informative about what makes a particular simple combinatorial rule strong. See [Finkel's presentation, slides 23 and 29–30](https://webusers.imj-prg.fr/~olivier.finkel/talks/EXPOSE-TAMC-2017.pdf#page=29) and the [2019 paper](https://doi.org/10.1142/S012905411950014X). I checked the precise claim in the presentation and did not have the full text of the article.

### Williamson gives a published refinement

[Williamson, *Combinatorics in ZFC limbo*, §§5–6](https://intlpress.com/site/pub/files/_fulltext/journals/joc/2019/0010/0003/JOC-2019-0010-0003-a006.pdf#page=11) uses a domain capped by its distinguished grid. The top layer of the finite domain consists exactly of the points of $E^k$ with maximum $\max E$. In the [finite table version of the selection rule](finitary-audit.md#the-clearest-missing-finite-example) this is free. Delete everything above $\max E$ and every extraneous point at that height. Earlier answers are unchanged, since their recursions only see smaller maxima. All retained points at $\max E$ therefore keep their answers too. The converse simply drops the cap.

This is useful if we want a finite witness with a prescribed last layer. The paper's independence discussion refers back to Friedman's 1997 argument, and independence of the subset-sum application is explicitly conjectured at the end. The restriction to a finite order-type table is important here. An unrestricted graph on all natural tuples would fall outside this search.

### A finite variant for arbitrary table sizes

Write $\tau_N(1)$ for the first-row period of the size-$N$ Laver algebra, with the top entry represented by $N$. [Aguilera and Iannella, §5](https://arxiv.org/pdf/2610.06106#page=10) prompt three quite different questions about arbitrary sizes.

- Are the periods unbounded?
- Do they tend to infinity?
- Does each integer at least two occur infinitely often?

The last two are incompatible as simultaneous claims about the actual periods. Their Conjecture 1 says PA proves the limit assertion, while Conjecture 2 includes infinite recurrence. Unboundedness is compatible with recurrence. Taking a limit over **all** sizes would already give the classical assertion on powers of two.

Here is a version with exactly the classical content. For every $b$ there is $d\ge1$ such that **every multiple of $2^d$** has first-row period at least $b$. Indeed [Theorem 3.1 and the row description](https://arxiv.org/pdf/2610.06106#page=4) project the larger algebra modulo $2^d$ onto the dyadic table. At its first hit of the top entry the large row projects to a hit of the smaller top. It cannot hit earlier than the first small hit. Conversely choose the multiple $2^d$ itself. This deduction gives another formulation, with no additional strength established.

### Shelah and the nearest alternative route

I read the discussion just before Dream 2.3 in [Shelah, *Logical Dreams*](https://doi.org/10.1090/S0273-0979-03-00981-9) in full text. It leads to Paris–Harrington, Kirby–Paris, Ketonen–Solovay and Friedman. The passage explicitly includes analogies over PA. It supplies no additional Shelah theorem of the requested strength. The [earlier check of regressive pairs and identities](finitary-audit.md#what-shelah-contributes) remains my conclusion. Finite pattern descriptions can still quantify over infinite colorings. The finite growth results I found do not establish large-cardinal lower bounds.

A different possibility comes from [Taranovsky's ordinal terms, §§8.1 and 8.3](https://taranovsky.github.io/OrdinalNotation.html). Fix a finite alphabet coding the basic $C_i$ terms, charging for digits of indices. For each $m$ seek $L$ such that no strictly descending list of $L$ standard terms has its $j$th code of length at most $m+j$. This finite question is my consequence of his claimed well-foundedness under an inner model with a measurable cardinal. The tree of permitted prefixes is finitely branching, so unbounded lengths would give an infinite branch. I found no reversal giving that strength to this length bound. I would keep this as a source of finite tests with an upper bound only.


## Checking the highest claims against their rules

An announcement can have a precise consistency claim and still fail on its first move. The following objections apply to the linked formulations only.

### A one-move obstruction at the rank-into-rank level

[FOM 364, Wild Anticipation, §3](https://fomarchive.ugent.be/2009-September/014016.html) places its proposed game between consistency of I3 and I2. Take $k=n=1$, $s=9!$ and the empty relation. Alice plays $8!$. Rejection needs a related witness, so Bob must define $g(8!)>8!$. His final domain is the singleton $\{8!\}$ because he can add just one argument. At $r=9$ the cross section fixes zero coordinates and is $g$ itself. The required self-map on the domain intersected with $[8!,9!)$ forces $g(8!)=8!$. This reads the stray $f$ in the diagonal-map definition as the map being defined. Under that reading Bob loses.

### The posted correction still fails

[FOM 367, §4](https://fomarchive.ugent.be/2009-October/014119.html) claims the finite internal upper shift theorem at the HUGE scheme, with a $k$-huge cardinal for each standard positive $k$. [FOM 368](https://fomarchive.ugent.be/2009-October/014123.html) changes the tuples to be tested from pairwise distinct to nondecreasing. Apply that change. Take $k=5$ and the empty relation. For stages 1 through 3 the agreement rule now forces every constant tuple from that stage's coordinate field together with zero.

In particular $0$ is in the first field. The section rule at stage 1 demands some $y$ in the second field such that the lower section of the shifted third set at zero equals that of the third set at $y$. The first section is empty because the shift fixes negatives and adds one to nonnegatives. The second contains the constant tail at $y$, since the second field lies in the third. This contradiction also applies when a bound on the rationals is imposed.

### Other quick checks

- In [FOM 372, §6](https://fomarchive.ugent.be/2009-November/014188.html), the distinct-coordinate versions 6.6, 6.7 and 6.10 allow all stages empty. No distinct-coordinate tuple of arity at least three is generated by zero alone. The extra section condition has no field elements to test. For 6.2 the full relation and two stages make the required nonedge at the zero tuple impossible as written. The earlier definition in §1 has an extra alternative allowing membership itself.
- In [FOM 379, §3](https://fomarchive.ugent.be/2009-December/014271.html), empty stages again suffice. A tuple made only of zero cannot have a strictly largest first entry, and both sides of the section test are empty. [FOM 382](https://fomarchive.ugent.be/2009-December/014275.html) explicitly supersedes the older series.
- In [FOM 385, Theorems 1 and 3–4](https://fomarchive.ugent.be/2010-January/014281.html), take the complete loopless digraph, $k=n=5$. The first extracted tuple is zero. The smaller nonneighbor option is impossible, so the third term is zero and the fourth is all ones. The required down clique contains the second and fourth terms, yet there is a downward edge between them.
- [FOM 401, §2](https://fomarchive.ugent.be/2010-March/014457.html) explicitly withdraws an earlier HUGE calibration of an upper-shift reduction. That discussion is about a different rule. It does not resolve the [finite formulation issues in FOM 406](finitary-audit.md#two-high-claims-to-keep-off-a-verified-chart).

### A live lead, still missing a precise proof

[Friedman, June 2023, §3.3, Proposition Q](https://u.osu.edu/friedman.8/files/2023/06/TangIncUpdate062623.pdf#page=9) asks for finite chains of pointed continuations of every length and claims equivalence to $\mathrm{Con}(\mathrm{HUGE})$ over EFA. The [author's index, item 121](https://u.osu.edu/friedman.8/foundational-adventures/downloadable-manuscripts/) says to remove L and P. It leaves Q listed. Definition 3.3.5 uses an unexplained $S$ when passing from the sequence to the section condition. Page 1 describes which reversals had manuscripts at the time. I would want the precise definition and reduction before assigning a strength.

I followed the newer citation in [Cheng, p. 18](https://arxiv.org/pdf/2609.22797#page=18). The [bibliography, p. 27](https://arxiv.org/pdf/2609.22797#page=27) identifies the relevant 2025c source as a manuscript in preparation. This gives a title to track, *Invariant Maximality, Finite Free Choice, and Finite Games*. I did not find a complete public finite HUGE proof there.

## Search coverage and confidence

I checked the earlier project reviews, followed citations, searched by subject and author, and checked selected source texts. The [forward citation index](citation-index.md) records **136 distinct OpenAlex IDs** from five queries covering 17 seed records, including 83 hits for the Annals paper and 32 for Dougherty–Jech before deduplication. These are title screens. Counts include duplicate versions and irrelevant hits. Index coverage varies, especially for preprints.

Separately I pulled text for 20 numbered items in [Friedman's manuscript catalogue](https://u.osu.edu/friedman.8/foundational-adventures/downloadable-manuscripts/) and collected 64 numbered text files from the [FOM series](https://u.osu.edu/friedman.8/foundational-adventures/fom-email-list/), checking selected definitions, proof steps and corrections against the originals. The files include duplicates and discussion material. The December 2023 UGent archive was not openly accessible, so I could not check post 960 there.

**My judgment.** This is enough to prioritize a mathematical audit and to choose comparisons for F and Replay Windows. For F I would check the star reduction first, especially what the table must see about old pointers. For Replay Windows I would use the smallest-alphabet version of free reductions and vary the number of extensions. I have much less confidence in negative claims about all authors, unpublished versions or unoccupied strength intervals. A printed consistency equivalence alone is weak evidence in this literature.

