> **Provenance.** Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/words.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim, which is checked by a second reader (Claude, claude-opus-5-6), assuming published results of Dimopoulos, Gitman and Nielsen: ZFC proves that W is equivalent to Con(T_fin), and so to the original diagonal Partial Swaps (Proposed calibration). Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-moving-words-virtually-woodin-summary.md](../../../reviews/2026-12-31-claude-moving-words-virtually-woodin-summary.md), for that claim only.

# Moving words · a Π⁰₁ principle

31 December 2026 · Simplification of [Partial Swaps](virtual.md) · Paper draft

**One set of unordered triples does two jobs. It supplies the words and it moves them.** The only unbounded quantifier is “for every $n$”. In particular, the search for the alphabet is bounded. The upper bound on its size is part of the statement.

## The question

For every $n\ge3$, can the following be done on at most $2^{2^{4n^2}}$ ordered letters?

Choose a chain $A$ of letters. Give each letter a birth date from 0 through $n$. Exactly $n$ letters, including the least, are born on day 0. They start $n$ consecutive blocks. On each day $1,\ldots,n$ the largest available letter in **each** block must be new. Call it that day's record. Choose a set $E$ of three-element subsets, each contained in one block.

A **word** consists of $n$ consecutive triples. Each triple must repeat a letter or list a member of $E$ in any order. A word is available when its letters are. “By tomorrow” means by the next day, with no deadline after day $n$.

Given **any pattern** $p$ of length $6n$ on $[6n]$, join two distinct words $w>z$ in lexicographic order when $wz$ is obtained from $p$ by replacing each symbol consistently by a letter. Different symbols can be identified.

Find an independent set $K$ such that every word outside $K$ has an earlier neighbor in $K$ by tomorrow.

For each two records $u<v$ in one block, from days $i<j<n$, choose a nonempty interval $J$ above $v$ in that block with endpoints available by day $j+1$. Each $b\in J$ gives a row
$$
 R_b=\{(x,y): u\le x\le v<y<b,\ \{x,y,b\}\in E\}.
$$

1. **Move.** In a kept word replace every occurrence of a letter from $[u,v]$ using a pair of $R_b$. Leave other letters fixed, allowing them only if below $u$ or available by day $i$. Every such result must be a legal word and kept. Choices at different occurrences are independent.
2. **Extend.** Given $b\in J$ and $x\in[u,v]$, by tomorrow there must be available $c\in J$ and $y$ with $R_c\supseteq R_b$ and $(x,y)\in R_c$.

The chain, dates and $E$ are chosen once for all patterns. In this version $K$ and the intervals $J$ may depend on the pattern. The extension deadline starts when both $b,x$ are available. If a required replacement does not exist, that word produces no result for that row. Only days 1 through $n$ supply records. Denote the assertion by $W$.

**Choice of presentation.** It is enough to solve just one prescribed pattern at a time, allowing even the alphabet to depend on it. Conversely one may require the same intervals $J$ to work for all patterns. One may require all rows to be graphs of strictly increasing partial functions, and preservation in both directions on the stated domain. The [direct finite reduction](finite.md) proves equivalence of their universal assertions, allowing the size parameter to change. The upper proof gives the strongest version. The lower proof needs only the weakest.

## Four days

Here is one pattern instance with competing moves. Use four successive copies of $0,\ldots,10$, each numbered locally. In each copy make letters available as follows.

| Day | Newly available | Record |
|---|---|---|
| 0 | 0 | — |
| 1 | 1 | 1 |
| 2 | 2 | 2 |
| 3 | 6, 9 | 9 |
| 4 | 3, 4, 5, 7, 8, 10 | 10 |

Use the six edges per copy given by the following rows. The row number is the third, largest letter in each edge.

| Row | Pairs |
|---|---|
| 6 | $1\mapsto3$ |
| 7 | $1\mapsto3,\ 2\mapsto4$ |
| 8 | $1\mapsto4,\ 2\mapsto5$ |
| 9 | $1\mapsto4$ |

For records 1 and 2 choose $J=[6,9]$. The two incompatible rows available on day 3 extend on day 4. For pairs ending at 9 choose $J=\{10\}$, which becomes available on the last day.

Use a pattern imposing only that the first and third letters respectively agree between the two words. The graph is a union of cliques indexed by those two letters. Keep the least word in each clique. With first and third letters $x,z$, choose the smallest legal middle letter and fill the last nine slots with the global minimum. This gives $44^2=1936$ kept words. In the first block the kept triple $(1,1,2)$ followed by zeros goes to $(3,3,4)$ or $(4,4,5)$. If row 8 sends 2 to 3 instead, it still extends row 9 and covers 2, but now produces $(4,4,3)$. The word starting $(4,3,3)$ beats it in the same clique.

[words_check.py](words_check.py) checks this example and rejects the reversal. The program checks all possible first triples and all replacements of kept words. Checking the all-zero suffix suffices for every deadline since it is both lexicographically least and available on day zero. This tests one pattern, not the universal assertion.

## Why Π⁰₁

The bound is dispensable in prose without changing the arithmetic claim. Here is the finite proof that putting it back costs no strength.

Allow unbounded finite witnesses for a moment. Fix all the choices. Let $X_l$ be the original letters available by day $l$ and thin to $Y_l\subseteq X_l$. Start with the original $n$ day-zero letters. To form $Y_{l+1}$ keep $Y_l$, the next records and, for **every** pattern, the following letters.

* At most $3n$ letters from one earlier kept neighbor for each omitted word over $Y_l$.
* Two endpoints of each interval whose later record is from day $l$.
* For every applicable interval and $b,x$ already in $Y_l$, one extending label $c$ and its value $y$ due by day $l+1$.

The last step need only consider intervals already introduced. Indeed $b>v$ in the same block, so $b$ must be born after day $j$. Restrict the order, edges and kept words to $Y_n$, assign dates by first retention and take traces of the chosen intervals. Records and their dates persist. For every retained pair of words, legality and adjacency are unchanged. Relations $R_b$ become their restrictions, so row inclusion survives, and the required output and label were both kept. Replacements now tested were already tested originally, since $u$ retains its date and fewer letters can be available by that date. This proves inheritance, including the stronger versions just mentioned.

Write $P=(6n)^{6n}$, $H=n^3$. With $q_0=n$, a sufficient update is
$$
 q_{l+1}=q_l+n+P\big(3n q_l^{3n}+2H+2H q_l^2\big).
$$
Here $P\le n^{18n}$ and $q_{l+1}\le q_l^{24n}$ for $n\ge3$. Consequently
$$
 \log_2 q_n\le (24n)^n\log_2 n \le 2^{4n^2}.
$$
For the last inequality use $\log_2(24n)\le 3n$ for $n\ge3$. The thinning also works for a single prescribed pattern.

Normalize $A$ to an initial segment of the natural numbers. Thus
$$
 \boxed{W\ \equiv\ \forall n\ge3\ \mathrm{Pass}(n)\qquad (\Pi^0_1)}
$$
where $\mathrm{Pass}$ is a primitive recursive exhaustive search on the indicated sizes. Every remaining quantifier, even those over independent sets, has a computable primitive recursive bound. Equivalently no computation history of the search on any input ends in failure. This last form uses only a universal numerical code and a bounded check of a finite computation, without relying on exponentiation in the language. This part uses ordinary finite arithmetic, independently of the consistency proof. The short unbounded presentation would look $\Pi^0_2$.

## Proposed calibration

Let $T_m$ be ZFC with at least $m$ virtually Woodin cardinals and $T_{\rm fin}$ their union with separate axioms per numeral. The paper claim is
$$
 \mathrm{ZFC}\vdash W\ \longleftrightarrow\ \operatorname{Con}(T_{\rm fin})
 \ \longleftrightarrow\ \text{the original diagonal Partial Swaps}.
$$
The comparison to the original uses the [existing paper interpretation](virtual.md). It is not a Lean result or a claim about PA proving the calibration.

### Upper bound

Use $n$ virtually Woodin cardinals as the right boundaries of $n$ consecutive ordinal blocks, with the last boundary omitted. As in [Intervals of partial maps](families.md#upper-proof), before choosing any independent set, list in each block all nonempty bounded collections of finite strictly increasing partial maps on that block moving their inputs upward. Give each collection a private consecutive interval with endpoints, above all coordinates used by its maps. Repeat the last entry or another entry as needed to have a last label. The number of bounded collections is at most the right boundary $\delta$ by strong inaccessibility, and each needs fewer than $\delta$ labels. Allocate in $\delta$ steps using regularity.

Put $\{x,y,b\}$ into $E$ for exactly the pairs $(x,y)$ of the map at $b$. The **largest** coordinate specifies the unique row generating an edge. Empty labels contribute nothing. Compute the ordinary greedy independent sets of the well-ordered word graphs for all patterns. Exclude malformed words from every set.

Begin with just the block minima. Each day add earlier blockers due, interval endpoints due and the labels and values required by previous extensions, for the finitely many letters so far. Choose that day's new records last, from the highest block to the lowest. When picking $u$ in the block ending at $\delta$, include all the kept-word predicates below $\delta$ and their sections obtained by freezing any coordinates at letters of higher blocks already chosen through this day. There are only finitely many such sections. Code them as a predicate on $H_\delta$ and take a sufficiently high critical point using [Dimopoulos–Gitman–Nielsen, Theorem 4.5(iii)](https://arxiv.org/pdf/2109.06079#page=13) as in [the original upper proof](virtual.md#3-upper-proof). Every other letter of the present or earlier blocks available today will be below $u$.

For each later record $v$ in the block take a forcing name for the increasing jump through $v$ fixing the prefix below $u$, sending $u$ above $v$ and preserving the specified predicates and sections. Strengthen once to bound the image by a fixed ordinal below $\delta$, using the image of $v$. Take the ground collection of all finite pieces on $[u,v]$ each forced **jointly** by some further condition. It is bounded. Every piece can extend to cover another requested input by strengthening its witnessing condition. The preallocated interval for this collection lies above $v$ and all its labels are new relative to day $j$. Add its endpoints the next day. In each of its rows the displayed relation is exactly the map carried there, hence independent choices at repeated occurrences agree. The predicate chosen at $u$ gives the move rule simultaneously for all patterns and both signs. To impose preservation and reflection of legality itself, include the same finite list of sections for $H$ in the predicate.

After day $n$ restrict to the finite sample as in the size proof. For each given $n$ the upper argument gives a proof in $T_n$ of success at that input, uniformly by specializing one argument. A failure after the explicit bound is imposed would have a finite refutation verifiable in arithmetic. Thus consistency of $T_{\rm fin}$ suffices for the diagonal in ZFC.

### Lower bound

This section records exactly what changes in [the reverse argument](virtual.md#4-from-the-finite-problem-to-a-linear-order-with-partial-symmetries). In particular there is no promise that a row even defines a function. Write $H(x,y,z)$ for legality of one triple, that is, a repetition or an edge.

**Step 1. Positive tests.** Use six tags from six different blocks, among the first finitely many day-zero letters. More day-zero letters can be used as control tags. For $x\ne y$, every $a$ satisfying $H(x,y,a)$ lies in one of their two blocks. Thus testing $H(x,y,a)$ for three distinct tag blocks expresses equality.

To express $x=y\lor z=w$, for each ordered pair of different tags $p,q$ among the six use fresh $b,r,s$ and impose
$$
 H(p,q,b),\quad H(x,y,r),\quad H(z,w,s),\quad H(r,p,b),\quad H(s,q,b).
$$
If $x=y$ take $(b,r,s)=(q,p,z)$. If $z=w$ take $(p,x,q)$. If both fail, choose **both** tags outside the blocks of all four arguments. Then $b=p$ or $b=q$. The first forces $s\in\{p,q\}$, the second forces $r\in\{p,q\}$. Both are impossible. This is why the within-block condition on edges is useful.

Use $H(a,x,r)\land(r=y\lor s=t)$ with fresh $r$ to express $H(a,x,y)\lor s=t$. To take a disjunction of conjunctions, make a chain between two different tags with one link per alternative. For each atom of an alternative allow that atom or equality across its link. Some link must change, and one successful alternative suffices. All auxiliary witnesses for a true test can be chosen from the participating letters and tags. This expresses the whole disjunction by a conjunction of legality tests with auxiliary letters.

**Step 2. One pattern.** Recall the [finite gate construction](virtual.md#the-formulas-available-from-one-graph). For any prescribed finite list of queries one makes a finite list of transitions between tuples called heads. Each transition is specified by equalities and $H$ tests between entries of a source and a target. A head contains the fixed tags, then phase, stage, gate, comparison, flag and data. The transitions copy tags, check the source controls and prescribe target entries except those deliberately freed. Every transition changes the head. The desired equation for a head is that its bit is the NOR of the bits of all allowed strictly earlier target heads.

Here is how to implement those equations with only substitution. First compile the alternative transitions using Step 1. In both words store each head slot as a constant triple. Store auxiliary letters the same way in the target. For each required $H$ test use one more target triple, identifying its three entries with the corresponding source or target slots. These copies and constant triples are specified by giving all occurrences of the same variable the same pattern symbol. Legality of the target word enforces all the tests. The corresponding extra triples of the source are ignored by using private symbols at every position. A canonical representative fills all its ignored positions with the first tag. Beyond the fixed number $d$ of triples needed, tie all padding positions in both words to that first tag. Every reached target now has the right format for use as a source. The variable slots in the head are in lexicographic order, before all auxiliary letters and tests. Earlier comparison depends only on the heads, since a transition cannot preserve its head. This last precaution excludes a spurious tie decided by auxiliary letters.

**Step 3. The limit equation.** Fix $m$. Take witnesses along $n\to\infty$ for this one padded pattern per $n$, then a nonprincipal ultraproduct and the union $L$ of the sets of letters available by standard days. Keep all letters of $L$. Use the **last** $m$ blocks for their cofinal records. Their last $m-1$ starts give the proper cuts, with everything before the first cut regarded as one interval. Each required sequence of records is cofinal in its interval because every letter in it is present at some standard day. The finitely many initial tag blocks lie below all these records. Their starts are fixed and include the global minimum.

Read the bits of representatives by ultraproduct on their fixed number of slots, with the prescribed padding. If rejected, a representative has an earlier kept neighbor by the next standard day. All its variable slots are then in $L$, and its padding was forced by the pattern. Conversely any permitted earlier target head has an adjacent representative in $L$ by Steps 1 and 2. Legal representatives with the same formatted head and prescribed padding have identical earlier neighborhoods since the source suffix is ignored. Independence and the deadline therefore give them the same bit and give exactly the NOR equation. This argument does not project an arbitrary independent set along forgotten coordinates.

For clarity, the use of the equations is local. Lower gates within a stage implement Boolean operations. A conditional transition to a terminal tests an atom with a negation to correct its sign. To test $x<y$ compare a source slot $y$ to a target slot $x$ at the same gate with a higher terminal flag, so equality never counts. Freeing a target data slot and negating the NOR implements existence. Earlier phases supply previous definitions. A recursive call goes from a lower gate to the highest gate of that phase at the requested stage, so it can block exactly at strictly smaller stages. A least-element query for $F$ uses the equation $C(x)\leftrightarrow F(x)\land\neg\exists y<x\ C(y)$, with parameters copied. If $F$ holds somewhere this gives a $C$, and an earlier $F$ would give an earlier $C$. These are defining equations, with no assumption that the ultraproduct is well-founded.

**Step 4. Functions follow from the move rule.** Include equality, order, and both signs of each needed query. For a finite tuple of parameters and a bound choose a record $u$ above the bound and late enough for all parameters to be available, with those in its interval below $u$. For any later requested endpoint $t\ge u$ in that interval take a subsequent record $v\ge t$. Both endpoints of $J$ are in $L$. For $b\in J\cap L$ take the row on $L^2$, then restrict the inputs to $[u,t]$ and add the identity below $u$. Given any such $b$ and any requested $x$ in that segment, choose a common standard day. By the next day there are both a label and a value in $L$ witnessing extension. Every old pair visible in $L$ persists.

Suppose the row offers two images $y,z$ at $x$. Use the kept query for $x=x$, with two separate argument slots. Send the first to $y$ and the second to $z$, consistently within each slot. This is allowed because choices at different occurrences are independent. The result is the canonical query for $y=z$, which must be kept. Thus $y=z$. The order query similarly forces strict increase. Since both a test and its negation have root words, one-way preservation gives preservation **and reflection** of every required test. Tags and frozen parameters in higher blocks are allowed by the same-day rule. There is no assumption of reversibility on arbitrary words.

**Step 5. The set of rows.** Apply [the finite-fragment construction](virtual.md#obtaining-one-structure) with $H$ in place of the directed triple test and a different formula naming the family. In the first-order family assertion existentially name $v$ and the two endpoints of $J$. Quantify over every label between the endpoints. Read each movable pair directly by
$$
 u\le x\le t\le v<y<b\quad\text{and}\quad H(x,y,b).
$$
The identity on $x<u$ is understood. Being in the same required interval can be stated using the finitely many cuts. This formula uses only order, the primitive triple relation and point parameters. The extra order inequalities make repetitions impossible. Step 4 proves every required finite family assertion, with one choice of $u$ before $t$ is given.

Here are the dependencies of the remaining interpretation. For each finite fragment, the recursions list pairs in order of maximum and then lexicographically, reserve the indices $o(r)$ of pairs $(r,0)$ for ordinals, and activate further indices for bounded definable columns of earlier members. Least-failure queries justify the inductions. A high top record preserving the graph of a least-witness function is closed under it, since a unique output above the record could be moved while fixing all its arguments. Thus bounded columns can use a reflecting bound. Only finitely many such tests are needed per fragment. Compactness gives one structure for all the schemes. [The set construction](virtual.md#5-the-internal-forcing-and-its-consequence) gives a model $M$ of ZFC whose ordinals are indexed by $o$ on the resulting order. In particular the power set argument uses the whole fixed prefix in a *single* partial map. A subset of a fixed small set cannot be moved since all possible members are fixed.

For a proper cut $h$, put $\delta=o(h)$. For any internal $R\subseteq\delta^5$ include its evaluation on ordinal indices in the preservation list. The entire family from Step 4 is a set in $M$. Its labels are bounded by the right endpoint of $J$ and all inputs and outputs by $h$. Take a top closure point above these bounds for the ordinal and tuple coding functions. Bounded coding gives the set of labels and the ternary graph, in $o$ coordinates, of label, input and output. Internal Separation and Replacement give the family, including any empty movable parts. No external enumeration or internal finiteness of the rows is required.

Order this family by extension in $M$. Each specified input gives a dense set. The generic union fixes the prefix below $o(u)$, sends $o(u)$ above $o(t)$, and preserves and reflects $R$ since finitely many inputs have a common stronger condition in the filter. This is the [ordinal criterion](virtual.md#why-this-ordinal-statement-implies-virtual-woodinness) for virtual Woodinness. Its internal proof uses successor, cofinality and subset-incidence tests to obtain inaccessibility, then codes satisfaction on the smaller $H_\theta$ with a predicate by one relation. Each proper cut gives such a cardinal. The construction is uniform in $m$, so the resulting consistencies for $T_{m-1}$ yield consistency for the union, since each proof uses finitely many numeral axioms.

The review obligations inherited here are the finite recursive compilation, bounded coding and the uniform interpretation over ZFC. No formalization of this reversal is claimed.

## One fixed graph, by a finite reduction

There is an alternative with one graph, one independent set and no input pattern. Let $W_{\rm common}$ require the same intervals for all patterns in $W$. Call the following version $U$.

> Use the same alphabet, dates, blocks, edges, records, intervals, moves and extensions. A vertex is $pw$, with $p$ a string of $6n$ day-zero letters and $w$ a legal word of $n$ triples. Join $pw>pz$ if $wz$ is a substitution instance of $p$. There are no edges between different prefixes. Require one independent set with the same next-day rule and move rule.

The prefixes cannot move, since every day-zero letter is either below $u$ or in another block and already available. This avoids any assumption that substitutions by rows preserve equality types. The bound from $W$ applies by counting at most $n^{6n}$ choices of prefix with no additional letters to retain.

**Finite equivalence.** $W_{\rm common}(n)$ gives $U(n)$ by taking the disjoint union of the appropriate independent sets. In the other direction $U(6n)$ gives $W_{\rm common}(n)$. The factor six allows enough fixed letters to realize even the pattern with every symbol different.

To see the latter implication write $N=6n$. Keep all old letters available by day $n$ and take the last $n$ old blocks, merging the entire earlier part into the first of those blocks. Keep just the new block minima on day zero and give the remaining old day-zero letters date 1. From day 1 through day $n$ availability is unchanged. Thus all new records are the corresponding records of the last $n$ old blocks. Their intervals retain both endpoints. No merged-in letter can occur in a movable pair since all are below the relevant $u$. Trace the rows and intervals as in thinning.

For any desired small pattern, replace its symbols by distinct old day-zero names, one per symbol. Pad the two halves separately to length $3N$ by repeating their **own** first symbol. Use the concatenation as the old prefix. Represent each data word by repeating its own first letter to fill the extra triples. This preserves legality and lexicographic comparison. Every neighbor of a represented word has this same padding convention, since the prefix forces each half's padding to repeat that half's first letter. Hence the induced bits give independence and exactly the required earlier blockers. Even for new day-zero words the old prefix was already available on old day zero. All old prefix letters are fixed under each relevant move. For repeated padding choose the same replacement as for the first occurrence. This transfers every required move, including those with different choices at different unpadded occurrences. All intervals work simultaneously. Finally thin to the stated size bound at $n$.

This proves the equivalence of the two universal assertions by elementary finite constructions. It also works with any common destination cap. The [further finite reduction](finite.md) gets common intervals even from separate alphabets and allows unrestricted prefixes. The [older matching reduction](graph.md) obtains a different direct equivalence while keeping the original stage and swap laws.

## Controls and strength of the choices

* **No extension.** Take $E$ empty and the next record as the singleton interval. All rows are empty and every defined move fixes the word. Use $n$ successive copies of $\omega$ and their global greedy independent sets, then sample finite days as in the upper proof. This construction is in ZFC.
* **No movement requirement.** On the same countable blocks preallocate, for every finite segment $[u,v]$ within one copy, one label above a full increasing copy of the segment placed beyond $v$. Give that row precisely the corresponding pairs. Choose the singleton label interval and sample its requested values on time. The rows extend themselves. This too is in ZFC.
* **No deadline exception on the final day.** Requiring the exact greedy independent set on the entire finite graph is impossible for all large $n$. Use Steps 1 and 2 to ask for the immediate predecessor relation. On a finite chain with exact greediness this computes literal succession everywhere, by the gate equations. Choose $u,v$ on days 1 and 2 in the last block, leaving at least one day after the interval endpoints appear. An extension covering $u$ must carry it above $v$ and fix its immediate predecessor. The kept successor query would remain true, which is impossible. This argument already works on the finite graph. The last-day exception has mathematical content.
* **Just one destination.** Require, for every chosen $J$ and each $x$, at most one $y$ across all $R_b$ in that interval. The bounded search remains $\Pi^0_1$. The [destination proof](destinations.md) now proposes consistency for the analogous union $V_{\rm fin}$ with inaccessible Vopěnka cardinals. An actual predicate embedding supplies the upper rows. In the reverse proof the compatible rows unite inside $M$ to give an actual map.

Here is a way to see the effect of extra quantifiers. Untie the number $d$ of triples from $n$, keeping $n$ blocks and days, $n\ge\max(3,d)$, with a single specified pattern $p$ of length $6d$. Permit a finite cap $r$ on destinations depending on $d,p$ alone. Ask for
$$
 \forall d\ge1\ \forall p\ \exists r\ \forall n\ge\max(3,d)\quad
 \mathrm{Pass}(d,p,r,n).
$$
The same size bound suffices. With one pattern, the positive tests and transition heads for each fixed finite fragment have fixed size $d$, so no growing padding is needed. Its cap survives the first ultraproduct. In the second compactness argument include [internal finite covers](destinations.md#why-a-graph-dependent-cap-is-enough) for each input's possible images. Empty-set and adjunction instructions already code enumerations of every externally finite list, without needing $r$ when choosing the pattern. Thus the interpreted model has a compact product of finite choices, in which every finite set of constraints can be met by successive extensions. This recovers the same proposed ordinary Vopěnka calibration even for the relaxed cap. Allowing a cap to depend on $n$ as well would be vacuous at each finite instance. The numerical bound on the **alphabet** in $W$ has precisely this latter dependence.

## Assessment

For stating the problem I prefer the pattern version. It uses shorter words and shows exactly where the graph comes from. The fixed-graph version trades word length for one uniform operation. Both are $\Pi^0_1$, even though the pattern formulation freely alternates bounded choices. The finite witness contains no relation of membership, diagram, truth assignment or separate answers to logical queries. Its remaining complexity is concentrated in the independent set with a deadline, the two uses of triples and the interval extension rule. The reversal still exploits the computational power of greedy decisions. The [earlier survey and comparison](README.md#scope-of-the-gap) concerns the original proposal and its neighbors. Priority for the present formulation is open.
