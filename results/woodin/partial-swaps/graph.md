> **Provenance.** Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/graph.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Substitution on words of triples

Paper reductions, 31 December 2026. The equivalences below are finite and designed for PA. They do not use the large-cardinal calibration or any compactness argument. They apply at each fixed number $m$ of intervals.

## 1. Two ways to ask the question

A letter names a matching of earlier letters in a finite chain $A$. Let $M_a$ be its matching, $s_a$ the permutation swapping the pairs, and $D_a$ the moved letters. Call a triple **legal** if two letters agree or the first swaps the other two. A list of triples is legal when each consecutive, disjoint triple is legal.

**Partition form.** Given $n\ge3$, $d\ge1$ and any partition $\pi$ of $[6d]$, use all words of length $3d$. Two distinct words are neighbors if both are legal and their concatenation, larger word first, is constant on each part of $\pi$.

**Substitution form.** Given just $n\ge3$ and $d\ge1$, use all words $pu$ with $|p|=6d$, $|u|=3d$. Two distinct words are neighbors exactly when they have the form $pu>pv$, both $u,v$ are legal, and

$$ uv=\sigma(p) $$

for some letter substitution $\sigma:A\to A$, applied one letter at a time. Different letters can be identified. Equivalently, equal letters in $p$ must have equal letters at the corresponding places in $uv$. There is one fixed rule and no input pattern. In both forms malformed data words are isolated vertices, so their greedy decision is automatic.

For example, take $0<1<2$ and let 2 swap 0 and 1. With $d=1$ the words $u=201$ and $v=010$ are legal. The word $p=120202$ works via $1\mapsto 2,\ 2\mapsto 0,\ 0\mapsto 1$. Replacing $v$ by $000$ fails because positions 3 and 5 of $p$ agree. The partition form uses the three parts $\{1\},\{2,4,6\},\{3,5\}$.

In either version find the chain, its matchings and the following data. Orders on words are lexicographic.

* Split $A$ into $m$ consecutive nonempty intervals. Take $\varnothing=X_{-1}\subseteq X_0\subseteq\cdots\subseteq X_n=A$ with all interval minima in $X_0$. Within each interval $I$, the records $b_i=\max(X_i\cap I)$ strictly increase.
* Find a set $K$ of words. For $l<n$, require $s_a(x)\in X_{l+1}$ whenever $a,x\in X_l$. A word over $X_l$ is in $K$ exactly when it has no earlier neighbor in $K$ over $X_{l+1}$.
* Within each interval $I$ and for each $0\le i<j<n-1$, write $B=[b_i,b_j]$. Some $a\in X_{j+1}$ must have $D_a\cap X_{j+1}\ne\varnothing$ and satisfy both conditions below.
  * For each $b\in D_a\cap X_{n-1}$, every pair in $M_b$ joins a point of $B$ to a point of $I$ above $b_j$. Applying $s_b$ letterwise preserves membership in $K$ in both directions on words over $X_{n-1}\cap(A_{<b_i}\cup (B\cap D_b)\cup X_{i-1})$.
  * For $j+1\le l<n-1$, $b\in D_a\cap X_l$ and $x\in B\cap X_l$, some $c\in D_a\cap X_{l+1}$ satisfies $M_b\subseteq M_c$ and $x\in D_c$.

Write $Q_m$ for the partition form, $U_m$ for the substitution form and $Q_m^{\rm all}$ for the strengthening with one alphabet, stages, matchings and chosen family names for **all** partitions at a given $d$, allowing a separate $K_\pi$ for each. Let $P_m$ be [Partial Swaps](virtual.md), whose adjacency is any given conjunction of legal-triple tests on the concatenation. The result is

$$
 P_m\ \Longleftrightarrow\ Q_m\ \Longleftrightarrow\ Q_m^{\rm all}\ \Longleftrightarrow\ U_m.
$$

These are equivalences of the universal statements allowing word length and height to change. The conversion between $Q_m^{\rm all}$ and $U_m$ keeps $d$. The elimination of arbitrary conjunctions and the conversion to simultaneous partitions increase the length. No same-instance equivalence is asserted.

All questions retain primitive recursive witness bounds. The thinning proof for $P_m$ applies verbatim to either single graph, with total word length $3d$ or $9d$ in the count of retained predecessor letters. A substitution condition depends only on equalities among retained letters. In the simultaneous variant sum that count over the finitely many partitions. Hence the extra existential substitution in the definition costs no unbounded quantifier. Each question is $\Pi^0_1$ after bounding the witness.

## 2. Sections, tags and trimming

Given $Q_m^{\rm all}$ put $pu\in K$ exactly if $u\in K_{\pi(p)}$, where $\pi(p)$ is the equality partition of $p$. An earlier neighbor must use the same $p$, which is already available in the current stage. Every permutation preserves the equality pattern. This gives $U_m$ with precisely the same stages.

Conversely use $U_m$ at height $n+r$ where $r=6d+1$. Choose $6d$ distinct letters from $X_{r-1}$ in the first interval, possible by the strictly increasing records. For each partition choose a pattern $p$ with that equality partition using those letters. Use $K_\pi(u)\iff K(pu)$, keeping stages $Y_i=X_{r+i}$. All relevant block matchings fix the pattern letters since they are below the new initial records. This gives $Q_m^{\rm all}$, hence $Q_m$.

Here and below the following details justify trimming. With old height $N$, retain stages $Y_i=X_{r+i}$ through $T=r+n\le N$ and alphabet $Y_n$, restricting every matching to pairs with both ends retained. Every legal-triple test on retained letters is unchanged. Each old family name needed at the new positions $i,j$ occurs by $Y_{j+1}$. A starting member present there retains its partner by closure at $Y_{j+2}$. For extensions at $l\le n-2$, a new member $c\in Y_{l+1}$ keeps both its partner under the family name and its pair at the requested input by closure at $Y_{l+2}$. Restriction preserves inclusion of matchings. For words at the penultimate stage all required swap images lie in $Y_n$. The preservation domain can shrink on restriction, and all covered letters actually used there have their original partners. The old parameters allowed at index $r+i$ include all the new ones. Extra fixed tags chosen in the first interval by $X_{r-1}$ are below every relevant left endpoint.

## 3. Three heads remove the tie problem

We describe one finite method for producing a greedy set of any specified graph whose edge test on ordered word pairs is a conjunction of equalities and legal-triple tests. One can do this for any finite list of graphs at once. The tags for each graph are kept fixed as in §2. The method will apply both to a $P_m$ host and a partition host.

For one desired graph with data words $u$ define heads
$$
 R(u),\quad B(u,v),\quad C(u,v).
$$
Use consecutive blocks of positions for fixed tags, graph identifier, $u$, a gate letter, and $v$ padded by a fixed tag at the root. All tags are distinct and increasing and include the possible gate and graph identifiers. Order the gate values $R>B>C$. For a source head allow exactly the following target heads, with letters of any additional suffix ignored in the source.

1. $R(u)\to B(u,v)$ for each $v$ satisfying the desired test on $(u,v)$.
2. $B(u,v)\to C(u,v)$.
3. $C(u,v)\to R(v)$.

An allowed target can block a source only if earlier. The first two targets are always earlier. The third one is earlier exactly if $v<u$, even on ties because the root gate is higher. All three changes alter the head. This last fact matters. Copying a test into unconstrained suffixes without a gate could introduce spurious earlier blockers even when the two original words were equal.

Here are the precise properties needed of a host word representing a head. Each head has a canonical legal representative with constant padding using only its letters and tags. Other legal representatives may differ in their suffixes. Every earlier neighbor of any legal representative of a formatted head is a legal representative of an indicated earlier target head. The set of such neighbors is independent of the source suffix. Conversely each permitted earlier target has at least one adjacent representative whenever the source and target heads are in the current alphabet of letters. Its additional letters can be chosen from those heads and tags. The next section constructs these host words.

### Why this works already at finite height

Choose tags in $X_{r-1}$ for $r$ larger than the number of tags. Use a host of height $N=r+n+2$ and trim to $T=r+n$. For each graph let $K'(u)$ be the host bit of the canonical $R(u)$ at all words over $X_T$.

Two legal representatives of one formatted head present by $X_{N-1}$ have equal bits. Indeed at that common stage the greedy equation sees precisely the same earlier neighbors at the next stage. In particular we may freely use noncanonical legal representatives present at the stages below.

For $r\le l<T$ suppose $u$ uses $X_l$ and its root is rejected. Some adjacent $B(u,v)$ is kept by $X_{l+1}$. A representative of $C(u,v)$ adjacent to this $B$ exists over $X_{l+1}$ and must be rejected there. It has an earlier kept neighbor $R(v)$ over $X_{l+2}$. Thus $v<u$, the desired test holds and $K'(v)$, with $v$ over $X_{l+1}$.

Conversely suppose the root is kept and some $v<u$ over $X_{l+1}$ satisfies the test and $K'(v)$. Choose a representative $B(u,v)$ adjacent to the root over $X_{l+1}$. It cannot be kept, so its rejection supplies a kept $C(u,v)$ over $X_{l+2}$. But the latter has an earlier adjacent $R(v)$ over $X_{l+2}$ with the canonical bit, a contradiction. The two spare host levels suffice for every greedy equation used here.

The canonical root contains only the data letters repeated as prescribed and fixed tags. Thus it commutes with every block permutation on the required domain. The host preservation and trimming in §2 supply all required conclusions for the desired graphs, simultaneously.

## 4. Realizing the heads

For completeness, write $D(x,y,z)$ for legality. The positive-alternative construction follows the [swap proof, §2](../../vopenka/greedy-words-swaps/swaps.md#2-what-one-set-of-triple-tests-can-express). Every transition in §3 is a conjunction of equalities and $D$ tests on two heads. Test the source identifier and gate, copy the tags, and prescribe the target by equalities, leaving $v$ free on the first transition. Include the desired edge tests in that first conjunction. At a correct source the union of all these alternatives can be expressed as a single conjunction of $D$ tests with extra target variables.

* $J(x,y,z)=D(x,y,z)\land D(y,x,z)$ holds just for a repetition, since two distinct labels could not both be larger than the other. Require $J(x,y,p)$ at three distinct source tags $p$ to express $x=y$.
* For $x=y\lor z=w$ use five disjoint source tag pairs $(p,q)$. At each pair introduce private $a,u,v$ satisfying
  $$
  J(p,q,a),\ J(x,y,u),\ J(z,w,v),\ J(u,p,a),\ J(v,q,a).
  $$
  If the first equality holds take $(a,u,v)=(q,p,z)$ and if the second holds use $(p,x,q)$. If neither holds, one pair avoids the four inputs and forces contradictory choices of $a$.
* For $D(a,x,y)\lor s=t$ use a new $z$ and impose $D(a,x,z)$ and $z=y\lor s=t$. For the disabled test choose $z=x$.
* Take a chain between two different tags with one link per alternative. For each atom of each alternative require it or equality along its link. Some link must change. Conversely choose a single change at a successful alternative. The constructions above use only the original letters and tags to witness success.

All resulting atoms have three distinct positions after omission of tautologies. All extra positions are in a target suffix. The transition heads, not the suffixes, determine the lexicographic comparisons.

**Using a $P_m$ host.** Its test set is exactly the conjunction just constructed. Put the new variables in a suffix of each word, ignored in the source. The canonical suffix is filled with a fixed tag. Taking the desired graphs to be all partition graphs at a fixed $d$ gives $P_m\Rightarrow Q_m^{\rm all}$. For just one given partition there is a shorter proof. Append the tag block as a prefix and require each tag copied using the three-tag equality test, then test legality of the two lists and all required equalities directly. No gates are needed, since with source tags fixed the target tags are forced and there is no free suffix.

**Using a single partition host.** Let the conjunction use a head of length $h$, a suffix of $s$ variables, and $t$ legal-triple tests. Choose host parameter $d'=h+s+t$. Use the first $h+s$ triples to store the $h+s$ individual letters of the head and suffix, each three times. Put the three positions of each such storage triple in a single part, on each side separately. For each test use one of the last $t$ triples of the **target**. Identify each position of this triple with the storage part for the corresponding argument of that test, on the source or target side as specified. Leave the last $t$ triples of the **source** as singleton positions. These identifications specify one ordinary partition of $[6d']$.

A target whose concatenation passes has exactly the prescribed test values in its last triples. Its legality imposes precisely the conjunction. Conversely fill its copied triples from any successful assignment. Every storage triple is legal and lexicographic comparisons between distinct heads are unchanged by repetition. Final triples from an incoming transition impose no outgoing requirement except legality, which they already satisfy. The canonical representative fills the suffix and final triples with a fixed tag. Thus all the properties needed in §3 hold on formatted legal words. Malformed words are isolated and never enter the simulated transitions.

Using the original arbitrary $P_m$ test as the desired graph gives $Q_m\Rightarrow P_m$. This closes the equivalence. In particular the substitution statement removes all graph choices from the input. Its operation is still expressive enough to recover all the old tests. No assertion of a new consistency strength is involved.

## 5. What is essential

The substitution is allowed to identify letters. Requiring it to be injective would add all inequalities between different parts. The storage argument intentionally leaves those coincidences free and gives no equivalence for that change. At the opposite extreme, discard substitution and merely join every two legal data words with common prefix. Each fiber becomes a clique on legal vertices and a collection of isolated ones. The greedy decision then keeps just the least legal data word in each fiber and all malformed words. This removes the mechanism for transmitting constraints.

The novel part of the reduction is the partition of disjoint triples in §4 together with the finite treatment of lexicographic ties in §3. The proof uses no new hypothesis about plentiful swap names. The partition form presents an ordinary incidence problem. The fixed version packages all those incidences using word substitution. They make different tradeoffs in statement length and word size. Neither removes the ability of the original greedy problem to simulate logic in its lower-bound proof.
