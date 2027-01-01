> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/DD-probe-threshold.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Delayed deletion from one measurable cardinal
## How far simultaneous tests and closure under the answers go

Research note · 25 December 2026

I do not have a weaker upper bound for DD. Here are two partial results for the upper-bound program. They separate two demands that were easy to conflate in the virtual-embedding construction.

* From **one measurable** we obtain a single ranked family in which every pair can be answered simultaneously on any ground-model list of at most $\kappa$ positions. Answers are members of the same family, so they can immediately play either role. Lists can first be closed under any specified finite set of members, including members that only exist after collapse. Under $2^\kappa=\kappa^+$, this size bound is sharp for ground-model lists. A ground set that becomes countable after collapse already gives a failing list.
* From just the finite-test property and finite crossing we get **one finite board for arbitrarily many successive uses of the answers on the right**. Every composition of the specified original maps can act on the left. The construction can fail as soon as an answer is used on the left, even when started on a complete finite board.

Section 5 strengthens the finite result by matching individual values and whole critical orbits with original labels of lower rank.

Neither result contains the other. The first preserves the class of allowed maps. The second closes the positions under the maps it has just produced. Getting both features simultaneously on one finite set for both roles remains open here.

## 1. Definitions and target

Use an ordinal interval $[o,s]$ with greatest element $s$, called the marker. A mask fixes $s$, is strictly increasing until it reaches $s$, and is constant thereafter. It is extensive. Write $ab=a\circ b$ and $d(a)$ for the least moved position, defaulting to $s$. An answer to $(a,b)$ on $X$ satisfies

$$
d(c)=a(d(b)),\qquad c(a(x))=a(b(x))\quad(x\in X). \tag{1}
$$

A nonidentity mask crosses if some finite iterate takes $d(a)$ to $s$. It then strictly raises every visible input at or above $d(a)$. By monotonicity, the same number of iterations suffices starting from any such input.

DD asks for every $k$ for a **finite** interval and a family on it containing $h$ with $d(h)=o$ and $h^k(o)<s$, with an answer in the family to every pair on the entire interval. A label may remember extra data beyond its mask. Rank descent will mean that for a nonidentity left label, each required answer can be chosen with smaller ordinal rank, allowing the identity as an answer of rank zero.

The strength benchmark is [Hu, Theorem 18.1](https://hexagonmath.org/pdf/2612.03816v1#page=50). A uniform proof of DD from a single measurable would be sufficient for the intended separation, conditional on the cited theorem and consistency of ZFC with separate finite-order hugeness axioms. That theory proves the existence of a measurable, while PA proves that LT implies its consistency. Thus a PA proof of DD implying LT together with such an upper bound would contradict the second incompleteness theorem.

## 2. A ranked family with large simultaneous tests

**Theorem 1.** Work in a ground universe $V$ of ZFC with a normal measure on $\kappa$. For every finite $k\ge3$ there is a set collapse extension with one family of labeled ordinal masks satisfying the following.

1. A starter survives $k$ passes. Every nonidentity label crosses.
2. If $X$ is a ground-model set of positions of size at most $\kappa$ in $V$, any two labels have an answer in the family on $X$, with rank descent. The labels need not be in $V$. One may also test on any subset of $X$ in the extension.
3. For any finite collection of labels in the extension, the full forward closure of such an $X$ under the collection is itself a ground-model set of ground size at most $\kappa$. Thus one may use this closure in part 2. If $X$ was finite, so is this closure.
4. There is a specific pair with no answer even among arbitrary masks on one ground-model list of size $\theta$ in $V$, where $\kappa<\theta\le 2^\kappa$. The list is countable in the extension.

In particular, if $2^\kappa=\kappa^+$, the least ground-model size of a list on which some pair fails is exactly $\kappa^+$. The ground-model qualification is essential. In the extension the least size of an unrestricted failing list is $\aleph_0$.

### 2.1. Start at the second embedding

Let $j:V\to M$ be the transitive ultrapower by the normal measure $U$. Let $i:M\to M_2$ be the ultrapower internal to $M$ by $j(U)$. Write

$$
\alpha_0=\kappa,\qquad \alpha_{r+1}=j(\alpha_r).
$$

The iterates here use the ordinal action of the original $j$. By elementarity applied to the definition of the ultrapower,

$$
i(j(x))=j(j(x)),\qquad i(\alpha_r)=\alpha_{r+1}\quad(r\ge1).
$$

The critical point of $i$ is $\alpha_1$. Both $M$ and $M_2$ contain all $\kappa$-sequences of their elements formed in $V$. For $M$ this is normal ultrapower closure. For $M_2$ first put such a sequence in $M$, then use the closure under $\alpha_1$-sequences in $M$.

Use a generalized Chang model $W$ built with $\kappa$-sequences. To specify the convention exactly, start at $H_0=\varnothing$, take unions at limits, and let $H_{\xi+1}$ be the least transitive set containing as elements all members of
$$
H_\xi\cup\operatorname{Def}(H_\xi)\cup{}^\kappa H_\xi.
$$
Here $\operatorname{Def}$ allows parameters. Put $W=\bigcup_{\xi\in\mathrm{Ord}}H_\xi$. Each level belongs to the next, and the levels are transitive and uniformly definable from $\kappa$. The class contains all ordinals and is closed under $\kappa$-sequences. It is a model of ZF. For clarity, reflection for any fixed finite collection of formulas follows by repeatedly taking a level containing witnesses for existential subformulas with parameters in the preceding level, then taking the union at $\omega$. The bounds exist by ambient Replacement on least witnessing stages. This gives Separation by definability at a reflecting level. For Replacement also bound the stages of all unique outputs and reflect above that bound. For Power Set, bound the stages of all subsets of the given set occurring in $W$ by ambient Replacement, then use definability on a level containing them. Pairing, union and the other basic axioms follow directly from transitivity and definable subsets. No choice principle in $W$ is used.

The three universes compute the same hierarchy, level by level, by the sequence closure just proved. Crucially $i$ fixes the parameter $\kappa$. Hence its restriction is an elementary self-map of $W$. This is why the starter is $i$ one step up the iteration. For $j$ itself the parameter would move. Compare the countable-sequence argument in [Proposition A.1 of *Under large cardinals, HOD of ordinal sequences is locally arbitrary*](https://hexagonmath.org/pdf/2609.00114v6#page=101).

Put $u_r=\alpha_{r+1}$, $o=u_0$, $\gamma=u_{k+1}$, $\eta=u_{k+2}$, and write $W_\xi=V_\xi^W$. We use

$$
D=W_\gamma\prec W_\eta=E. \tag{2}
$$

Indeed $i$ fixes $W_{u_0}$ pointwise and takes that set to $W_{u_1}$. The restriction is elementary, giving the first inclusion. Transfer the assertion of elementary inclusion between set structures successively by $i$. These ranks satisfy ZF. For the first rank, $u_0$ is inaccessible in $M$, and Replacement in $W_{u_0}$ follows by bounding the ranks of its outputs in $M$ and using Separation in $W$ on a bounded rank. The remaining ranks follow by transfer. We only need that these heights are limit ordinals closed under small finite rank increases, with arbitrarily large limit ordinals below them.

### 2.2. The labels and the old lists

Collapse the ground set $E$ to be countable, keeping the ground structures fixed. Take all elementary embeddings

$$
F:D\longrightarrow W_\tau,\qquad \gamma\le\tau\le\eta,\qquad \tau\text{ a limit},
$$

whose least moved ordinal is at least $o$ and whose critical orbit crosses $\gamma$ in finitely many steps. Include the identity separately. Rank the nonidentity labels by $\tau$ and clip their ordinal actions at $\gamma$. The starter $h=i\upharpoonright D$ has the advertised orbit. Here and below a rank written as a subscript on $W$ always refers to the **ground** hierarchy.

Let $e:\lambda\to[o,\gamma)$ enumerate a ground set of size at most $\kappa$, with $\lambda\le\kappa$. This enumeration belongs to $D$. To see the rank bound, put $\theta=\operatorname{cf}^V(\alpha_1)$. Then $\theta>\kappa$ by closure of $M$ and regularity of $\alpha_1$ in $M$. The original $j$ is continuous at every ordinal of cofinality greater than $\kappa$, since each representing function has bounded range. Thus $\operatorname{cf}^V(\alpha_r)=\theta$ for all $r\ge1$. In particular $e$ is bounded below $\gamma$. Shorter sequences can be padded to length $\kappa$ and recovered by restriction.

For **every** label $G$, even one added by the collapse, the entire sequence $G(e)$ is an element of its ground target. As $G$ fixes all indices,

$$
G(e)(\xi)=G(e(\xi))\qquad(\xi<\lambda).
$$

So the simultaneous image list is old. Clipping at $\gamma$ preserves this conclusion. This argument also applies to a shorter list with any entries above a prescribed cutoff replaced by that cutoff.

For a finite collection of crossing masks, any strictly changing path has uniformly bounded length. If $f$ crosses in $n_f$ steps, it can contribute at most $n_f$ strict changes to the path, since all intervening operations are extensive. Hence words of length at most $\sum_f n_f$ suffice to generate the entire forward closure. Each of the finitely many image lists belongs to $V$, and their finite union belongs to $V$. This proves part 3 including its assertion about new labels.

### 2.3. A choice-free form of virtual existence

For two set structures in a transitive model of ZF, use a nonempty system of finite partial elementary maps closed under restrictions such that each map can be extended in the system to include any one requested source element. Put the prescribed ordinal conditions on finite maps whenever the relevant inputs are present. These may include fixing every ordinal below a given ordinal, exact values at listed inputs and lower bounds at other listed inputs.

An external elementary map satisfying the conditions implies that the system exists internally. Start internally with all legal finite maps. At each successor remove those that fail the one-element extension property relative to the preceding collection, and intersect at limits. This process stabilizes by Hartogs applied to the power set of the initial collection. The collections remain closed under restrictions. All finite pieces of the external map survive, by induction through the internal stages, so the stable collection is nonempty. Conversely, given a system and an externally countable source, enumerate the source and take a chain of extensions. Its union is an elementary embedding meeting all the conditions.

The construction uses only the parameters of the two structures and the constraints. In particular, it does not need the external map as an internal set.

### 2.4. Answering an old list at a strictly smaller target

Take nonidentity $F,G$ as above. Use the identity answer if $F(d(G))\ge\gamma$, since $G$ fixes everything below $d(G)$ and $F$ saturates from there. An identity left operand uses the right operand, with no rank requirement. An identity right operand uses the identity.

Choose a limit $\delta<\gamma$ with $F(\delta)>\gamma$ by going strictly above a crossing input. We have $d(G)<\delta$. Add to the old list the finite orbit of $d(G)$ up to its first crossing of $\delta$, keeping the inputs below $\delta$. Ignore all inputs at or above $\delta$. Prescribe for $g$ on $W_\delta$ the following conditions.

* Fix every ordinal below $d(G)$.
* At each retained input $x$, prescribe $g(x)=G(x)$ if $G(x)<\delta$, and $g(x)\ge\delta$ otherwise.

The orbit prescriptions guarantee the correct first move and crossing. The entire clipped prescription belongs to $D$ by §2.2, since the lists are old, their lengths are at most $\kappa$ in ground cardinality, and their values are bounded by $\delta$.

In $E$ there is a limit $\epsilon$ and an extension system as in §2.3 from $W_\delta$ to $W_\epsilon$ meeting these conditions. Indeed the actual external restriction of $G$ witnesses this with $\epsilon=G(\delta)<\eta$. By (2) such an assertion holds in $D$ for some $\epsilon<\gamma$. Apply $F$ to this assertion with its witnesses. In the target of $F$ there is a system giving externally an elementary map

$$
 K:W_{F(\delta)}\longrightarrow W_{F(\epsilon)}.
$$

Its restriction $H$ to $D$ has target $W_{K(\gamma)}$, with

$$
 \gamma\le K(\gamma)<F(\epsilon)<\tau_F.
$$

The transferred orbit yields critical point $F(d(G))$ and a finite crossing, possibly earlier after clipping. At each original input $x<\delta$ the transferred prescription gives $K(F(x))=F(G(x))$ in the exact case and $K(F(x))\ge F(\delta)>\gamma$ in the lower-bound case. If $F(x)$ is already invisible, equality of the clipped composites is automatic. All inputs at or above $\delta$ also give automatic equality. Thus $H$ is the required lower-rank label on the whole list.

The same argument lowers the target for every subsequent pair. No bound on the depth of a finite history of choices has been used. The procedure modifies the lowering step of [Hu, Proposition 4.2](https://hexagonmath.org/pdf/2612.03816v1#page=9) to transfer a list of ordinal conditions.

### 2.5. Sharp failure

Let $a$ be the ordinal action of the next internal ultrapower, by $i(j(U))$ in $M_2$, restricted in the same way. It too preserves the ground hierarchy, by the same closure and fixed-parameter argument at the next stage. It has $d(a)=u_1$ and $ah=h^2$ on the whole interval. These equations follow by elementarity of $i$ applied to the definition of its own ultrapower in $M$. In particular $a(u_1)=u_2$.

Inside $M$, $i$ is the ordinary normal ultrapower by a measure on $u_0$. Therefore $i$ is continuous at $u_1=i(u_0)$ and $u_2=i(u_1)$, by the normal ultrapower closure and bounded-range arguments now carried out in $M$. The stated cofinality of the image sets in their endpoints persists in $V$ and the collapse extension, even though cardinal cofinalities may change. See also [Theorem 18 on normal ultrapowers](https://logic.fudan.edu.cn/doc/Event/2022/prereq_summer_set.pdf#page=4).

Choose in $V$ a cofinal $B\subseteq[o,u_1)$ of size $\theta$. An answer to $(a,h)$ on $B\cup\{u_1\}$ must satisfy

$$
 c(x)=h^2(x)\quad(x\in B),\qquad c(u_2)=u_3.
$$

As $u_3$ is visible, strict increase forces

$$
 h^2(x)<c(u_1)<u_3\quad(x\in B),
$$

contradicting cofinality. This proof excludes arbitrary ordinal masks, regardless of labels or ranks. Finally $\theta\le 2^\kappa$ since every ordinal below $j(\kappa)$ is represented by a function $\kappa\to\kappa$. The collapse makes the displayed failing list countable. This completes Theorem 1.

## 3. A finite board for arbitrarily many rounds with specified left operands

The result here uses no large cardinals. A useful simplification is that an answer needed only on the right has a predictable **entire critical orbit**, even though its other values may have considerable freedom.

**Theorem 2.** Suppose a family of ordinal masks has finite crossing and passes every finite test in (1) with an answer in the family. Specify any finite set $A$ of its masks and any finite seed set of positions. There is a finite set $Y$ containing the seeds, the marker and all critical orbits of $A$, invariant under $A$. On $Y$, after renumbering, there are finite monoids of masks

$$
 L=\langle A\upharpoonright Y\rangle\ \subseteq\ R
$$

such that

$$
 \forall a\in L\ \forall b\in R\ \exists c\in R
 \quad ca=ab,\qquad d(c)=a(d(b)). \tag{3}
$$

The restrictions retain their true first moves. The extra generators of $R$ also come from ordinal masks preserving $Y$, though they need not be members of the original family. In particular a starter in $A$ retains its full orbit to saturation. There is **one** $Y$ and one $R$ for all depths of iteration in (3).

### 3.1. A finite forest of orbit prescriptions

Omit the identity from $A$ during the construction. For each $b\in A$ start a root bearing its orbit list

$$
 P=(p_0=d(b),p_1=b(p_0),\ldots,p_n=s).
$$

A node $v$ with list $P_v$ will receive a mask $b_v$ having exactly this critical orbit. The roots have their original masks. For each $a\in A$ which changes some entry of $P_v$, create a child $w$ labeled by the list $P_w=a(P_v)$, stopping at the first marker. The edge will impose

$$
 b_w(a(x))=a(b_v(x)). \tag{4}
$$

A list reduced to the marker prescribes the identity and needs no children. An increasing mask preserves strict increase up to the first marker, so the lists have the right form.

This forest is finite. Pad every list on a branch by repetitions of the marker to the original root length. Every step strictly increases some coordinate. If $a$ crosses in $n_a$ steps, it can strictly increase any given coordinate at most $n_a$ times along the branch. Other maps are extensive. Thus a branch from a root with $n$ visible orbit entries has length at most $n\sum_{a\in A}n_a$.

The **omitted edges** are the reason the argument works at every depth. Suppose $a$ fixes every entry of $P_v$, with $b_v$ nonidentity. Then $a$ fixes all inputs through the last visible orbit entry $p_{n-1}$. From that entry onward $b_v$ saturates. So $b_v a=b_v$, and the ordinary product $c=a b_v$ gives

$$
 ca=a b_v a=a b_v,\qquad
 d(c)=d(b_v)=a(d(b_v)).
$$

No additional generator is needed. Identity right operands have the identity answer.

### 3.2. Keep enough possible future answers

For each list $P$ in the forest define a class $Q(P)$ from the leaves upward. Its members are ordinal masks with critical orbit exactly $P$ such that, for each active edge $P\xrightarrow{a}aP$ and **each finite** $T$, some member of $Q(aP)$ answers $(a,b)$ on $T$. Here $b$ denotes the proposed member of $Q(P)$. At a leaf the orbit requirement alone suffices. At the marker list the only mask is the identity.

Every mask from the original family with orbit $P$ belongs to $Q(P)$. This follows by induction from the leaves. Include the entries of $P$ in the finite test when choosing the original answer. They force its orbit to be $aP$.

Two closure facts hold in each $Q(P)$.

**Minima.** The pointwise minimum of any nonempty set of members belongs to $Q(P)$. First, it is a mask. If $x<y$ and the minimum at $y$ is visible, use a witness attaining the minimum there to see strict increase. Its orbit is unchanged. For a given finite test, finitely many members already attain all the required minima. Take corresponding answers in $Q(aP)$ and their pointwise minimum, allowed by induction. Since the fixed $a$ preserves minima, the result answers the minimum on that test. Empty tests can be handled by adding one position.

**Joining two maps at a cutoff.** If $b_0,b_1\in Q(P)$ and $b_0\le b_1$ pointwise, use $b_0$ through $t$ and $b_1$ above $t$. The resulting mask is in $Q(P)$. For any active $a$ and finite test, take answers $c_0,c_1$ for the two maps on that test. Through **$a(t)$** use $\min(c_0,c_1)$, and above it use $c_1$. This is allowed by induction, since both pieces have orbit $aP$ and the first is pointwise at most the second. At tested $x\le t$ the minimum at $a(x)$ gives $a(b_0(x))$. At $x>t$ the second piece gives $a(b_1(x))$ unless $a(x)=a(t)=s$, in which case both sides saturate. The orbit and first move are unaffected.

The change of cutoff is important. Joining every map in the forest at the same cutoff could put the two sides of (4) on different pieces.

### 3.3. Choose the least allowed answers down the forest

For a finite test set $T$ leave the roots fixed. Proceed from parents to children. At edge $v\xrightarrow{a}w$ choose for $b_w^T$ the pointwise least member of $Q(P_w)$ satisfying (4) on $T$ with the **already chosen** parent $b_v^T$. Existence follows from the definition of $Q$ and the minimum property. This is a sequential choice, with the classes $Q$ keeping all later steps possible.

For $T\subseteq T'$ we have $b_v^T\le b_v^{T'}$ at every node. Induct down the forest. The minimum of the two child maps is allowed and solves the smaller problem at that edge, since the minimum of the two right sides on $T$ is the old right side. Leastness proves the comparison.

Moreover if all new tests in $T'\setminus T$ are strictly above $t$, then

$$
 b_v^T(x)=b_v^{T'}(x)\qquad(x\le t,\ \text{all }v). \tag{5}
$$

Induct again. For one child, join its old map through $t$ to its new map above $t$, using §3.2. This is an allowed candidate for the **new** parent on $T'$. If $a(x)\le t$ then $x\le t$, the test was old, and the parents agree at $x$. If $a(x)>t$ we use the new child's value and the parent is already the new parent. Thus the joined candidate works. Leastness for the new child gives (5).

### 3.4. Close the finite set under the answers themselves

Initialize $T$ with the seeds, the endpoints and every orbit list in the forest. At each step use the maps $b_v^T$ just described. Process the least unprocessed position $t$ in $T$ by adjoining all $b_v^T(t)$ to $T$, and mark $t$ processed. Every new position is strictly above $t$ by extensivity. Hence (5) keeps all evaluations at processed positions unchanged.

This procedure terminates. At any stage every position so far discovered is reachable from the initial set by the **current** maps, since every previously used edge is unchanged. The number of nodes is fixed and each has a prescribed finite crossing length $n_v$. After deleting steps that fix the current point, any path has length at most $\sum_v n_v$. Thus the number of discovered positions is uniformly bounded by the initial size times the number of words up to that length over the fixed node set. Each step processes a distinct position.

Call the final set $Y$. It is invariant under the chosen maps and all edge equations hold on $Y$. Every critical orbit has been retained. Take $R$ to be the monoid generated on $Y$ by all node maps. For a left generator in $A$ and any node as right operand, an active edge gives a generator answer. The omitted-edge argument gives a product answer otherwise.

For fixed left operand $a$, if $c_i a=a b_i$ for $i=1,2$, then $c_1c_2a=a b_1b_2$, with the correct first move since $d(fg)=\min(d(f),d(g))$. This handles all of $R$ on the right. For a product on the left, transport first by its rightmost factor, then move leftwards. The intermediate answers stay in $R$ and the first moves transform by composition. This proves (3).

### 3.5. What this yields for the measurable construction

In Theorem 1, select any finite collection of actual labels in the extension, including the starter. Theorem 2 applies there. It is possible to prescribe both the original maps to be retained and finitely many positions at which their action matters. In particular one can retain a finite list of chosen prior answers as additional left generators. For a fixed finite list of equations that already hold everywhere for those maps, restriction preserves all of them. A prior answer that only passed a specified list need not solve its pair on the new positions.

One can also choose the starter and any finite number of successive internal ultrapower shifts, up to the marker. These shifts really are full answers to the corresponding transports by their immediate predecessors. All their products may play on the left for arbitrarily many rounds. The assertion about the resulting finite diagram, when only the finite pattern is specified, is absolute back to the ground.

The family in §2 needs a measurable for the large lists. Section 3 by itself needs only finite tests and crossing. Its significance is the quantifier order, with a single finite board handling all successive uses on the right.

## 4. Why adding the new maps on the left is a further problem

### 4.1. Even the starter may be impossible to keep on the same positions

Run §3 with just $A=\{h\}$ and the starter orbit as the initial set. Every edge merely shifts the first move one step up the same orbit and retains the rest of that orbit. Thus each node already preserves the original set. The procedure adds no positions. The resulting finite starter is the one-step shift on $0,\ldots,k$ with marker $k+1$.

For $k\ge3$ **no complete family on these positions can contain this starter**. An answer $a$ to $(h,h)$ has $d(a)=1$, $a(0)=0$ and $a(1)=2$. An answer $c$ to $(a,h)$ would have $ca=h^2$, so $c(0)=2$ and $c(2)=3$. There is no possible visible value for $c(1)$ between them. This obstruction is independent of how answers were chosen. It explains why the ability to place additional original maps and seeds into §3 matters.

### 4.2. A bad answer on positions which do admit a complete board

Write a finite mask by listing its visible outputs. All missing entries are the marker.

**Five positions.** At width 5 let $a=(0,1,3)$ and $b=(0,2)$. An answer must have first move 1 and must send 1 to 3 and 3 to the marker. The pointwise least answer is $c=(0,3,4)$. The shorter $(0,3)$ also works.

There is a complete monoid $L$ of 26 masks containing $a,b$ and $t=(1,2)$, and $R=L\cup\{c\}$ is a monoid satisfying (3). But an answer $e$ to $(c,t)$ would have to obey

$$
 e(0)=3,\qquad e(3)=4,
$$

which is impossible for a mask. Thus $c$ can remain available on the right through arbitrarily many rounds against every old left operand, yet it cannot even play on the left against $t$.

This also exhibits a failure of the least-choice rule of §3, with $A=L$ and all five positions included from the start. The edge for $(a,b)$ is active. Every mask in $R$ with a prescribed node orbit is allowed in the corresponding $Q$, by induction from (3). Hence the pointwise least choice really does take $c$ at this edge.

**Eight positions, even after trimming.** Take $a=(1,3,7)$ and $b=(1,2)$. An answer has to fix 0, send 1 to 3 and send 3 to 7. There are precisely three possibilities, $(0,3,v,7)$ with $v=4,5,6$. All already have minimum length. The least choice $c=(0,3,4,7)$ again forces $e(0)=3$ and $e(3)=4$ in the challenge $(c,b)$. The choice with $v=6$ occurs in a complete monoid containing $a,b$. The failing choice is usable forever on the right against that entire monoid. Trimming the unconstrained end of the answer cannot repair this example.

These examples disprove automatic promotion of an individual answer. They do not disprove the possibility of making better coordinated choices.

## 5. A stronger form of Theorem 2 with witnesses in the original family

We can keep significant information about the original maps at every new generator. This version even retains a role for ordinal rank in the finite construction.

**Theorem 3.** In Theorem 2 one can require that for each node map $b_v$ and each position $y\in Y$ there is an original label $f$ with the same critical orbit as $b_v$ such that
$$
 f(y)=b_v(y),\qquad f(x)\ge b_v(x)\quad(x\in Y,\ x\le y). \tag{6}
$$
For a nonroot node reached by a left generator $a$, in the ranked case these witnesses can all be chosen of rank strictly below the rank of $a$. The witness may depend on $y$. It need not map the rest of $Y$ into $Y$.

In particular if the seeds other than the marker are first moves of original labels, then **all visible positions retained can be first moves of original labels**. Indeed this set together with the marker is invariant under original labels by the first-move rule. Every new value at every step is an original value at that input.

### Proof by replacing the classes of §3.2

For an orbit $P$ and a pool of original labels with that orbit, consider all masks $b$ with orbit $P$ having the following property. For every finite list and every $y$ on the list, some label in the pool satisfies (6) on that list. Use the full pool at the roots. At a child use the full pool or, in the ranked case, restrict it to ranks below the left generator of the incoming edge. Give the identity rank zero when needed.

These classes are closed under the two operations of §3.2. For a minimum take a map attaining it at $y$ and use that map's witness. For a join take the witness for whichever piece is used at $y$. All earlier joined values are at most the values of this same piece.

To check transport, take a parent $b$ in its class, a generator $a$ for an active edge, and a nonempty finite test $x_1<\cdots<x_m$. For each $j$ take an original witness $f_j$ tight at $x_j$ and dominating $b$ through that test point. Choose an original answer $g_j$ to $(a,f_j)$ on the entire test and the parent orbit, using the lower rank if applicable. All $g_j$ have the same child orbit. For $i\le j$,
$$
 g_j(a(x_i))=a(f_j(x_i))\ge a(b(x_i))
$$
with equality for $i=j$. Thus the suffix minimum $q_i=\min_{j\ge i}g_j$ has exactly the required value at $a(x_i)$. These $q_i$ are pointwise nondecreasing as $i$ increases. Use $q_1$ through $a(x_1)$, then $q_2$ through $a(x_2)$, and so on, continuing with $q_m$ on the tail. This is a finite sequence of the permitted joins. Repeated marker inputs are automatic. An empty test can be enlarged by one input. This proves the existence required for each edge. Sections 3.3 and 3.4 now apply verbatim.

The construction is more restrictive than allowing arbitrary masks as answers. For instance the first bad answer in §4.2 would need a witness with first move 1 and with value 4 at position 2, dominating its value 3 at position 1. This would force exactly that same bad mask in the 26-element monoid, which is impossible.

### One consequence when acting on the left

Let $b$ be a new node map in this strengthened construction on the original ordinal interval, and let $t$ be an original right label. For any $x<y$ with $x$ on the critical orbit of $b$ and $b(t(y))$ visible, we have
$$
 \operatorname{otp}[b(x),b(y))\le
 \operatorname{otp}[b(t(x)),b(t(y))). \tag{7}
$$
Take a witness $f$ on $x,y,t(x),t(y)$ tight at $t(y)$. It agrees with $b$ at $x$ by the orbit requirement. Its interval from $f(x)$ to $f(y)$ is at least as long as the one for $b$. An original answer to $(f,t)$ on $x,y$ embeds this interval in $[f(t(x)),f(t(y)))$, which is contained in $[b(t(x)),b(t(y)))$. This proves (7). Here order types are on the full original interval. Counting gaps on a sparse restriction would require that the embedding preserve that restriction.

### How this still fails between orbit entries

At width 8 take the following five old masks.
$$
 a=(0,3,4,7),\quad b=(1,3),\quad t=(0,2,3),\quad
 f=(3,4,5,7),\quad g=(3,5,6,7).
$$
All five occur together in a complete monoid of size 80, as checked below. Both $f$ and $g$ answer $(a,b)$ on the entire board. Both have the same orbit $0,3,7,8$, and $f\le g$. Taking $f$ through position 1 and $g$ above it gives
$$
 c=(3,4,6,7).
$$
This is still an answer to $(a,b)$. It meets (6), even with the witnesses required to be full answers to that same pair. It can be included on the right against the entire old monoid, as verified below.

But an answer to $(c,t)$ would send $4=c(1)$ to $6=c(t(1))$ and $6=c(2)$ to $7=c(t(2))$. This leaves no value for position 5. The offending input interval starts at 1, strictly between the orbit entries 0 and 3. Thus the qualification on $x$ in (7) matters even with full tests on the old pair.

This last example rules out promoting every map satisfying the witness condition. It does not show that the least admissible choice of §5 fails on this particular pair, since the smaller $f$ is already a good answer. Nor does it rule out a selection principle using additional properties of the elementary labels in §2.

## 6. What is missing for DD

Theorem 2 permits unbounded reuse on one side without ever enlarging the finite board. Theorem 3 lets us trace each new value to a map of the original family, with agreement also on the entire critical orbit. The substantial issue for this approach is selecting answers that work on the left as well, while retaining enough intermediate positions. The examples distinguish two failures. The initial selection of positions may already preclude a complete family. Even on suitable positions, admissible answers can individually prevent completion.

One concrete next test is whether one can choose the witnesses in (6) with equality at an additional prescribed earlier input $x$, on a suitable collection of tests. The argument of (7) would then work at that $x$ as well, giving a direct condition on the gaps between successive prescribed outputs. This would still leave the need for answers inside the family. The proof by joining suffix minima uses different witnesses at different inputs, and the eight-position example shows exactly what information can be lost there.


## Appendix. Reproducible finite checks

The Python below constructs the complete monoids and their enlargements from scratch. It checks every ordered pair in the claimed domains. The output sizes $(|L|,|R|)$ are $(26,27)$, $(51,58)$ and $(80,81)$.

```python
from itertools import product

def verify(s, seeds, special, preferred, bad, expected):
    U = {tuple(i for i in range(s) if m >> i & 1) for m in range(2**s)}
    def at(f, i):
        return f[i] if i < len(f) else s
    def first(f):
        return next((i for i in range(s) if at(f,i) != i), s)
    def mul(f, g):
        return tuple(f[i] for i in g if i < len(f))
    def answers(a, b):
        p = at(a, first(b))
        return {c for c in U if first(c) == p and mul(c, a) == mul(a, b)}
    def short(c):
        return (len(c), c)
    L = set(seeds)
    while True:
        H = set()
        for a, b in product(L, repeat=2):
            options = answers(a, b)
            c = preferred if (a, b) == special else min(options, key=short)
            assert c in options
            H.add(c)
        if H <= L:
            break
        L.update(H)
    assert len(L) == expected
    assert all(mul(a,b) in L for a,b in product(L,repeat=2))
    assert bad in answers(*special)
    assert not answers(bad, (0,2,3) if expected==80 else (1,2))
    R = L | {bad}
    while True:
        H = {mul(a,b) for a,b in product(R, repeat=2)}
        for a, b in product(L, R-L):
            options = answers(a, b)
            if not (options & R):
                H.add(min(options, key=short))
        if H <= R:
            break
        R.update(H)
    print(s, len(L), len(R), sorted(R-L))
verify(5, [(1,2,4)], ((0,1,3),(0,2)), (0,3), (0,3,4), 26)
verify(8, [(1,3,7),(1,2)], ((1,3,7),(1,2)), (0,3,6,7), (0,3,4,7), 51)
verify(8, [(0,3,4,7),(1,3),(3,4,5,7),(3,5,6,7),(0,2,3)],
       ((0,3,4,7),(1,3)), (3,4,5,7), (3,4,6,7), 80)
```
