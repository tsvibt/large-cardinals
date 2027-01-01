> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/measure-forest-countdown.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# From coherent measures to a finite forest countdown

*Research note · December 23, 2026 · Proposed arguments, with references and a finite checker*

## Result and limitation

A coherent sequence of normal measures yields a two-argument operation. Its output can be reused as either argument. Together with commutative addition of ordinals, this gives a generated algebra with separating finite quotients. Its comparison calculus is exactly the usual Veblen calculus below $\Gamma_0$. A simple countdown on the finite observations has the strength of primitive recursive well-ordering of $\Gamma_0$ in the argument below.

This is a useful calibration and a negative result for the large-cardinal search. The operation remembers the distribution of points carrying measures. Ordinary ordinal functions reproduce the entire generated algebra. The natural operation that reads the measure index back prevents any nontrivial finite quotient at a fixed level.

The proof-theoretic ingredients are established results. The derivation from coherent measures, the quotient argument and the comparison with the countdown are my deductions here. I have not checked priority or formalized them.

## 1. The finite statement

A forest is a finite multiset of trees. A tree $[A,B]$ is a root with two forests of children, left and right. The empty forest is $0$. Write $\{t\}$ for the one-tree forest containing $t$. Count all vertices, including roots, with multiplicities.

Compare forests lexicographically after sorting their trees greatest first. A proper prefix is smaller. To compare trees $s=[A,B]$ and $t=[C,D]$, use

| First compare $A$ and $C$ | Use the comparison of |
|---|---|
| $A<C$ | $B$ with $\{t\}$ |
| $A=C$ | $B$ with $D$ |
| $A>C$ | $\{s\}$ with $D$ |

The tests recurse on smaller pairs. Different drawings can tie. They can be used interchangeably by §3. For example a root with no left children and just one right child whose left forest is nonempty ties that child.

**Countdown.** Start with the greatest forest of at most $n$ vertices. Increase the allowance by one and take the greatest forest strictly smaller than the current one within the new allowance. Repeat until there is none.

**Question.** Does this procedure stop for every $n$?

Each step is a bounded finite search. The numbers of distinct values with at most $0,1,\ldots,8$ vertices are

$$
1,\ 2,\ 5,\ 14,\ 46,\ 163,\ 626,\ 2506,\ 10409.
$$

Write $L=[0,0]$. Through size two the order is
$0<\{L\}<\{L,L\}<\{[0,\{L\}]\}<\{[\{L\},0]\}$.
The corresponding ordinary ordinals are $0,1,2,\omega,\varepsilon_0$. The last is the starting value at size two. With allowance three its next value is $\omega^\omega$.

## 2. Where the rule came from

Assume a coherent sequence $\mathcal U$ of normal measures on cardinals through $\kappa$, of length $o(\kappa)\ge\kappa$ at the top. This is a substantial hypothesis beyond a single normal measure. Write $o(x)$ for the length at $x$, zero where no measures are assigned. The index $i<o(x)$ specifies a normal measure $U(x,i)$ on $x$. Coherence means that the ultrapower by $U(x,i)$ sees the original sequence below $x$ and just its first $i$ entries at $x$ [1]. Thus for $i<x$ the measure concentrates on $y<x$ with $o(y)=i$. Indeed the normal ultrapower represents $x$ by the identity function and $i$ by a constant.

Put
$$
C_a=\{x<\kappa:a<x,\ a<o(x)\},\qquad
F(a,b)=\text{the element of index }b\text{ in the increasing enumeration of }C_a,
$$
with indices starting at zero. For $a<c<\kappa$, $U(\kappa,c)$ concentrates on $C_a$. Hence every row has domain $\kappa$. More importantly, if $x=F(c,d)$ and $a<c$, the *local* measure $U(x,c)$ concentrates on $C_a\cap x$. That set has order type $x$, since $x$ is a cardinal and its normal measure is uniform. Also $x\in C_a$. Consequently

$$
\boxed{F(a,F(c,d))=F(c,d)\quad(a<c).}
$$

Each row is strictly increasing, $F(a,b)>a$, and every output is an infinite initial ordinal, hence a power of $\omega$. The same outputs used as positions can now serve as indices for much richer measures. For example, if $m=F(0,0)$, then $F(m,0)$ is the first point above $m$ carrying a measure of index $m$. All the earlier rows fix this new point.

Use the natural sum $\oplus$ of ordinals to combine a multiset of outputs. This means merging the lists of powers of $\omega$ in Cantor normal form, greatest first, retaining duplicates. This choice models independent branches. We supply this operation separately. For a forest take the natural sum of its trees' values, with empty sum zero. Interpret $[A,B]$ as $F(|A|,|B|)$, where bars here denote values.

**Why the comparisons are forced.** If $|A|<|C|$, the value of $t$ is fixed by row $|A|$. Strict increase of that row reduces the comparison of $s$ and $t$ to comparing $|B|$ with the value of $t$. Interchange the roles for the other inequality. Equal indices use strict increase directly. Natural sums of single powers compare lexicographically. This proves the rules by induction, including transitivity and compatibility of ties with both operations.

An earlier sampling idea collapses for a related reason. Suppose $U,V$ are normal measures on the same $\kappa$. Any ultrafilter on pairs $(x,y)$ with those marginals and concentrating on $x<y$ is their increasing Fubini product. For a relation $R$ put $A=\{x:R_x\in V\}$. By diagonal intersection, for $V$-almost every $y$, simultaneously for every $x<y$, $R(x,y)$ iff $x\in A$. So every such joint law gives the same answer. Just switching the sampling order while preserving these hypotheses cannot create new behavior.

## 3. Exactly what survives

Use the standard binary Veblen hierarchy, $\varphi_0(b)=\omega^b$ and $\varphi_a$ for $a>0$ enumerating the common fixed points of all earlier rows [2]. It satisfies the same comparison laws. Consequently replacing $F$ by $\varphi$ gives exactly the same preorder on forests. The range is all ordinals below $\Gamma_0$. It is closed under Veblen application and natural sum, and every ordinary Veblen normal form in that interval is a finite sum of principal terms in decreasing order.

This also gives a direct normalization. Normalize children first. If the right forest is a singleton whose tree has strictly greater left value than the parent, remove the parent and keep that child. Otherwise keep the node. Sort siblings and retain duplicates. To see completeness, for a normalized node the right value is strictly below its output except in the deletion case. A nonzero fixed point of row $a$ must be a single principal value. A principal value of lower index $c<a$ cannot be fixed by row $a$ in normal form, since any output of row $a$ is already fixed by row $c$. An equal-index principal value cannot be fixed either, by strict increase and the inductive strictness for its own right argument. The empty forest is never a fixed point. The comparison then forces equal normalized nodes to have equal left and right values, proving uniqueness by induction.

Let $G(a)=F(a,0)$ and $u_n=G^n(0)$. In the ordinal interpretation these are $0,1,\varepsilon_0,\varphi_{\varepsilon_0}(0),\ldots$. The greatest value with at most $n$ vertices is $u_n$. Indeed at budget $n+1$ a root with left value $u_n$ has consumed all $n$ remaining vertices on the left, so its right forest is empty. Every smaller index fixes $u_{n+1}$ and sends each input at most $u_n$ strictly below it. A forest with several trees has every component at most $u_n$, and their finite sum remains below $u_{n+1}$.

## 4. Finite quotients and an obstruction

Let $S_n$ be all values of forests with at most $n$ vertices. Observe an arbitrary generated value $x$ only by its comparisons $<,=,>$ with each member of $S_n$. These profiles distinguish marked points and gaps. There are at most $2|S_n|$ profiles since $0$ is marked.

**Claim.** Equal profiles remain equal under both operations, including simultaneous replacement of both arguments.

For $F(a,b)$, comparison with a marked forest reduces to its greatest tree and, in case of equality, whether any siblings remain. The tree comparison rule only tests $a,b$ against marked values or compares the same output against a smaller marked subforest. Thus it depends only on the input profiles.

For $x\oplus y$, fix $y$ and a marked test $t$. Cancel the common multiset of principal terms in $y$ and $t$, obtaining disjoint $y',t'$. Cancellation preserves comparisons. If $y'$ is empty, compare $x$ with $t'$. Otherwise let $z$ be the greatest term of $y'$ and let $p$ be the part of $t'$ strictly above $z$. Then $x\oplus y'<t'$ exactly when $x<p$, and equality is impossible. Both $t'$ and $p$ are marked since they are submultisets of $t$. Symmetry permits changing the second input as well.

The profiles form genuine finite quotient algebras. Forgetting the last tests maps each onto its predecessor, and distinct generated values eventually separate. The cutoff is a finite family of observations with a size bound. Restriction to *every* object below $u_n$ would already be infinite for $n=2$.

**Obstruction.** Suppose we also want to read the index back from a first occurrence. The last available measure index at $G(a)$ is exactly $a$. Otherwise $U(G(a),a+1)$ would see earlier members of $C_a$, contradicting minimality. Here $a+1<G(a)$ since $G(a)$ is an infinite cardinal and $a<G(a)$.

Even the requirement $G(a)\sim G(b)\Rightarrow a\sim b$ makes every finite congruence on this generated algebra trivial. On a finite quotient $G$ would be injective, hence a permutation. Arbitrarily large $k$ would have $u_k\sim0$. Given any generated $x$, choose such a $k$ with $x<u_k$. Since $u_k$ is principal, $x\oplus u_k=u_k$, giving $x\sim0$.

There is an exact weaker option. From the level $n+1$ profile of $G(a)$ recover the level $n$ profile of $a$ by comparing against every $G(t)$ with $t\in S_n$. The map $G$ is strictly increasing since $G(a)$ is the first point of its exact rank. Thus the inverse works with a one-level loss on this range. It cannot work without loss on every level of any separating finite system.

## 5. Strength of the countdown

Let $\mathrm{PRWO}(\Gamma_0)$ mean that every primitive recursive sequence of standard finite Veblen notations below $\Gamma_0$ eventually fails to decrease strictly. This is a uniform arithmetic statement about codes for primitive recursive sequences. It is weaker in form than second-order well-ordering, which quantifies over arbitrary sequences.

**Proposed equivalence over PA.** The assertion that every forest countdown stops is equivalent to $\mathrm{PRWO}(\Gamma_0)$. For the proof-theoretic calibration, Friedman [3, Theorem 0.9A.2] states the equivalence of the latter principle with 1-consistency of $\mathsf{ATR}_0$. I use that metatheorem as stated. A separate route to unprovability uses the primitive recursive fundamental-sequence descent of [4, Theorem 8]. These references concern the ordinal analysis. They make no claims about the forest procedure here.

If a countdown never stops, it gives a primitive recursive descent. Forests of size at most $n+t$ can be enumerated by bounded searches on finite strings, and comparison and normalization are primitive recursive. One can extend a terminating sequence by constant zeros.

For the converse, first observe that if $x_t$ is any strictly descending sequence whose forest sizes are at most $n+t$, the greedy sequence starting at $u_n$ is pointwise at least $x_t$. Indeed $x_{t+1}$ is an eligible candidate below the current greedy value. It remains to put a primitive recursive descent under this linear bound.

### Slowing a descent

Assume we are given a primitive recursive strictly decreasing sequence $\alpha_i$ in Veblen normal form and let $s_i$ be its number of forest vertices. We only use finite comparisons of codes. The following adaptation of the slowing argument in [5] gives explicit control on the forest size.

1. Fix a bounded-loop program computing $s_{i+1}$ from $i$, followed by a loop of at least $s_{i+1}$ dummy steps. Include an initial dummy step. Such programs may use zero, successor, copy, composition and counted loops whose iteration count is frozen on entry. They suffice for primitive recursion by implementing the recursion step as a counted loop, retaining the arguments in spare registers. No single instruction increases the maximum register by more than one.

2. Expand just the next pending command at each step. An atomic command is executed and removed. An unexpanded loop is replaced by the prescribed finite number of copies of its body. Give an atomic command depth zero and a loop depth one greater than the maximum depth of its body. For the remaining commands take the natural sum $g_{i,j}$ of $\omega^d$ over their depths $d$, at step $j$ of run $i$. Count an unexpanded loop as one command and ignore its internal code until expansion. Each step strictly decreases this sum. The clock stays below $\omega^\omega$.

3. The pending list has length at most $C(i+j+1)$ for a program-dependent constant. To see this, retain the list as a stack of partially processed loop bodies with their remaining repetition counts. Always expand the first command. There is at most one active frame per depth and one outer frame. Every repetition count is at most $i+j$ plus a fixed constant, and each frame's body has bounded program length. Each $\omega^d$ uses just $d+1$ vertices. The same linear estimate therefore holds for the clock's forest size, with a larger constant.

4. Put $W(z)=\varphi_{z+1}(0)$. This wrapper is strictly increasing, costs two more vertices, and gives a principal value above $\omega^\omega$. Concatenate the blocks $W(\alpha_i)\oplus g_{i,j}$ over their successive nonempty pending lists. The sequence strictly decreases inside each block and at block boundaries. At global time $t$, the preceding block has already spent at least $s_i$ steps if $i>0$. Also $i+j\le t$. Absorbing $s_0$ into a constant gives a descending sequence $\beta_t$ with size at most $K(t+1)$ for an integer $K\ge1$.

5. Replace each $\beta_t$ by the $K$ successive values $W(\beta_t)\oplus (K-1-r)$ for $0\le r<K$, representing the natural-number tail by leaves. The new sequence is strictly decreasing and at time $Kt+r$ has size at most $Kt+2K+1$. The preceding greedy observation now applies with $n=2K+1$.

The compilation and size bounds are uniform in a bounded-loop program. Termination of a run can be proved by induction on program depth and then on the finite repetition count, without assuming well-ordering of $\Gamma_0$. The change between ordinary Veblen normal forms and forests just lists summands and recursively processes the two arguments. This is why the proof is intended to work in PA. I have not formalized the uniform coding.

## 6. What to test next

The part of the argument using measures reduces to a fixed-point equation. The next candidate should distinguish some two systems that agree on every set $C_a$ and every generated ordinal term. A concrete test is to retain an actual decision $X\in U(x,i)$, for a set $X$ generated during earlier observations, and feed it into later choices of sets. If all such decisions reduce to rank comparisons, this still has the same limitation. If the entire index can be recovered without losing observation depth, §4 forbids a nontrivial finite quotient. Investigate maps between successive observation levels.

The program **measure-forest-check.py** checks the comparisons and compatibility for all 26,569 ordered pairs of values of size at most five, against levels zero through five. It also counts levels through eight. These finite checks do not establish the general claims.

## References

1. M. Golshani and A. Poveda, [The tree property at double successors of singular cardinals of uncountable cofinality with infinite gaps](https://apoveda.scholars.harvard.edu/sites/g/files/omnuum10651/files/apoveda/files/1808.06390-2.pdf), Definition 2.1. Only the local coherence definition is used. Our assumption on length at the top is separate.
2. A. Marcone and A. Montalbán, [The Veblen functions for computability theorists](https://arxiv.org/abs/0910.5442), especially the Veblen term systems. 
3. H. Friedman, [Concrete Mathematical Incompleteness, introductory chapter](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/0.Intro061311-17n3hse.pdf), §0.9A, Theorem 0.9A.2.
4. D. Fernández-Duque and E. Hermo-Reyes, [Deducibility and Independence in Beklemishev’s Autonomous Provability Calculus](https://backoffice.biblio.ugent.be/download/01K76ZTATR5XW230376C2HDZ5J/01K7S5330STVARJGAKF0YFW3EJ), Definition 19 and Theorem 8. This gives related prior work on a combinatorial countdown at the same ordinal.
5. M. Rathjen, [Goodstein’s theorem revisited](https://citeseerx.ist.psu.edu/document?doi=11c34557c59b0857c400b1ae429da60101c04142&repid=rep1&type=pdf), §3, especially Lemma 3.2 and Corollary 3.3.
