> **Provenance.** Imported 2026-12-31. Source: branch cardinals/woodin-replies, commit ec684dfba33f, path jobs/2026-12-26-cardinals-woodin/TRIPLES.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# ZFC proves the three-play principle and all finite list lengths

26 December 2026 · [Finite rules](README.md#the-finite-principle) · [Earlier pair argument](PAIRS.md) · [Checks](check-woodin-triples.py)

**Theorem.** With the rules of the [word game](README.md#the-finite-principle),

$$
\mathrm{ZFC}\ \vdash\quad
\forall k\ge2\ \forall h\ge1\ \exists N>k\ D_h(k,N).
$$

Taking $h=3$ gives $F_3$. Taking $h=k$ gives the original $F_{\mathrm{word}}$. This includes every bounded initial word, repeated public plays, the full transferred word, and a single cut chosen after the list and input. The same proof works for the [whole-table transfer](woodin-reply-table-relay.md#2-the-stronger-version-with-whole-tables).

Consequently, if ZFC is consistent, PA cannot prove that any of these principles implies $\operatorname{Con}(\mathrm{ZFC})$. Such a proof, together with this theorem, would contradict the second incompleteness theorem. The argument gives no estimate of the least board size and leaves the least sufficient theory open.

**Idea.** On a forbidden list, try defending forever along its successive prefixes. At the first failure, the play in that position must be assigned the opposite side by any choice of honest sides. We can recognize *success* on a prefix by an analytic predicate. We never have to recognize failure by an analytic predicate. Instead we test the remaining plays with Borel colorings. When the test tells us a prefix could not have succeeded, we record a permanent color requirement. Combining the colorings while preserving each pair of values at some common stage solves the triple problem. Auxiliary bits then reduce arbitrary finite lists to triples.

## 1. Prefixes of a failed list

Fix $k,h$ and any infinite board with the locality rule in the README. Let $X=(2\times2)^\omega$ be the public plays and $I=[k]^\omega$ the starting words. Use positive integers without a final cap. An **infinite defense from a given input** consists of a private word and a total reply table which never loses against any legal attacks. Early replies may have arbitrary positive values. An attacker getting stuck still gives success. All unused entries are filled, so transfer is defined everywhere.

Side $i$ is **honest at $x$** if it has such a defense from each opposing word, with the witnesses allowed to depend on that word. At least one side is honest at each play. Otherwise take the Red word refuting Blue and the Blue word refuting Red. At this fixed cell, the game in which Blue tries to make Red get stuck is open. Either Blue can force that event, or Red can avoid it, giving a defense to at least one side at that cell. This contradicts the choice of the two words. A private strategy can be stored as a function of the attack sequence alone, since its own past moves can be reconstructed recursively. The same reasoning applies to rows of tables.

Identify the sides with the two bits. Write an instance as $e=(i,x_1,\ldots,x_h,w_0)$ with $w_0\in I$. Say $e\in E_0$ if **no** finite cut $m>k$ works for the linked defenses for $i$ starting at $w_0$, with the original early cap and arbitrary positive late labels. This is closed. A success checks finitely many attack histories and reads finitely many replies and input entries, including the earlier entries read by transfer. The same finite data witness success on a cylinder.

For $1\le j\le h$ let

$$
E_j=\{e\in E_0:\ \text{the first }j\text{ plays admit linked infinite defenses for }i
\text{ from }w_0\}.
$$

These are nested **analytic** sets. Guess the finitely many words and tables as reals. Failure of a proposed defense is witnessed by a finite legal attack, and transfer is continuous. Project the resulting closed witness relation. All choices in a prefix may be made jointly. No uniform choice of witnesses over $e$ is needed.

We have $E_h=\varnothing$. Otherwise choose $m>k$ above every reply of the $h$ tables on attack strings in $[k]^{\le k}$, including the empty string. Their restrictions then succeed at this common cut.

Choose a reference coloring $c^*$ by taking Blue wherever Blue is honest and Red elsewhere. No regularity is assumed of this coloring. For $0\le j<h$ the essential implication is

$$
e\in E_j\setminus E_{j+1}
\quad\Longrightarrow\quad
c^*(x_{j+1})=1-i. \tag{1}
$$

Indeed, choose any infinite defenses for the prefix of length $j$. If side $i$ were honest at $x_{j+1}$, it could continue from the actual output of this prefix. For $j=0$ the input is $w_0$. Thus side $i$ fails honesty at $x_{j+1}$.

## 2. The Borel coloring lemma for triples

A **literal** $(v,b)$ asks for the value $b\in 2$ at a variable $v$. A clause is satisfied when at least one of its literals is true. Let $V$ be a standard Borel space of variables. Let $A_0\supseteq A_1\supseteq A_2\supseteq A_3=\varnothing$ be analytic subsets of a standard Borel parameter space, and let $\ell_1,\ell_2,\ell_3$ be Borel maps from that space to $V\times 2$. Repetitions and different signs are allowed. Suppose a reference assignment $c^*:V\to2$ satisfies

$$
s\in A_j\setminus A_{j+1}
\quad\Longrightarrow\quad
\ell_{j+1}(s)\text{ is true under }c^*
\qquad (0\le j\le2). \tag{2}
$$

**Lemma.** For any analytic set $U\subseteq V\times2$ of literals true under $c^*$, there exists a Borel assignment respecting $U$ and satisfying all the clauses $\ell_1(s)\lor\ell_2(s)\lor\ell_3(s)$ for $s\in A_0$.

**The sequence operation.** Given Borel assignments $d_n:V\to2$, put $d=L((d_n)_n)$ where

$$
d(v)=
\begin{cases}
b & \text{if }d_n(v)=b\text{ for all sufficiently large }n,\\
d_0(v) & \text{otherwise}.
\end{cases}
$$

This is Borel by the countable union and intersection formula for eventual equality. It keeps all eventual requirements and satisfies

$$
\forall y,z\in V\quad\exists n\quad
(d(y),d(z))=(d_n(y),d_n(z)). \tag{3}
$$

If both colors settle, take a sufficiently late stage. If just one settles, the other takes its chosen value infinitely often since there are only two colors. If neither settles, take $n=0$. This includes $y=z$. We only need one common stage, which could be the very first.

**Proof of the lemma.** For $j=2,1,0$, in that order, prove that for every such $U$ there exists a Borel assignment $d$ respecting $U$ and satisfying

$$
P_j(d):\quad
\forall s\in A_j\quad
\bigvee_{t=j+1}^3 \ell_t(s)\text{ is true under }d.
$$

For $j=2$, add to $U$ all $\ell_3(s)$ for $s\in A_2$. They are true under $c^*$ by (2). The resulting union is analytic. Its two bit sections are disjoint analytic subsets of $V$. [Lusin separation](https://people.clas.ufl.edu/zapletal/files/notesset3.pdf#page=60) gives a Borel set containing the section for bit 1 and disjoint from the section for bit 0. Its indicator works.

For $j=1$ or $j=0$, assume the result at $j+1$ for arbitrary analytic $U$ true under $c^*$. Start with $U_0=U$. At each stage $n$ use that result to choose a Borel $d_n$ respecting $U_n$ and satisfying $P_{j+1}(d_n)$. Put

$$
U_{n+1}=U_n\cup
\left\{\ell_{j+1}(s):
   s\in A_j,\quad
   \ell_t(s)\text{ is false under }d_n\text{ for all }j+2\le t\le3
\right\}. \tag{4}
$$

The new set is analytic by Borel restriction and Borel image. Every contributing $s$ lies outside $A_{j+1}$ by $P_{j+1}(d_n)$. Thus every added literal is true under $c^*$ by (2). This justifies the recursion even when clauses share variables with opposite signs. Countable dependent choice suffices for the iteration in ZFC.

Take $d=L((d_n)_n)$. It respects $U$. If $P_j(d)$ failed at $s$, the shorter suffix of literals from $j+2$ through 3 would be false under $d$. This suffix has one or two entries, so by (3) some single $d_n$ also makes all of them false. Formula (4) makes every later $d_r$, $r>n$, satisfy $\ell_{j+1}(s)$. The eventual value rule makes $d$ satisfy it as well, a contradiction. This proves $P_j(d)$ and finishes the lemma. $\square$

The trigger in (4) examines **only the shorter suffix**. Even if the earlier literal already holds, we make it permanent. Neither iteration needs a Borel test of agreement with $c^*$.

## 3. From three plays to every finite length

**Three plays directly.** Set $V=X$, $A_j=E_j$, $\ell_t(e)=(x_t,1-i)$ and $U=\varnothing$. Hypothesis (2) is exactly (1). Thus some Borel coloring $c$ assigns a color other than $i$ to at least one play of every $e\in E_0$. Equivalently, every triple of one color succeeds for that side from every bounded start.

**General length.** Use the usual [splitting of a long clause into ternary clauses](https://www.cs.dartmouth.edu/~deepc/Courses/S19/lecs/lec19.pdf#page=4). The extra point here is that the new clauses still have nested analytic sets satisfying (2).

For every $e\in E_0$ introduce separate variables $p_{e,0},\ldots,p_{e,h}$. Formally take the disjoint union $V=X\sqcup (E_0\times\{0,\ldots,h\})$, a standard Borel space. Extend the reference assignment by

$$
c^*(p_{e,r})=\mathbf 1_{E_r}(e).
$$

Require $p_{e,0}=1$ and $p_{e,h}=0$ in $U$ for all $e\in E_0$. These requirements form a Borel set and are true under the reference assignment. For each $s=(e,r)$ with $e\in E_0$ and $1\le r\le h$, use the following clause, writing $p_{e,r}$ for the bit assigned to that variable and $c(x_r)$ for the bit assigned to the public play.

$$
\underbrace{(p_{e,r-1}=0)}_{\ell_1(s)}
\quad\lor\quad
\underbrace{(c(x_r)=1-i)}_{\ell_2(s)}
\quad\lor\quad
\underbrace{(p_{e,r}=1)}_{\ell_3(s)} . \tag{5}
$$

All three literal maps are Borel. Take $A_0$ to be this entire parameter space, $A_1=\{(e,r):e\in E_{r-1}\}$, $A_2=\{(e,r):e\in E_r\}$ and $A_3=\varnothing$. These sets are nested and analytic. To check (2), there are exactly three cases.

| Condition on $e$ | Literal true in the reference assignment | Reason |
|---|---|---|
| $e\notin E_{r-1}$ | First | The previous prefix failed |
| $e\in E_{r-1}\setminus E_r$ | Second | Side $i$ fails honesty at $x_r$ by (1) |
| $e\in E_r$ | Third | The longer prefix succeeded |

Apply the lemma once to this entire family and restrict the resulting Borel assignment to $X$. If all $x_r$ in a forbidden instance had color $i$, (5) would propagate $p_{e,0}=1$ all the way to $p_{e,h}=1$, contrary to the required endpoint. This argument only uses satisfaction of the clauses and the two endpoints. The final interior bits may differ from actual prefix success. We therefore get the same conclusion as for triples, uniformly in $h$.

In fact one can take the countable disjoint union of the instance spaces over **all** $k,h$ on a single infinite board, tagging auxiliary variables by their instance and sharing the variables $x\in X$. The reference coloring on $X$ is independent of both integers. Countable unions preserve analyticity. Thus a single Borel coloring suffices simultaneously on that board, with cuts and witnesses still allowed to depend on the list, input and parameters.

## 4. One strategy and a finite board size

Use [Martin's Borel determinacy theorem](https://www1.cmc.edu/pages/faculty/MONeill/math188/papers/martin1.pdf) on the public bit game with Blue payoff $c^{-1}(\mathrm{Blue})$. The winning side $i$ has a strategy $\sigma$ every one of whose outcomes has color $i$. By §3, for each ordered list of $h$ such outcomes and each starting input there is a common successful finite cut.

Suppose some fixed $k,h$ had a bad finite board at every size $N>k$. Restrict a board to a smaller size by restricting histories, labels and visible private coordinates. Locality makes this well defined. A good restriction would make the larger board good. Extend the public strategy arbitrarily, use the smaller witnesses on each restricted list and input, and pad unused cells. Attacks still have the old bound $m$, and every transferred coordinate read through the cut still has the old value. In the whole-table version, removing the first address symbol keeps every required address inside the previous visible domain. Thus badness is preserved by restriction.

There are finitely many boards of each size. König's lemma gives a nested chain of bad boards, whose union is an infinite board by locality. Each finite decision uses only finitely many labels and visible entries, so it stabilizes once they fit on the board. Apply the preceding construction there. The space $[\sigma]^h\times I$ is compact. The successful tests cover it by open cylinders, each with a fixed finite cut and finite witness data. Choose a finite subcover. Take $N$ above $k$, the cuts, the inspected coordinates and the witness values of these finitely many tests. Every compatible finite play and bounded start extends to an infinite one, so the truncated public strategy works on the size-$N$ board in the chain. Restrict the witnesses of a covering cylinder and fill unused entries arbitrarily, computing transfers from the chosen tables. This contradicts badness. $\square$

The same reasoning handles the singleton all-ones start. For the table version use the product of the finite starting alphabets over the countably many addresses as $I$. Through each fixed cut there are still only finitely many coordinates to inspect. The proof gives a size $N$ for each $k,h$. It does not assert a uniform finite size for unbounded $h$.

## 5. Why the auxiliary bits matter

At four plays a direct iteration of (4) would have to recover three simultaneous values. For example, take three sequences whose vector at time zero is $(1,1,0)$ and which then alternate $(0,1,1)$ and $(1,0,1)$. The rule $L$ returns $(1,1,1)$, which never occurred.

**No Borel operation on individual binary sequences can both preserve eventual values and always recover three simultaneous values.** Suppose $H:2^\omega\to 2$ had these properties, where recovery means that for every three sequences the three output bits occur together at some one index. Set

$$
\mathcal U=\{A\subseteq\omega:H(\mathbf 1_A)=1\}.
$$

Apply recovery to a sequence and its complement, allowing repetitions. Exactly one of $A,A^c$ belongs to $\mathcal U$. Apply recovery to the indicators of $A,B,A\cap B$. The output for $A\cap B$ must be the conjunction of the outputs for $A,B$. Thus $\mathcal U$ is an ultrafilter, and preserving eventual values makes it nonprincipal. In particular it is invariant under finite changes. A Borel subset of Cantor space invariant under finite changes is meager or comeager. Indeed, if nonmeager it is comeager on a cylinder by the Baire property, and finitely many flips of initial bits carry this to the whole space. Complementing all bits is a homeomorphism exchanging $\mathcal U$ and its complement, impossible in either case.

The reduction in §3 keeps the number of simultaneous values required at two, regardless of $h$.

## 6. Proof status and scope

This is a research proof, without formal verification or a claim of priority. The descriptive set theory inputs are separation of disjoint analytic sets, closure of analytic sets under Borel restriction and Borel image, and Borel determinacy. The [test script](check-woodin-triples.py) checks the sequence operation, finite instances of the nested iterations and the auxiliary-bit reduction. The earlier [pair proof](PAIRS.md) can be replaced for these boards by one iteration of (4) after the last-play separation.

The [earlier honest infinite game](LITERATURE.md#the-infinite-game-is-equivalent-to-lightface-determinacy) asks for a strategy ensuring **honesty** at every outcome. The new strategy ensures **finite-cut success** for all finite lists. The Borel assignment can change a play's reference color, so the [payoff complexity obstruction](woodin-reply-table-relay.md#5-an-exact-test-of-the-transfer) remains consistent with this result. Any future large-cardinal reversal for a modified rule must address the following general test.

> If failures form an analytic family of finite clauses with nested analytic prefix predicates, and the literal at the first failed prefix is always true in a single reference assignment, the argument of §§2–3 supplies a Borel solution. The prefix predicates need only be analytic. Changing the encoding of an infinite witness or passing more of it by a continuous transfer leaves this argument available whenever the same requirements hold.
