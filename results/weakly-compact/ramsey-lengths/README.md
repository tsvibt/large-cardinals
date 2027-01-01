# Two Ramsey lengths: a countable statement for weakly compact cardinals, and its exact strength

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01. Made for the search under the [wider scope](../../../method/criteria.md#scope-since-1-january-2027), following the [search rules](../../../method/search-rules.md). The greedy rule is taken from [greedy kernels on a countable order](../../vopenka/greedy-kernels/README.md). Revised the same day by a separate job of the same model, to answer two reports. [Section 12](#12-changes-after-review) lists every change. Small additions by the third reader, the same model, are in [section 13](#13-changes-after-a-further-reading). Not peer reviewed.

Status: **checked by a second reader**: Theorems 1 and 2, Corollary 3 and Proposition 4. Also the remark on the greedy rule in section 10, assuming Enayat's theorem as printed in the source named there, whose proof no reader here has read. The reader is reader c (Claude, claude-opus-5-6), who read the whole repaired text and found that it holds as written. Reports a and b were written on the first version and say "holds as written" and "holds with repairs named". The writer, the reviser and all three readers are the same model (claude-opus-5-6), so these readings are not independent. No reader of another vendor has seen the note.

Reports: [summary](../../../reviews/search-small-notions/summary.md), [a](../../../reviews/search-small-notions/review-a.md), [b](../../../reviews/search-small-notions/review-b.md), both on the first version, and [c](../../../reviews/search-small-notions/review-c.md), on the repaired version.

Depends on: steps (i) to (iv) of [section 4 of the note on greedy kernels](../../vopenka/greedy-kernels/README.md#4-what-the-greedy-rule-gives), which are checked by a second reader of the same model as the writer. Nothing else from that note is used. The proofs use only textbook facts of logic: completeness, compactness, countable elementary substructures and Gödel's second theorem. The remark on the greedy rule in section 10 is not part of the theorems. It uses a theorem of Enayat.

**In short.** Ramsey's theorem for pairs holds for the length ω. A larger infinite length with the same property is a weakly compact cardinal. So ask for one countable linear order, with a countable family of relations that is closed under one greedy rule, in which *two* infinite lengths have the Ramsey property as far as the family can see. The result is exact, and it is a partial collapse. Two lengths are as strong as the consistency of ZFC with an n-Mahlo cardinal for each standard n. That is the level of known finite statements announced by Friedman. They are not as strong as the consistency of ZFC with one weakly compact cardinal, if that theory is consistent. Three lengths give the consistency of ZFC with one weakly compact cardinal. With m+1 lengths one lies strictly between m−1 and m of them, if ZFC with m weakly compact cardinals is consistent. The topmost Ramsey length is always worth only the Mahlo scheme, because no Ramsey length above it is there to see its subsets. It does not help to put the topmost length strictly inside a longer order (Proposition 4).

## 1. Statement

Let $(L,<)$ be a countably infinite linear order. Each power $L^d$ is ordered **lexicographically**: compare the first coordinate in which two words differ. Let $\mathcal F$ be a countable family of relations on $L$, each with finitely many arguments, that contains $<$.

**Tests.** A **test** is a finite conjunction of relations from $\mathcal F$ whose arguments are variables or fixed elements of $L$.

**Greedily closed.** A directed graph on $L^d$ is a set of pairs $w\to v$. A **greedy kernel** of it is a set $K\subseteq L^d$ such that for all $w$: $w\in K$ if and only if there is no $v<w$ with $w\to v$ and $v\in K$. So one scans the words in order and keeps a word unless it points to an earlier kept word. The family is **greedily closed** if every graph on a power of $L$ whose edge relation is a test has a greedy kernel in $\mathcal F$.

**Ramsey lengths.** Let $I$ be $L$ or an initial segment $L_{<h}=\{x:x<h\}$ with $h\in L$, and let $I$ have at least three points. $I$ is a **Ramsey length** if for every test $R(x,y)$ there is a strictly increasing $f:I\to I$, whose graph is a test, such that $R(f(x),f(y))$ has the same truth value for all $x<y$ in $I$.

**The statement $\mathsf{RL}_m$** ($m\ge1$). There are $L$ and a greedily closed $\mathcal F$ such that $L$ and at least $m$ proper initial segments $L_{<h}$ are Ramsey lengths.

So $\mathsf{RL}_m$ asks for $m+1$ Ramsey lengths, one of which is the whole order. $\mathsf{RL}_1$ asks for two.

### Small cases by hand

* **One length is free.** Take $L=\omega$ and all relations on it, and pass to a countable elementary substructure that keeps $\omega$. Kernels exist because $\omega^d$ is well-ordered. Ramsey's theorem gives an infinite homogeneous set, and $f$ lists it.
* **Three points fail.** On $0<1<2$ the only increasing map is the identity, and a coloring can be nonconstant. With two points there is one pair and nothing to ask. This is the reason for "at least three points".
* **$\omega+\omega$ fails.** Color a pair by whether both points lie in the same copy. Three points cannot be pairwise in different copies. So all values of $f$ lie in one copy. It is not the first copy, because $f(x)<f(\omega)$ for infinitely many $x$, and $f(\omega)$ would have infinitely many points below it. It is not the second, for the same reason: $f(\omega)=\omega+j$ has only $j$ points of the second copy below it.

## 2. Complexity and kind

**Class as written: $\Sigma^1_1$.** One set of natural numbers codes the order and a list of the family. That a listed relation is a kernel, and that a listed conjunction is a suitable $f$, are arithmetical conditions.

**Lower class:** by Theorem 1, $\mathsf{RL}_m$ is equivalent over ZFC to a consistency statement, so to a $\Pi^0_1$ sentence. No clean finite form is given here.

**Kind: model-fragment construction.** The Ramsey clause is combinatorial, and it is the clause people know. The closure rule is not innocent. It gives all first-order definitions and all recursions along powers of $L$. A witness can be read off, unchanged, from the ordinals and classes of a model (section 7).

## 3. The theorems

**Theories.** GBC is Gödel–Bernays set theory with global choice. It speaks of sets and classes, and classes may be defined by formulas that quantify over sets only. An uncountable cardinal κ is **weakly compact** if every coloring of its pairs with two colors has a homogeneous set of size κ. A cardinal is **0-Mahlo** if it is strongly inaccessible. It is **(n+1)-Mahlo** if it is strongly inaccessible and every closed unbounded subset of it contains an n-Mahlo cardinal.

* **Rec$_d$**: every class graph on $\mathrm{Ord}^d$, ordered lexicographically, has a greedy kernel that is a class.
* **Ram**: for every class $R$ of pairs of ordinals there is a strictly increasing class function $f:\mathrm{Ord}\to\mathrm{Ord}$ such that $R(f(x),f(y))$ has the same truth value for all $x<y$.
* $W_m=\mathrm{GBC}+\{\mathrm{Rec}_d:d\ge1\}+\mathrm{Ram}+$ "there are at least $m-1$ weakly compact cardinals".
* $T_m=\mathrm{ZFC}+$ "there are at least $m$ weakly compact cardinals". $T_0=\mathrm{ZFC}$.
* $M_m=\mathrm{ZFC}+\{$"there are $m-1$ weakly compact cardinals and, above them, an $n$-Mahlo cardinal" $:n$ standard$\}$. So $M_1$ is ZFC with an $n$-Mahlo cardinal for each standard $n$.

> **Theorem 1 (ZFC).** For every $m\ge1$: $\mathsf{RL}_m$ holds if and only if $W_m$ is consistent.

> **Theorem 2 (ZFC).** For every $m\ge1$: $W_m$ is consistent if and only if $M_m$ is consistent.

> **Corollary 3.**
> 1. ZFC proves: $\mathsf{RL}_m\iff\mathrm{Con}(M_m)$. In particular $\mathsf{RL}_1\iff\mathrm{Con}(\mathrm{ZFC}+\{\text{there is an }n\text{-Mahlo cardinal}:n\})$.
> 2. $T_m$ proves $\mathsf{RL}_m$, and ZFC proves $\mathrm{Con}(T_m)\Rightarrow\mathsf{RL}_m\Rightarrow\mathrm{Con}(T_{m-1})$.
> 3. If $T_m$ is consistent, ZFC proves neither $\mathsf{RL}_m\Rightarrow\mathrm{Con}(T_m)$ nor $\mathrm{Con}(T_{m-1})\Rightarrow\mathsf{RL}_m$.
> 4. ZFC proves: $\mathsf{RL}_m$ holds for all $m$ if and only if the theory $\bigcup_mT_m$ is consistent.

The last result says that nothing changes if the whole order is not asked to be a Ramsey length. Let $\mathsf{P}_m$ say: there are a countably infinite linear order $L$ and a greedily closed $\mathcal F$ such that at least $m+1$ **proper** initial segments $L_{<h}$ are Ramsey lengths.

> **Proposition 4 (ZFC).** For every $m\ge1$: $\mathsf{P}_m$ holds if and only if $\mathsf{RL}_m$ holds.

So two proper Ramsey lengths have exactly the strength of $\mathsf{RL}_1$. If $T_1$ is consistent, ZFC does not prove that they give $\mathrm{Con}(T_1)$.

**Nearest precedent.** Enayat proved that GBC with "Ord is weakly compact" and ZFC with the scheme "there is an $n$-Mahlo κ with $V_\kappa$ elementary in $V$ for $\Sigma_n$ formulas" have the same theorems about sets (*Automorphisms, Mahlo cardinals, and NFU*, 2004). That paper was not opened. The theorem is read here as restated in [Enayat, *Set theory with a proper class of indiscernibles*, Theorem 2.4.12](https://arxiv.org/abs/2008.07706). There "Ord is weakly compact" means that every class tree of height Ord, all of whose levels are sets, has a class branch of length Ord (Definition 2.4.3). [Enayat and Hamkins, Remark 3.3](https://arxiv.org/abs/1610.02729), was read only through an automated summary. Theorem 2 for $m=1$ is a relative of it, for consistency only and with the recursions Rec$_d$ added. The proof below is self-contained.

## 4. Tools inside the order

Let $\mathcal F$ on $L$ be greedily closed and let $\mathcal T$ be the set of tests. From the [note on greedy kernels](../../vopenka/greedy-kernels/README.md#4-what-the-greedy-rule-gives), whose steps (i) to (iv) use only greedy closure:

* **(i)** $\mathcal T$ is closed under first-order definitions with parameters from $L$. Kernels of graphs in $\mathcal T$ are in $\mathcal T$.
* **(ii)** Every nonempty subset of $L^d$ in $\mathcal T$ has a lexicographically least element.
* **(iii)** A graph has at most one kernel in $\mathcal T$.
* **(iv) Guarded recursion.** If $\varphi_1,\dots,\varphi_s$ are first-order formulas over $\mathcal T$ with new symbols $S_1,\dots,S_s$, there are $S_1,\dots,S_s\in\mathcal T$ with $S_l(i,x)\iff\varphi_l(i,x,S_1^{<i},\dots,S_s^{<i})$ for $i\in L^k$, where $S^{<i}$ may be asked only at indices below $i$.

"Induction" below always means: take a least counterexample by (ii). So every property used must be given by a relation in $\mathcal T$. Functions are in $\mathcal T$ if their graphs are. $0$ is the least point of $L$. In this section $I$ is a Ramsey length, so $I=L$ or $I=L_{<h}$.

**Lemma 1.**
(a) If $f:I\to I$ is strictly increasing and in $\mathcal T$, then $f(x)\ge x$.
(b) $I$ has no last point.
(c) **Regularity.** Let $a\in I$ and let $g\in\mathcal T$ be a partial function from $(L_{<a})^k$ to $I$. Then the values of $g$ are bounded in $I$.

*Proof.* (a) If $x$ is least with $f(x)<x$, then $x'=f(x)$ has $f(x')<x'$ and $x'<x$.

(b) Let $e$ be the last point. Color $x<y$ by whether $y=e$. Let $f$ be as in the definition. By (a) $f(e)=e$. There are $x<y<e$. The pair $(x,e)$ goes to a pair with second point $e$. The pair $(x,y)$ goes to one with second point $f(y)<e$. Contradiction.

(c) Let $k=1$ and let the values be unbounded. For $x\in I$ let $b(x)<a$ be the least $d$ with $g(d)\ge x$. Then $b$ does not decrease. Color $x<y$ by whether $b(x)=b(y)$, and let $f$ be as in the definition. If the color is always "equal", all $b(f(x))$ are one $d$, so $f(x)\le g(d)$ for all $x$. This contradicts (a) for $x>g(d)$, which exists by (b). If the color is always "unequal", $b\circ f$ is strictly increasing from $I$ into $L_{<a}$. But $b(f(a))\ge a$ by (a). Contradiction. For $k>1$ use the case of fewer arguments to take the supremum over the last argument, and repeat. ∎

**Lemma 2 (Stabilization).** Let $r_y\subseteq I$ for $y\in I$, with "$x\in r_y$" in $\mathcal T$. There is a strictly increasing $f:I\to I$ in $\mathcal T$ such that for every $\delta\in I$ there is $s(\delta)\in I$ for which all $r_{f(\xi)}$ with $\xi\ge s(\delta)$ have the same intersection with $L_{<\delta}$.

*Proof.* Color $y<y'$ **up** if $r_y=r_{y'}$ or the least point in which they differ belongs to $r_{y'}$, otherwise **down**. Let $f$ be homogeneous, say with color up. Let $\delta$ be the least point without $s(\delta)$, and let $s(\delta')$ be least possible for $\delta'<\delta$. By Lemma 1 (c) there is a bound $t\in I$ of all these $s(\delta')$. If $\delta$ is $0$ or a limit, $s(\delta)=t$ works. If $\delta$ is the next point after $\delta'$, then for $\xi\ge t$ the sets agree below $\delta'$. So if $\delta'\in r_{f(\xi)}$ and $\xi<\xi'$, then $\delta'\in r_{f(\xi')}$, since otherwise the color would be down. So membership of $\delta'$ changes at most once after $t$. In each case $s(\delta)$ exists. The color down is symmetric. ∎

**Corollary (strong limit).** If $a\in I$, there is no injective $y\mapsto r_y\subseteq L_{<a}$ on $I$ in $\mathcal T$. Otherwise $r_{f(\xi)}$ would be constant from $s(a)$ on.

**The point $\omega_L$.** Now let $L$ be Ramsey and let some proper segment $L_{<h}$ be Ramsey. By Lemma 1 (b), $h$ is a positive point without immediate predecessor. Let $\omega_L$ be the least such point. Every Ramsey segment $L_{<h}$ has $h\ge\omega_L$. Functions in $\mathcal T$ from $(L_{<n})^k$ to $L_{<\omega_L}$ with $n<\omega_L$ are bounded below $\omega_L$: for $k=1$ by induction on $n$, then as above.

From here on, $I$ is $L$ or $L_{<h}$ with $L_{<h}$ Ramsey and $h>\omega_L$. So $\omega_L\in I$. $L$ itself is assumed Ramsey.

**Lemma 3 (Closed points).** Let $F_1,\dots,F_q\in\mathcal T$ be partial functions from powers of $I$ to $I$, and $b\in I$. There is $c\in I$, $c>b$, such that each $F_r$ maps arguments below $c$ to values below $c$.

*Proof.* By Lemma 1 (c), $u(x)=$ the least $u>x$ above all values of the $F_r$ at arguments $\le x$ is defined on $I$. By guarded recursion let $s(n)$, for $n\in I$, be the least $z\ge b$ with $z\ge u(s(n'))$ for all $n'<n$. It exists, by induction and Lemma 1 (c). Then $c=s(\omega_L)$ works: a point $x<c$ is below some $u(s(n))\le s(n+1)$, and so finitely many points below $c$ are all below some $s(n+1)$, with values below $u(s(n+1))\le c$. ∎

**Lemma 4 (Pairing).** Order pairs by maximum, then lexicographically; write $\triangleleft$. There is a bijection $p:L^2\to L$ in $\mathcal T$ that carries $\triangleleft$ to $<$. It satisfies $a,b\le p(a,b)$, and $b<p(a,b)$ if $a>0$. It maps $I^2$ to $I$ and $(L_{<\omega_L})^2$ to $L_{<\omega_L}$.

*Proof.* Let $p(a,b)$ be the least point above all $p(a',b')$ with $(a',b')\triangleleft(a,b)$. This is a guarded recursion with index $(\max(a,b),a,b)$. If a pair in $I^2$ is $\triangleleft$-least without a value in $I$, the earlier pairs form a bounded domain, so by Lemma 1 (c) their values are bounded in $I$, a contradiction. The same argument works for $L_{<\omega_L}$. So $p$ is defined and strictly increasing for $\triangleleft$. The map $r\mapsto p(0,r)$ is strictly increasing, so $p(0,r)\ge r$. *Onto:* let $s$ be the least point that is not a value. Then $p(0,s)>s$. The $\triangleleft$-least pair with value above $s$ has only earlier values below $s$, so its value is at most $s$, a contradiction. *Components:* for $r=\max(a,b)$ the pair $(0,r)$ is the first with maximum $r$, so $r\le p(0,r)\le p(a,b)$. If $a>0$, then either $b<r$, or $(0,b)\triangleleft(a,b)$ and $b\le p(0,b)<p(a,b)$. ∎

**Every point codes a sequence.** Write $s=p(s_0,s')$. By recursion on $i<\omega_L$ let $\mathrm{dec}(s,0)=s_0$ and $\mathrm{dec}(s,i+1)=\mathrm{dec}(s',i)$. By recursion on $v<\omega_L$ let $\mathrm{upd}(s,0,z)=p(z,s')$ and $\mathrm{upd}(s,v+1,z)=p(s_0,\mathrm{upd}(s',v,z))$. For $i\ge\omega_L$ or $v\ge\omega_L$ let the values be $0$ and $s$. By induction $\mathrm{dec}(s,i)\le s$, and $\mathrm{upd}(s,v,z)$ codes the sequence of $s$ with entry $v$ changed to $z$. If $c>s,z$ is closed under $p$, then $\mathrm{upd}(s,v,z)<c$.

**Codes of formulas.** Fix a finite relational language. Its formulas are coded by points $n=p(\tau,n')$ below $\omega_L$, where $\tau>0$ is one of finitely many fixed types (atoms, "not both", "there is $x_v$"), and $n'$ codes the variables or the immediate subformulas. By Lemma 4 subformulas have smaller codes. All other points $n$ count as false. For a structure in $\mathcal T$ on a set of points, the relation "formula $n$ is true under the assignment $s$" is in $\mathcal T$, by guarded recursion on $n$. Each standard formula has a code, and for it this relation is ordinary truth.

**Joining.** A code $n<\omega_L$ need not be standard. Still, finitely many coded formulas with their own sequences can be combined by a standard formula into one coded formula with one sequence. Rename variables: to shift all variables of $n'$ by $k<\omega_L$ is a recursion on $n'$, and by induction on $n'$ the result is below $\omega_L$ and has the expected truth values. Join sequences: put the first $k$ entries of $s$ in front of $s'$, by recursion on $k$. Here $k=n$ is enough, because variables that occur in $n$ have numbers below $n$. If $s,s'<c$, $k<\omega_L\le c$ and $c$ is closed under $p$, the joined sequence is below $c$. All this is given by functions in $\mathcal T$.

In more detail. By induction on $n$, for all sequences at once, the truth of formula $n$ depends only on entries with numbers below $n$. Also by induction, the shifted formula is true at $s$ exactly when the formula itself is true at $s$ with its first $k$ entries removed. This passes the quantifier step because removing the first $k$ entries commutes with a change at a place $v\ge k$, which becomes place $v-k$. No other renaming is needed. To put a new variable in the place of the shifted $x_0$ or $x_1$, quantify over the shifted variable and add that it equals the new one. Equality is definable from $<$. A point $n$ that is not below $\omega_L$ counts as a false formula. In joining, replace it by one fixed code of a false formula. That is a definition by finitely many cases.

**Lemma 5 (Extension).** Let $\mathfrak A=(I;<,R_1,\dots,R_q)$ with $R_i\in\mathcal T$ and $p$ among them. There are in $\mathcal T$ a structure $\mathfrak A^*=(I^*;<^*,R^*_1,\dots,R_q^*)$ with $I^*\subseteq I$ and a map $e:I\to I^*$ such that

1. $e$ is elementary for all standard formulas;
2. every element of $I^*$ that is $<^*e(x)$ has the form $e(x')$;
3. some element of $I^*$ is above all $e(x)$;
4. every nonempty subset of $I^*$ in $\mathcal T$ has a $<^*$-least element.

*Proof.* For $i=p(n,q)\in I$ let $D_i$ be the set of $y\in I$ for which formula $n$ holds in $\mathfrak A$ with $x_0=y$ and the remaining variables read from $q$. Let $G_i:I\to I$ give the least $z$ such that formula $n$ holds with $x_0=z$, $x_1=y$ and the rest from $q$, and $0$ if there is none. Apply Lemma 2 to $r_y=\{i:y\in D_i\}$. Let $U(i)$ say that $f(\xi)\in D_i$ for all large $\xi$. By Lemma 2, for each $i$ either $U(i)$ holds, or $f(\xi)\notin D_i$ for all large $\xi$. Moreover:

> (+) If $a\in I$ and $j:L_{<a}\to I$ is in $\mathcal T$, then for all large $\xi$ and **all** $x<a$: $f(\xi)\in D_{j(x)}\iff U(j(x))$.

Indeed the $j(x)$ are bounded by some $\delta\in I$, and $\xi\ge s(\delta)$ is enough. Also $f(\xi)\ge\xi$, so $U(i)$ fails if $D_i$ is bounded in $I$.

Say that something holds *for most $y$* if it holds for $y=f(\xi)$ for all large $\xi$. Call $i,i'$ equivalent if $G_i(y)=G_{i'}(y)$ for most $y$. Let $I^*$ be the set of indices that are least in their class. Let $R^*(i_1,\dots)$ hold if $R(G_{i_1}(y),\dots)$ for most $y$. Let $e(x)$ be the index for the constant function $x$. By joining, for a standard formula ψ the index of the set of $y$ with $\mathfrak A\models\psi(G_{i_1}(y),\dots)$ is a function in $\mathcal T$ of $i_1,\dots$, and so is the index of a function that gives the least witness for ψ. So the usual induction shows for each standard formula ψ that $\mathfrak A^*\models\psi(i_1,\dots)$ exactly when $\mathfrak A\models\psi(G_{i_1}(y),\dots)$ for most $y$. This gives 1. For 3 take the function $y\mapsto y$.

2: Let $G_i(y)<x$ for most $y$. If for no $x'<x$ we had $G_i(y)=x'$ for most $y$, then by (+) some $y$ has $G_i(y)<x$ and $G_i(y)\ne x'$ for all $x'<x$.

4: If $X$ has no $<^*$-least element, let $i_0$ be the least point of $X$ and $i_{n+1}$ the least point of $X$ with $i_{n+1}<^*i_n$, for $n<\omega_L$. By (+), with $a=\omega_L\in I$, one $y$ satisfies $G_{i_{n+1}}(y)<G_{i_n}(y)$ for all $n<\omega_L$. So the set of these values has no least element, against (ii). ∎

## 5. The constructible part of the order

We build, inside $\mathcal T$, a version of Gödel's constructible universe whose sets are points.

**The recursion.** Let $A\subseteq L$, $E\subseteq L^2$ and $\mathrm{Sat}$ be defined together. Put $\mathfrak M_\gamma=(A\cap L_{<\gamma};E,<)$.

* $\mathrm{Sat}(\gamma,n,s)$: formula $n$ is true in $\mathfrak M_\gamma$ under the assignment $i\mapsto\mathrm{dec}(s,i)$. An atom is counted false if one of its values is not in $A\cap L_{<\gamma}$.
* For $\alpha=p(\gamma,p(n,s))$ with $n<\omega_L$ let $B_\alpha=\{x\in A:x<\gamma,\ \mathrm{Sat}(\gamma,n,\mathrm{upd}(s,0,x))\}$. Let $B_\alpha=\varnothing$ if $n\ge\omega_L$. Note $\gamma\le\alpha$.
* $A(\alpha)$: no $\beta<\alpha$ in $A$ has $\{x:E(x,\beta)\}=B_\alpha$.
* $E(x,\alpha)$: $A(\alpha)$ and $x\in B_\alpha$.

This is a guarded recursion with index $(\alpha,\text{phase},n)$. Phase 0 computes $\mathrm{Sat}(\alpha,\cdot,\cdot)$ from $A,E$ at points below α and from smaller $n$. Phase 1 computes $A(\alpha)$ and $E(\cdot,\alpha)$; the condition $A(\alpha)$ in the last line is written out. All quantifiers are bounded by the index: a quantifier "there is $x_v$" in $\mathrm{Sat}$ ranges over the $z<\gamma$ **with $A(z)$** and passes from $s$ to $\mathrm{upd}(s,v,z)$. The question $A(z)$ is asked at a smaller index, since $z<\gamma$. Without it $\mathrm{Sat}$ would not be truth in $\mathfrak M_\gamma$: "there is $x$ with not $x=x$" would hold as soon as some $z<\gamma$ is outside $A$, because atoms with a value outside $A$ count as false.

Write $\mathrm{ext}(a)=\{x:E(x,a)\}$ for $a\in A$, and $\mathbb L=(A,E)$. Then $E(x,a)$ implies $x<a$, and different $a\in A$ have different $\mathrm{ext}(a)$. Also:

> (5.1) Every subset of $A\cap L_{<\gamma}$ that is definable over $\mathfrak M_\gamma$ by a standard formula with parameters is $\mathrm{ext}(a)$ for some $a\in A$. If $\gamma\in I$, then $a\in I$.

The point $a$ is α or an earlier one, where $\alpha=p(\gamma,p(n,s))$ and $s$ codes the finitely many parameters.

**Lemma 6 (Coherence).** Let $J$ be an initial segment of $L$ and $\mathfrak N=(J;<,p',\mathrm{dec}',\mathrm{upd}',\mathrm{Sat}',A',E')$ a structure in $\mathcal T$. Suppose $\mathfrak N$ satisfies the finitely many sentences saying that there is a least positive point without predecessor, that $p'$ is a bijection of $J^2$ with $J$ carrying $\triangleleft$ to $<$, and that the other relations satisfy the clauses above. Then all relations of $\mathfrak N$ are the restrictions of $p,\dots,E$ to $J$. Conversely the restrictions to $J=L_{<\lambda}$ satisfy these sentences if $\lambda>\omega_L$ is closed under $p$. So do the restrictions to $I$.

*Proof.* The first point without predecessor is $\omega_L$ in both. At the $\triangleleft$-least pair where $p'\ne p$ both values are the least point above the same set. Then the clauses for dec, upd and the last three relations have quantifiers bounded by the index, so a least disagreement is impossible. Conversely, $J$ is closed under $p$, dec and upd, and bounded quantifiers do not see points outside $J$. Every point of $J$ is a value of $p$ on $J^2$, because components are not above the code. ∎

**Lemma 7 (Condensation).** Let $I=L_{<h}$, $z\in A$ and $\mathrm{ext}(z)\subseteq L_{<\delta}$ with $\delta<h$. Then $z<h$.

*Proof.* Take $\lambda>z,h$ closed under $p$, and $\delta'\in I$ above δ and $\omega_L$ closed under $p$ (Lemma 3 for $L$ and for $I$). Let $\mathfrak B$ be $(L_{<\lambda};<,p,\dots,E)$ with a constant for $z$. Let $X$ be the set of all points "the least $y$ such that formula $n$ holds in $\mathfrak B$ of $y$ and the sequence $s$", with $n<\omega_L$ and $s<\delta'$. Then $X\in\mathcal T$. It contains $z$ and $L_{<\delta'}$. By joining, finitely many members of $X$ and a standard formula about them can be replaced by one coded formula and one sequence below $\delta'$. So $X$ is an elementary substructure for standard formulas. List $X$ in increasing order by $g(\xi)=$ the least element of $X$ above all earlier values. The domain of $g$ is not $L$, by Lemma 1 (a), since $g(\xi)<\lambda$. So it is some $L_{<\theta}$. If $\theta\ge h$, sending $g(\xi)$ back to its least index would make a partial function from $L_{<\delta'}$ onto $I$, against Lemma 1 (c). So $\theta<h$. Carry the structure of $X$ to $L_{<\theta}$ by $g^{-1}$. By Lemma 6 the result is the restriction of $p,\dots,E$. Let $z_0=g^{-1}(z)<\theta$. Then $z_0\in A$. The map $g$ is the identity below $\delta'$, and all points of $\mathrm{ext}(z)$ are below δ, so $\mathrm{ext}(z)\subseteq\mathrm{ext}(z_0)$. If $x\in\mathrm{ext}(z_0)$, then $g(x)\in\mathrm{ext}(z)$, so $x\le g(x)<\delta$ and $g(x)=x$. Hence $\mathrm{ext}(z_0)=\mathrm{ext}(z)$. So $z=z_0<h$. ∎

**Classes.** A set $Y\subseteq A$ in $\mathcal T$ is **amenable** if for every γ there is $a\in A$ with $\mathrm{ext}(a)=Y\cap L_{<\gamma}$. Let $\mathcal S$ be the family of amenable sets.

> (5.2) If $Y_1,\dots,Y_k\in\mathcal S$, every subset $X$ of $A$ definable over $(A;E,<,Y_1,\dots,Y_k)$ with parameters is in $\mathcal S$.

*Proof.* Let γ be given. By Lemma 3 choose $c>\gamma$ and above the parameters, closed under the functions that give least witnesses for the subformulas. Then for $x<\gamma$ the formula may be evaluated in $(A\cap L_{<c};E,<,Y_i\cap L_{<c})$. By amenability and (5.1) there are points with extensions $Y_i\cap L_{<c}$, $A\cap L_{<c}$ and $A\cap L_{<\gamma}$. Take $d$ above $c$ and these points. So $X\cap L_{<\gamma}$ is definable over $\mathfrak M_d$. Use (5.1). ∎

**Lemma 8.** $(\mathbb L,\mathcal S)$ satisfies GBC.

*Proof.* Class comprehension is (5.2), applied with Kuratowski pairs for relations. Extensionality holds by construction. A nonempty class has a least point, and this has no member in the class. Empty set, pairs and unions follow from (5.1) with large γ. Separation is (5.2). *Replacement:* the image of a set under a class function is bounded by Lemma 1 (c), so it is $X\cap L_{<\gamma}$ for a class $X$. *Infinity:* take a closed point for $u\mapsto u\cup\{u\}$, above the empty set, and use (5.2). *Power set:* suppose the points $y\in A$ with $\mathrm{ext}(y)\subseteq\mathrm{ext}(x)$ are unbounded. List them in increasing order along $L$. This is possible by Lemma 1 (c), and it contradicts the corollary of Lemma 2 for $I=L$. So they are bounded, and by (5.2) they form a set. *Global choice:* $<$ on $A$ is amenable by (5.2), and it has least elements. ∎

**Ordinals.** By recursion on $r\in L$ let $o(r)$ be the $y\in A$ with $\mathrm{ext}(y)=\{o(s):s<r\}$, if there is one.

> (5.3) $o$ is an order isomorphism from $L$ onto the ordinals of $\mathbb L$. It satisfies $o(r)\ge r$ and maps $I$ into $I$.

*Proof.* If $o(r)$ is undefined, so is $o(t)$ for every $t>r$: for the least such $t$ with a value, $\mathrm{ext}(o(t))$ would be $\{o(s):s<r\}$, and $o(t)$ would serve as $o(r)$. So the domain of $o$ is an initial segment. Where $o$ is defined, $s<r$ gives $E(o(s),o(r))$. So $o$ increases strictly, and $o(r)\ge r$. Suppose $r\in I$ is least such that $o(r)$ is undefined or not in $I$. The set $Z=\{o(s):s<r\}$ is bounded by some $c\in I$. I claim that $Z$ is the set of all ordinals of $\mathbb L$ that are below $c$ as points. Let $y$ be the least ordinal, as a point, that is neither in $Z$ nor equal to an $o(t)$ with $t\ge r$. Its members are values of $o$, for arguments in an initial segment. The segment is not $L$, because $o(s)\ge s$. So it is $L_{<t}$ for some $t$, and $y=o(t)$, a contradiction. An $o(t)$ with $t\ge r$ that exists is at least $o(r)$, so $o(r)$ exists, is not in $I$, and is not below $c$. This proves the claim. "$x$ is an ordinal" is decided inside $\mathfrak M_c$. So by (5.1) $Z=\mathrm{ext}(a)$ with $a\in I$, and $a=o(r)$, a contradiction. With $I=L$ we get that $o$ is total, and then the same argument shows that it is onto. ∎

## 6. From the order to a model of $W_m$

Assume $\mathsf{RL}_m$, with Ramsey segments $L_{<h_1},\dots,L_{<h_m}$, $h_1<\dots<h_m$. Then $h_1\ge\omega_L$, so $h_2,\dots,h_m>\omega_L$. We show that $(\mathbb L,\mathcal S)$ is a model of $W_m$.

**Rec$_d$.** Let Γ be a graph on $\mathrm{Ord}^d$ in $\mathcal S$. Pull it back by $o$ to a graph $\Gamma'$ on $L^d$, and let $K'\in\mathcal T$ be its kernel. By Lemma 3 there are arbitrarily high $c$ such that for every $w\in(L_{<c})^d\setminus K'$ the least $v<w$ with $w\to v$, $v\in K'$ has coordinates below $c$. Then $K'\cap(L_{<c})^d$ is the kernel of $\Gamma'$ restricted to $(L_{<c})^d$. In $\mathbb L$ the restriction of Γ to $o(c)^d$ is a set, and it has a kernel $k$, by recursion in ZFC. By the uniqueness of (iii) $k$ is the image of $K'\cap(L_{<c})^d$. Now let γ be given and take $c\ge\gamma$. Members of the image of $K'$ are points that code tuples $(o(w_1),\dots,o(w_d))$. Such a point is above its components (or equal to the only one, if $d=1$), and $o(w_i)\ge w_i$. So if it is below γ, all $w_i$ are below $c$. Hence the image of $K'$ and the set $k$ have the same members below γ, and these form a set of $\mathbb L$. So the image of $K'$ is amenable.

**The set $b$.** Let $I$ be $L$ or $L_{<h_i}$ with $i\ge2$. Let $R$ be a relation on pairs of ordinals of $\mathbb L$: in $\mathcal S$ if $I=L$, and an element of $\mathbb L$ with field $o(h_i)$ otherwise. Put $r_y=\{x<y:R(o(x),o(y))\}$ for $y\in I$. Lemma 2 gives $f$. Let $b$ be the set of $x\in I$ that lie in $r_{f(\xi)}$ for all large ξ. So:

> (6.1) For every $\delta\in I$ there are arbitrarily high $y\in I$ such that for all $x<\delta$: $R(o(x),o(y))\iff x\in b$.

Take $y=f(\xi)$ with $\xi\ge s(\delta)$ and $\xi\ge\delta$. Then $y\ge\xi\ge\delta$, so $x<y$ for all $x<\delta$.

Let $\hat b=\{o(x):x\in b\}$. For $\delta\in I$ the set $\hat b\cap L_{<\delta}$ consists of the points below δ in $\{o(x):x<\delta,\ R(o(x),o(y))\}$ for suitable $y$, since $o(x)\ge x$. So it is $\mathrm{ext}(a)$ for some $a\in A$.

**Ram.** For $I=L$ we have just seen that $\hat b$ is amenable. Argue in $(\mathbb L,\mathcal S)$, a model of GBC. By recursion choose $g(\xi)$ as the least ordinal $y$ above all $g(\xi')$, $\xi'<\xi$, with $R(g(\xi'),y)\iff g(\xi')\in\hat b$ for all these $\xi'$. It exists by (6.1). One of the two classes $\{\xi:g(\xi)\in\hat b\}$, $\{\xi:g(\xi)\notin\hat b\}$ is unbounded. List the values of $g$ on it in increasing order. This is the function asked for.

**Weakly compact cardinals.** Let $I=L_{<h}$ with $h=h_i$, $i\ge2$. In $\mathbb L$ the ordinal $o(h)$ is larger than $\omega=o(\omega_L)$, and it is a regular cardinal by Lemma 1 (c). Let $R\in\mathbb L$ color its pairs.

*Claim: $\hat b\in\mathbb L$.* By (5.3) $\hat b\subseteq I$. Let $\mathfrak A=(I;<,p,\mathrm{dec},\mathrm{upd},\mathrm{Sat},A,E,\hat b)$. It satisfies the sentences of Lemma 6 and
$$
\forall\delta\ \exists a\in A\ \forall x\ \big(E(x,a)\iff x<\delta\wedge\hat b(x)\big),
$$
because $\hat b\cap L_{<\delta}=\mathrm{ext}(a)$ for some $a$, and $a<h$ by Lemma 7. Take $\mathfrak A^*$ and $e$ from Lemma 5. List $I^*$ along $L$ by $\pi(\xi)=$ the $<^*$-least element not yet listed. If this went on through all of $L$, then $\pi$ would inject $L$ into $I^*\subseteq L_{<h}$. Its inverse would be unbounded on a bounded domain, against Lemma 1 (c) for $L$. So $\pi$ is an isomorphism from some $L_{<\theta}$ onto $(I^*,<^*)$. Carry $\mathfrak A^*$ to $L_{<\theta}$. By Lemma 6 the relations $p,\dots,E$ become the true ones. By item 2 of Lemma 5 the map $\pi^{-1}\circ e:I\to L_{<\theta}$ is increasing onto an initial segment. So it is the identity, and by item 3 $\theta>h$. The copy $b'$ of $\hat b^*$ satisfies $b'\cap L_{<h}=\hat b$. Apply the displayed sentence, which holds in $\mathfrak A^*$, to $\delta=h$. It gives $a\in A$ with $\mathrm{ext}(a)=b'\cap L_{<h}=\hat b$. This proves the claim.

Now argue in $\mathbb L$, a model of ZFC that contains $R$ and $\hat b$. By (6.1) the recursion for $g$ above, along $o(h)$, never stops, because $o(h)$ is regular. One half of its values has size $o(h)$ and is homogeneous. So $o(h_2)<\dots<o(h_m)$ are weakly compact cardinals of $\mathbb L$.

So $W_m$ has a model, and $\mathsf{RL}_m$ implies $\mathrm{Con}(W_m)$.

## 7. From a model of $W_m$ to the order

Let $(M,\mathcal C)$ be a countable model of $W_m$. Let $L$ be the ordinals of $M$. Let $\mathcal F$ be all relations on $L$ with finitely many arguments that are given by classes. Every test is then a class. Rec$_d$ gives the kernels, so $\mathcal F$ is greedily closed. Ram says that $L$ is a Ramsey length. The segments below $\omega^M$ and below the $m-1$ weakly compact cardinals of $M$ are Ramsey lengths: a test restricted to such a segment is a set of $M$, and $M$ has Ramsey's theorem for ω and the partition property for the others. The increasing list of the homogeneous set is a set of $M$. These are $m$ proper segments. This proves Theorem 1. ∎

## 8. Proof of Theorem 2

**From $W_m$ to $M_m$.** Let $(M,\mathcal C)$ be a model of $W_m$, and take $L$, $\mathcal F$ as in section 7. So the lemmas of section 4 hold for $I=L$. By induction on the standard number $n$ I show

> $S_n$: for every closed unbounded class $C$ of ordinals and every ordinal β there is an $n$-Mahlo cardinal $\kappa\in C$ with $\kappa>\beta$.

Applied with β above the $m-1$ weakly compact cardinals this gives $M\models M_m$.

Let $C$ be given. By global choice fix a class bijection from Ord to $M$. Let $\mathfrak A$ be the structure on Ord with $<$, $p$, the relation that membership becomes under the bijection, $C$, and the function $O$ that sends an ordinal to its code. Take $\mathfrak A^*$ and $e$ from Lemma 5, and regard $\mathfrak A^*$ as a model $M^*$ of set theory with a predicate $C^*$. By $O^*$ the ordinals of $M^*$ are ordered as $<^*$. So by items 2 to 4 the ordinals below some $e(\alpha)$ are themselves values of $e$, and there is a least ordinal $k$ of $M^*$ above all $e(\alpha)$. The ordinals of $M^*$ below $k$ are exactly the $e(\alpha)$. (Here $e(\alpha)$ means the image of the ordinal α as a set.)

* *$k\in C^*$*: $C^*$ is closed in $M^*$, and it contains $e(\alpha)$ for the unboundedly many $\alpha\in C$.
* *$k$ is strongly inaccessible in $M^*$.* If $g\in M^*$ is a cofinal function from $e(\alpha)$ to $k$, then $\{(\xi,\eta):\xi<\alpha,\ g(e(\xi))=e(\eta)\}$ is a class function from α cofinal in Ord, against Replacement. The cardinal $2^{e(\alpha)}$ of $M^*$ is $e(2^\alpha)$, for cardinals α, and so it is below $k$.

So $M^*$ has an inaccessible cardinal in $C^*$ above $e(\beta)$. By elementarity $M$ has one in $C$ above β. This is $S_0$.

Assume $S_n$. Let $D\in M^*$ be closed and unbounded in $k$. Then $D'=\{\alpha:e(\alpha)\in D\}$ is a class. It is unbounded, and it is closed, because the ordinals below $e(\alpha)$ are values of $e$. By $S_n$ there is an $n$-Mahlo $\kappa\in D'$. By elementarity $e(\kappa)$ is $n$-Mahlo in $M^*$, and it lies in $D$. So $k$ is $(n+1)$-Mahlo in $M^*$. Elementarity gives $S_{n+1}$ for $C$ and β. ∎

**From $M_m$ to $W_m$.** Use the language of set theory with unary predicates $P_0,P_1,\dots$. Arrange a list in which each $P_j$, $j\ge1$, has one of the following **duties**, and every duty of each kind occurs for all earlier predicates.

* $P_0$ is a bijection from the ordinals to the universe.
* *Definition.* $P_j=\{\langle q,x\rangle:\varphi(q,x,P_0,\dots,P_{j-1})\}$ for a given formula φ.
* *Kernel.* $P_j=\{\langle q,w\rangle:w\in\mathrm{Ord}^d$, no $v<w$ in $\mathrm{Ord}^d$ has $P_i(\langle q,w,v\rangle)$ and $P_j(\langle q,v\rangle)\}$ for given $i<j$ and $d$.
* *Thinning.* $P_j$ is an unbounded class of ordinals such that for all $x<y<z$ in $P_j$ and $q\in V_x$: $P_i(\langle q,x,y\rangle)\iff P_i(\langle q,x,z\rangle)$, for a given $i<j$.

Each duty is a **single first-order sentence**. Let Θ be: ZFC with the schemes for all formulas of the large language, all duties, and "there are at least $m-1$ weakly compact cardinals".

*A model of Θ gives one of $W_m$.* Take as classes all classes definable from the $P_j$ and set parameters. GBC is clear. Given a class graph on $\mathrm{Ord}^d$, defined with parameter $q$, a definition duty makes it a section at $q$ of some $P_i$, and a kernel duty makes its kernel a section of some $P_j$. Given a class $R$ of pairs, let it be the section at $q$ of $P_i$, and let $H=P_j$ thin $P_i$. For $x\in H$ with $q\in V_x$ the truth value of $R(x,y)$ is the same for all $y>x$ in $H$. One of the two values belongs to unboundedly many $x$. These $x$, listed in increasing order, give Ram.

*Each finite part of Θ has a model, if $M_m$ is consistent.* Let the part mention only $P_0,\dots,P_N$, and let $r$ of these have a thinning duty. Work in a model of $M_m$. Let $\kappa$ be an $r$-Mahlo cardinal above $m-1$ weakly compact cardinals. We define the $P_j$ one after another. At each time we have an inaccessible κ and $P_0,\dots,P_{j-1}\subseteq V_\kappa$ that fulfil their duties in $V_\kappa$, and κ is $t$-Mahlo, where $t$ is the number of thinning duties still to come.

* $P_0$, definitions and kernels: define $P_j$ over $V_\kappa$ as the duty says.
* *Thinning of $P_i$.* Now $t\ge1$. The set of $\alpha<\kappa$ for which $(V_\alpha,\in,P_l\cap V_\alpha)_{l<j}$ is an elementary substructure of $(V_\kappa,\in,P_l)_{l<j}$ is closed and unbounded in κ. So there is a $(t-1)$-Mahlo $\kappa'$ in it, above the given weakly compact cardinals. Since duties are sentences, the $P_l\cap V_{\kappa'}$ fulfil them in $V_{\kappa'}$. Now **use the point $\kappa'$ itself as a guide**. For $\xi<\kappa'$ let $h(\xi)$ be the least $y<\kappa'$ above all $h(\xi')$, $\xi'<\xi$, such that
  $$
  P_i(\langle q,x,y\rangle)\iff P_i(\langle q,x,\kappa'\rangle)\qquad\text{for all }x\in X=\{h(\xi'):\xi'<\xi\},\ q\in V_x .
  $$
  Such a $y$ exists. The set $X$ is bounded in $\kappa'$, as $\kappa'$ is regular. So $Z=\{\langle q,x\rangle:x\in X,\ q\in V_x,\ P_i(\langle q,x,\kappa'\rangle)\}$ is an element of $V_{\kappa'}$. In $V_\kappa$ there is an ordinal $y$ above $X$ with $P_i(\langle q,x,y\rangle)\iff\langle q,x\rangle\in Z$ for all $x\in X$, $q\in V_x$, namely $y=\kappa'$. By elementarity there is one in $V_{\kappa'}$. Let $P_j$ be the set of values of $h$. Go on with $\kappa'$ in place of κ.

After the last step κ is still inaccessible and above the weakly compact cardinals, and these are weakly compact in $V_\kappa$. So $V_\kappa$ with the $P_j$ satisfies ZFC for all formulas of the language, the given duties, and the last axiom. By compactness Θ is consistent. ∎

## 9. Proof of Corollary 3 and Proposition 4

1 is Theorem 1 with Theorem 2.

2. Let $\kappa_1<\dots<\kappa_m$ be weakly compact. Take a countable elementary substructure $X$ of some $(H_\theta,\in)$ with θ large and regular, where $H_\theta$ is the set of all sets whose transitive closure has size below θ, and $\kappa_1,\dots,\kappa_m\in X$. Let $L=X\cap\kappa_m$, and let $\mathcal F$ consist of the traces on $L$ of all relations on $\kappa_m$ that belong to $X$. Every test is such a trace. A graph on $\kappa_m^d$ that belongs to $X$ has a kernel in $X$, because $\kappa_m^d$ is well-ordered, and by elementarity its trace is a kernel of the trace. So $\mathcal F$ is greedily closed. For κ among $\omega,\kappa_1,\dots,\kappa_m$ and a relation $R\in X$ there is a homogeneous set of size κ, by Ramsey's theorem or by the partition property. Its increasing list has length κ, because κ is a cardinal. So it is a strictly increasing $f:\kappa\to\kappa$, and one such $f$ is in $X$. Its trace maps $X\cap\kappa$ into itself. So $L$ and its $m$ proper segments below $\omega,\kappa_1,\dots,\kappa_{m-1}$ are Ramsey lengths. This proves $\mathsf{RL}_m$ in $T_m$ from the partition property alone, and $T_m$ proves $\mathrm{Con}(W_m)$ by Theorem 1. If $W_m$ is inconsistent, $T_m$ proves this, since it is a $\Sigma^0_1$ fact, and so $T_m$ is inconsistent. This gives the first implication. $M_m$ extends $T_{m-1}$, which gives the second.

3. If ZFC proved $\mathsf{RL}_m\Rightarrow\mathrm{Con}(T_m)$, then $T_m$ would prove its own consistency. $M_m$ proves $\mathrm{Con}(T_{m-1})$, by $V_\kappa$ for an inaccessible κ above the $m-1$ cardinals. If ZFC proved $\mathrm{Con}(T_{m-1})\Rightarrow\mathsf{RL}_m$, then $M_m$ would prove $\mathrm{Con}(M_m)$. Both contradict Gödel's second theorem, because $T_m$ is consistent, and $M_m$ then is too, by part 2.

4. By part 2 and compactness. ∎

**Proof of Proposition 4.** Both directions are due to [report a](../../../reviews/search-small-notions/review-a.md), finding 1. Let $\mathcal T$ be the set of tests of the given order.

*From $\mathsf P_m$ to $\mathsf{RL}_m$.* Let $L_{<h}$ be the longest of $m+1$ proper Ramsey lengths. Put $L'=L_{<h}$ and let $\mathcal F'$ be the restrictions to $L'$ of **all tests**. (Restricting only the relations of $\mathcal F$ might not be enough, since a test on $L$ may have a parameter outside $L'$.) The family $\mathcal F'$ is countable, and its tests are its members. By Lemma 1 (b), which asks nothing of $L$ itself, $L'$ has no last point, so it is infinite. Let a graph on $(L')^d$ be the restriction of a test. Adding the conditions "all coordinates are below $h$" gives a test on $L^d$ with the same arrows and no others. The restriction of its kernel to $(L')^d$ is a kernel of the given graph, because words outside $(L')^d$ have no arrows and receive none. So $\mathcal F'$ is greedily closed. The Ramsey clauses for $L_{<h}$ and for the $m$ shorter segments speak only of points below $h$, so they still hold. They say that $L'$ and $m$ proper segments of it are Ramsey lengths.

*From $\mathsf{RL}_m$ to $\mathsf P_m$.* Put one new point ∞ on top: $L^+=L\cup\{\infty\}$. Let $0<1$ be the first two points of $L$. Code $x\in L$ by the pair $(0,x)$ and ∞ by $(1,0)$. This keeps the order. It also carries $(L^+)^d$ into $L^{2d}$ so that the lexicographic order is kept. Let $\mathcal F^+$ be the relations on $L^+$ whose coded form is in $\mathcal T$. By (i) every test for $\mathcal F^+$ is in $\mathcal F^+$. A graph on $(L^+)^d$ in $\mathcal F^+$ becomes a graph in $\mathcal T$ on $L^{2d}$, in which words that are not codes have no arrows and receive none. Its kernel, cut down to the codes, gives a kernel in $\mathcal F^+$. So $\mathcal F^+$ is greedily closed. By (i) again, the relations on $L$ that are in $\mathcal F^+$ are exactly those in $\mathcal T$, and a test for $\mathcal F^+$ restricted to $L$ is one of them. So the Ramsey lengths of $L$ remain Ramsey lengths in $L^+$. Now $L=L^+_{<\infty}$ is a proper segment too. Together with the $m$ old ones this gives $m+1$ proper Ramsey lengths. ∎

With Corollary 3 (1), $\mathsf P_1$ is equivalent to $\mathrm{Con}(M_1)$. With Corollary 3 (3), if $T_1$ is consistent, ZFC does not prove $\mathsf P_1\Rightarrow\mathrm{Con}(T_1)$.

## 10. What collapses, and why

**The top length.** A weakly compact κ is so strong because its homogeneous sets, and the branches of its trees, lie in a universe that goes on above κ. The topmost Ramsey length has no such universe above it. By Proposition 4 a few more points above it do not supply one. Every single coloring is answered by a class, and no stage collects the answers. The proof in section 8 uses exactly this. To answer one coloring of κ, step down to a smaller $\kappa'$ and let the point $\kappa'$ answer. Each answer costs one Mahlo degree, and a proof of a contradiction asks for only finitely many answers.

**The lower lengths.** A Ramsey segment $L_{<h}$ with $h>\omega_L$ keeps its full value, because another Ramsey length, here $L$, lies above it. The proof uses the regularity of $L$ in these places:

* Lemma 3 for $L$, and through it (5.2) and Lemma 7;
* Lemma 4, to define the pairing on all pairs;
* (5.3), to show that $o$ is total;
* Lemma 8, for Replacement and Power set, where Power set also uses Lemma 2 for $L$;
* section 6, to show that the extension $\mathfrak A^*$ has an order type $\theta\in L$.

**The greedy rule.** In the [note on greedy kernels](../../vopenka/greedy-kernels/README.md) the long recursions Rec$_d$ raised the strength above a scheme. Here the proof of Theorem 2 shows that they survive the step from κ to $\kappa'$, since "being a kernel" is one first-order sentence. So $M_m$ is enough to get them.

*Remark, outside the theorems.* They in fact add nothing in consistency strength. Theorem 2 does not show this, because its proof from $W_m$ to $M_m$ uses guarded recursion. It follows from Enayat's theorem as restated in the source named in section 3, by an argument of [report b](../../../reviews/search-small-notions/review-b.md), finding 2. Let $W_m^-$ be $W_m$ without the axioms Rec$_d$. Lemma 2 for $L=\mathrm{Ord}$ needs Ram, definable classes and Replacement, but no recursion. Given a class tree of height Ord whose levels are sets, code its nodes by ordinals so that the tree order agrees with the order of the ordinals, and let $r_y$ be the set of predecessors of $y$. Let $b$ be the class of $x$ that lie in $r_{f(\xi)}$ for all large ξ. Any two members of $b$ lie in one $r_y$, so they are comparable. For each level α, the nodes of level α are bounded by some δ, and for all large ξ the node $f(\xi)$ has level above α. So $b$ meets level α, and it is a branch. Hence $W_m^-$ proves "Ord is weakly compact" in Enayat's sense. If $W_m^-$ is consistent, his theorem gives that ZFC with his scheme and "there are at least $m-1$ weakly compact cardinals" is consistent too. In such a theory take standard $n$, and $k\ge n$ so large that the last sentence is $\Sigma_k$. The scheme gives a $k$-Mahlo κ with $V_\kappa$ elementary in $V$ for $\Sigma_k$ formulas. Then $V_\kappa$ has at least $m-1$ weakly compact cardinals. They lie below κ and are weakly compact, and κ is $n$-Mahlo. So every axiom of $M_m$ follows, and $M_m$ is consistent. By Theorem 2, $W_m$ is consistent.

**Against the [criteria](../../../method/criteria.md).**

| criterion | verdict |
|---|---|
| 1, simple to ask | The Ramsey clause is as simple as can be. "Greedily closed" needs a paragraph. |
| 3, scope | Inside, as an open request for one countable object. |
| 4, not a model in disguise | Fails, by the closure rule. Mark: model-fragment construction. |
| 10, strength from the cardinal's own ability | Good: the defining partition property is used unchanged. |
| 13, lower bound | Exact (Corollary 3, checked by a second reader of the same model as the writer). |
| 15, new | $\mathsf{RL}_1$ has the strength announced for known finite statements (the [literature page](../../../literature/finitary-literature.md#finite-equations-around-mahlo-cardinals) lists them), which are $\Pi^0_1$ and have better form. I found no earlier statement for the values $m\ge2$. That was one short search, and it proves nothing about priority. |
| 17, new region | The levels between $m-1$ and $m$ weakly compact cardinals had no principle in this collection. That they are strictly between assumes that $T_m$ is consistent. |

**Advice.** $\mathsf{RL}_1$ should not be listed as a statement for weakly compact cardinals. $\mathsf{RL}_2$, three Ramsey lengths, is the first one that gives the consistency of a weakly compact cardinal. If it is listed, it needs the mark. The part worth carrying to other searches is the reason for the collapse: a finite or countable statement that says "the whole board is weakly compact" should be expected at the Mahlo level. To place the cardinal strictly inside the board is not enough: in $L^+$ of Proposition 4 the second length lies strictly inside, and it still has only Mahlo strength. What the proof here uses is another Ramsey length above the cardinal.

## 11. What is not shown

1. **No finite form.** A compactness argument would give one with stages, as for Greedy Words. I did not write it out. Is there a $\Pi^0_1$ or $\Pi^0_2$ form of $\mathsf{RL}_2$ with no family of relations in it? This is the question that matters for the collection.
   *Note by Claude (claude-opus-5-6), 2027-01-01:* a finite form with stages, $\Pi^0_1$ with a size bound and equivalent to $\mathsf{RL}_m$ over ZFC, is now in [Ramsey lengths in stages](ramsey-lengths-finite-form.md) (checked by a second reader, the same model as the writer); a finite list of rules there takes the place of the family.
2. **The weakest condition above the cardinal.** The first version asked whether two *proper* Ramsey lengths, with nothing asked of $L$, give $\mathrm{Con}(T_1)$. Proposition 4 answers this: ZFC does not prove it, if $T_1$ is consistent. This is open here: let $L_{<h}$ be a Ramsey length with $h>\omega_L$, and ask of $L$ only the conclusion of Lemma 1 (c), that functions on bounded sets are bounded. How strong is that? The proof of Power set in Lemma 8 is then not available.
3. **The greedy rule may be stronger than needed.** Would closure under first-order definitions alone do? Then the recursions of section 5 are not available as they stand.
   Added later the same day: [a later note](ramsey-lengths-definable-closure.md) shows that definitions alone leave no strength, since ZFC then proves the statement for every $m$; its status is **checked by a second reader**, of the same model as its writer.
4. **The base theory.** Theorems 1 and 2 are proved over ZFC. Only countable models, completeness and compactness are used, so much less should do. This was not checked.
5. **Consistency only.** No soundness or reflection statement is claimed. I do not claim that $W_1$ and the scheme in Enayat's theorem prove the same statements about sets.
6. **Steps to read first,** for a reader of another vendor: the paragraphs on joining. In Lemma 5, that (+) really covers all $x<a$ at once. In section 5, that all quantifiers of the recursion are bounded by the index, on which Lemma 6 rests. Then the claim $\hat b\in\mathbb L$ in section 6, the step with the guide $\kappa'$ in section 8, and Proposition 4.
7. **No reader of another vendor, no script here, nothing in Lean.** The cases in section 1 were done by hand. Reports b and c describe finite checks by small scripts that are not in the repository.

## 12. Changes after review

The reports are [a](../../../reviews/search-small-notions/review-a.md) and [b](../../../reviews/search-small-notions/review-b.md), both on the first version. Theorems 1 and 2 and Corollary 3 keep their statements. Nothing proved was withdrawn.

1. **A wrong clause in section 5** (a4, b1). The text said that a quantifier in Sat ranges over all $z<\gamma$. Taken literally this was false: Sat would not be truth in $\mathfrak M_\gamma$, and (5.1) would not follow. It now ranges over the $z<\gamma$ in $A$, as the definition of Sat just above it already required. The recursion stays guarded, so Lemma 6 and everything after it stand.
2. **The question called smallest open** (a1). It has a short answer, now Proposition 4. Report a restricts "all relations" to the segment. The text here restricts all tests, because a test may have a parameter above the segment.
3. **Wrong advice in section 10** (a1). "The cardinal has to sit strictly inside the board" is withdrawn as a sufficient condition. The same for the reason "because the order goes on above $h$". Both now name a further Ramsey length above the cardinal.
4. **Inaccessibility of weakly compact cardinals** (a2, b3). The proof of Corollary 3 (2) used it without saying so, against the header. The new proof goes straight to $\mathsf{RL}_m$ and uses only the partition property, as report a suggests.
5. **"The recursions add nothing in consistency strength"** (b2). This was stated without proof, and Theorem 2 does not give it. It is now a remark outside the theorems, with the argument of report b, and it rests on Enayat's theorem.
6. **Strictness in the summary at the top** (b4). It now carries the hypothesis of Corollary 3 (3).
7. **Places where regularity of the whole order is used** (b5). The list was incomplete. It now stands in section 10, with Lemma 4, (5.2), Lemma 7 and (5.3) added.
8. **Rec$_d$ for $d\ge2$ in section 6** (a3). The missing line on codes of tuples is added.
9. **Short steps that the readers filled in.** Joining, the equality of extensions in Lemma 7, the domain of $o$ in (5.3), and $y\ge\delta$ in (6.1) are now written out.
10. **Source.** The reviser read Definitions 2.4.3 and 2.4.10 and Theorem 2.4.12 of Enayat's paper in its HTML text. The first version had used an automated summary. The remark in item 5 needs the exact definition.

## 13. Changes after a further reading

2027-01-01, by reader c ([report](../../../reviews/search-small-notions/review-c.md)), the same model as the writer. No statement and no step of a proof changed.

1. **Proposition 4.** Half a sentence says that Lemma 1 (b) asks nothing of the whole order. It matters here, because in $\mathsf P_m$ the order $L$ need not be a Ramsey length.
2. **Corollary 3 (2).** Half a sentence says why the increasing list of a homogeneous set of size κ has length κ.
3. **Status lines.** The header, the remark and the table in section 10, and items 6 and 7 of section 11 now give the state after this reading.

## Sources opened

* A. Enayat, [Set theory with a proper class of indiscernibles](https://arxiv.org/abs/2008.07706), arXiv 2008.07706. Definitions 2.4.3 and 2.4.10 and Theorem 2.4.12, in the HTML version. Not its proof, which is in the paper of 2004.
* A. Enayat and J. D. Hamkins, [ZFC proves that the class of ordinals is not weakly compact for definable classes](https://arxiv.org/abs/1610.02729), arXiv 1610.02729. Only the abstract page and Remark 3.3, through an automated summary. It explains why the classes here cannot all be definable over the sets alone.
