# Greedy kernels on a countable order, and the exact strength of Greedy Words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01. Made from number 16 of [candidates under the wider scope](../../program/wider-scope-candidates.md), from [greedy kernels on a countable order](../greedy-words-swaps/quantifiers.md) and from [the Vopěnka bounds through that order](../greedy-words-swaps/strength.md), both by OpenAI Codex. Revised the same day by another job of the same model after two reports: see [Changes after review](#10-changes-after-review). Small additions by the third reader, the same model, are in [section 11](#11-changes-after-a-further-reading). Not peer reviewed.

Status: checked by a second reader: Theorem 1, Lemmas 4, 5 and 6, and Corollary 2; also Corollary 3, assuming the equivalence named under "Depends on", which has its own reports. The reader is reader c (Claude, claude-opus-5-6), who read the whole revised text with the new Lemma 6 and found that it holds as written. Draft: section 9, item 1, which is a sketch. Open: section 9, item 2. Reports a and b were written on the first version and say "holds with repairs named" and "holds as written". The writer, the reviser and all three readers are the same model (claude-opus-5-6), so these readings are not independent. No reader of another vendor has seen the note.

Reports: [summary](../../../reviews/wider-greedy-kernels-exact-strength/summary.md), [a](../../../reviews/wider-greedy-kernels-exact-strength/review-a.md), [b](../../../reviews/wider-greedy-kernels-exact-strength/review-b.md), both on the first version, and [c](../../../reviews/wider-greedy-kernels-exact-strength/review-c.md), on the revised version. A later attempt to break the claim, which did not succeed: [report d](../../../reviews/wider-greedy-kernels-exact-strength/review-d.md).

Depends on: for Theorem 1, a part of one published theorem ([Hamkins, Theorem 6](https://arxiv.org/pdf/1606.03778#page=5)), which Lemma 6 below proves again because one step of the printed proof is not available here. That proof uses [Lemma 1](https://arxiv.org/pdf/1606.03778#page=2) of the same paper. For Corollary 3 also the equivalence of the countable form with Greedy Words, [quantifiers.md](../greedy-words-swaps/quantifiers.md), which is checked by a second reader ([report](../../../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md)).

**In short.** The candidate asks for one countable linear order with a countable family of relations. The family must be closed under one greedy rule, and increasing maps named in the family must carry points past every bound. With m good segments, earlier drafts placed it between m−1 and m Vopěnka cardinals. Here its consistency strength is computed exactly. It is the strength of a theory of sets and classes in which the class of all ordinals behaves like the m-th Vopěnka cardinal, and in which recursions of length Ord, Ord², Ord³ and so on can be carried out. If ZFC with m Vopěnka cardinals is consistent, this lies strictly above "ZFC, the Vopěnka scheme and m−1 Vopěnka cardinals" and strictly below "ZFC and m Vopěnka cardinals". The same holds for [Greedy Words](../../../principles/gw.md). As a separate principle the candidate is not recommended: its witness is, almost literally, the class of ordinals of a model together with its classes.

## 1. Statement

Let $(L,<)$ be a countably infinite linear order. Order each power $L^d$ **lexicographically**: compare the first coordinate in which two words differ.

**Kernel.** A directed graph on $L^d$ is a set of pairs $w\to v$. Loops are allowed. A set $K\subseteq L^d$ is a **greedy kernel** of the graph if for all $w\in L^d$
$$
w\in K\iff\text{there is no } v<w \text{ with } w\to v\text{ and }v\in K .
$$
So one scans the words in increasing order and keeps a word unless it points to an earlier kept word. If $L$ is not well-ordered, a kernel need not exist and need not be unique.

**Tests.** Let $\mathcal F$ be a countable family of relations on $L$, each with finitely many arguments, that contains $<$ and one ternary relation $H$. A **test** is a finite conjunction of relations from $\mathcal F$ whose arguments are variables or fixed elements of $L$. Variables may be repeated, and a test may have variables that it does not mention.

**Closed.** $\mathcal F$ is **greedily closed** if every directed graph on a power $L^d$, $d\ge1$, whose edge relation is a test has a greedy kernel that belongs to $\mathcal F$.

**Jumps and good segments.** Let $I$ be a nonempty initial segment of $L$, let $c\le t$ be in $I$, and let $R$ be a test. A **jump over $(c,t)$ in $I$ for $R$** is an element $a\in L$ such that $\{(x,y):x\le t,\ H(a,x,y)\}$ is the graph of a strictly increasing function $f:\{x:x\le t\}\to I$ with

* $f(x)=x$ for $x<c$, and $f(c)>t$;
* $R(x_1,\dots,x_n)\iff R(f(x_1),\dots,f(x_n))$ for all $x_1,\dots,x_n\le t$.

The segment $I$ is **good** if for every test $R$ and every $b\in I$ there is $c\in I$ with $c\ge b$ such that for every $t\in I$ with $t\ge c$ there is a jump over $(c,t)$ in $I$ for $R$.

**The principle $\mathsf{GK}_m$** ($m\ge1$). There are $L$, $\mathcal F$ and $H$ as above with $\mathcal F$ greedily closed, such that $L$ and at least $m-1$ different segments of the form $L_{<h}=\{x:x<h\}$, $h\in L$, are good.

For $m=1$ only $L$ itself has to be good, and two clauses remain: closed, and good.

### Small cases by hand

* **A kernel.** On the chain $0<1<2<3$ let $x\to y$ when $x,y$ differ by 1. The scan keeps 0, drops 1, keeps 2, drops 3.
* **The greedy rule can ask "is there".** Let $R(x,y)$ be a test and $\alpha<\beta$. Draw $(i,x)\to(j,v)$ when $\alpha<i$ and $R(x,v)$. Every $(\alpha,v)$ is kept, because it has no arrows. So $(\beta,x)$ is kept exactly when no $y$ has $R(x,y)$.
* **Finite orders and orders with a last point fail.** Take $t=c$ in the definition of good. Then $f(c)>c$. So a good segment has no last point.
* **The natural numbers fail.** Let $R(x,y)$ say that $y$ is the next point after $x$; this is a test by step (i) of section 4. If $c$ is the next point after $x$, a jump with $t=c$ fixes $x$ and moves $c$, so $f(c)$ would be a second next point of $x$. So every $c$ that serves for $R$ is the least point or has no immediate predecessor. In the natural numbers only $c=0$ is left, and it is not arbitrarily high.
* **Closure alone is cheap.** ZFC proves that closed families exist: take all relations on $\omega_1$, which is well-ordered, and pass to a countable elementary substructure. The strength needs the jumps.

## 2. Complexity and kind

**Class as written: $\Sigma^1_1$.** The order, the family and $H$ are coded by one set of natural numbers. That a listed relation is a kernel of a listed graph, and that a point serves for a test, are arithmetical conditions.

**Lower class.** By Theorem 1, $\mathsf{GK}_m$ is equivalent over ZFC to a consistency statement, so to a $\Pi^0_1$ sentence. The equivalence with Greedy Words gives a second $\Pi^0_1$ form, with the size bound of [that note](../../unf/copying-jumps/Vopenka-greedy-words.md#3-claims-and-size-bound).

**Kind.** The list of candidates calls it "combinatorial, close to logic". My judgement after this work is **model-fragment construction**. The reasons are in section 8.

## 3. The theorem

**Classes.** GBC is Gödel–Bernays set theory with global choice. It speaks of sets and classes, and a class may be defined by a formula that quantifies over sets only. In this theory use the following statements.

* **Rec$_d$**: every class graph on $\mathrm{Ord}^d$, ordered lexicographically, has a greedy kernel that is a class.
* **VP**, the Vopěnka principle: every proper class of structures in one common language, the language being a set, has two different members such that one embeds elementarily into the other.
* A **Vopěnka cardinal** is an inaccessible $\delta$ such that among any $\delta$ different structures in $V_\delta$, in one language that is a member of $V_\delta$, one embeds elementarily into a different one.

Let
$$
U_m=\mathrm{GBC}+\{\mathrm{Rec}_d:d\ge1\}+\mathrm{VP}+\text{“there are at least } m-1 \text{ Vopěnka cardinals”}.
$$

**What Rec says.** Over GBC the scheme $\{\mathrm{Rec}_d\}$ is the same as recursion along $\mathrm{Ord}^k$ for each standard $k$: for every formula $\varphi$ that quantifies over sets only and every class parameter there is a class $S\subseteq\mathrm{Ord}^k\times V$ with $S_i=\{x:\varphi(x,i,S\restriction i)\}$ for all $i\in\mathrm{Ord}^k$, where $S\restriction i$ is the part of $S$ with smaller index. A kernel is such a recursion. This compares the two schemes as wholes. No equivalence is claimed for each single $d$: the graph that carries out a recursion along $\mathrm{Ord}^k$ lies on a longer power, and its length depends on $\varphi$. The converse is step (iv) of section 4, carried out with classes on $\mathrm{Ord}$; global choice codes all sets by ordinals. This is the part for the lengths $\mathrm{Ord}^k$ of the principle called elementary transfinite recursion, for which see [Gitman and Hamkins](https://arxiv.org/abs/1509.01099) (I read only the abstract).

> **Theorem 1 (ZFC).** For every $m\ge1$: $\mathsf{GK}_m$ holds if and only if $U_m$ is consistent.

Sections 4 to 6 prove it. Write $T_m$ for ZFC with at least $m$ Vopěnka cardinals, $T_0$ for ZFC, and VS for the Vopěnka scheme, which is VP for classes that are first-order definable with set parameters.

> **Corollary 2.** Let $m\ge1$.
> 1. ZFC proves $\mathsf{GK}_m\Rightarrow\mathrm{Con}(T_{m-1}+\mathrm{VS})$. If $U_m$ is consistent, ZFC does not prove the converse.
> 2. $T_m$ proves $\mathsf{GK}_m$, and ZFC proves $\mathrm{Con}(T_m)\Rightarrow\mathsf{GK}_m$. If $T_m$ is consistent, ZFC does not prove $\mathsf{GK}_m\Rightarrow\mathrm{Con}(T_m)$.

> **Corollary 3.** Over ZFC, $\mathsf{GW}_m$ holds if and only if $U_m$ is consistent. So Corollary 2 is true with $\mathsf{GW}_m$ in place of $\mathsf{GK}_m$.

Corollary 3 needs the equivalence of $\mathsf{GW}_m$ with the countable form, which is $\mathsf{GK}_m$ in other words. It answers the question, listed as open on the page for [Greedy Words](../../../principles/gw.md#status-and-bounds), whether $\mathsf{GW}_m$ sits exactly at $m$ or at $m-1$ Vopěnka cardinals. If $T_m$ is consistent, it sits at neither.

## 4. What the greedy rule gives

Assume $\mathcal F$ on $L$ is greedily closed. Let $\mathcal T$ be the set of all tests. "In $\mathcal T$" is said of relations.

**(i) $\mathcal T$ is closed under first-order definitions with parameters from $L$.** Conjunction, substitution and parameters are clear. Let $R(x,y)$ be a test with $x\in L^n$, $n\ge1$, and $y\in L$. Fix $\alpha<\beta$ in $L$. On $L^{1+n}$ draw $(i,x)\to(j,v)$ when $\alpha<i$ and $R(x,v_1)$. This is a test. Let $K\in\mathcal F$ be a kernel. Words with first coordinate $\alpha$ have no arrows, so they are kept. Hence $(\beta,x)\in K$ exactly when there is no $y$ with $R(x,y)$. So $\neg\exists y\,R(x,y)$ is a test. A dummy $y$ gives $\neg R$. These operations give all first-order definitions. Equality is $\neg(x<y)\wedge\neg(y<x)$.

It follows that the kernel of any graph in $\mathcal T$ is in $\mathcal T$.

**(ii) Least elements.** Every nonempty $X\subseteq L$ in $\mathcal T$ has a least element. Draw $x\to y$ when $x,y\in X$. If no member of $X$ were kept, every member would be kept. Two members cannot both be kept, since the later one points to the earlier one. So exactly one $u\in X$ is kept, and every other member was dropped because of an earlier kept one, which is $u$. Minimizing one coordinate after another, every nonempty $X\subseteq L^d$ in $\mathcal T$ has a lexicographically least element. I write $0$ for the least point of $L$.

**(iii) Uniqueness.** A graph has at most one kernel in $\mathcal T$: at the least word where two kernels differ, the defining equation is the same for both.

**(iv) Guarded recursion.** Let $k\ge1$ and let $\varphi_1,\dots,\varphi_s$ be first-order formulas with relations from $\mathcal T$ and new symbols $S_1,\dots,S_s$. Then there are $S_1,\dots,S_s\in\mathcal T$ with
$$
S_l(i,x)\iff\varphi_l(i,x,S_1^{<i},\dots,S_s^{<i})\qquad(i\in L^k),
$$
where an atom $S_r^{<i}(i',x')$ is read as "$i'<i$ and $S_r(i',x')$", with $<$ lexicographic.

*Proof.* Write the formulas with $\neg$, $\vee$, $\exists$ and list all their subformulas $\psi_0,\dots,\psi_N$, smaller ones first. We may replace this basis by the two operations "$\psi=\neg(\chi\vee\chi')$" and "$\psi=\neg\exists y\,\chi$" together with atoms and negated atoms. Put all variables other than $i$ in one tuple $z\in L^M$. Fix points $g_*<g_0<\dots<g_N$. Vertices are the words $(i,g,z)$. Arrows:

* none from words with $g=g_*$, so these are kept;
* for $\psi_n=\neg(\chi\vee\chi')$: from $(i,g_n,z)$ to $(i,g_\chi,z)$ and to $(i,g_{\chi'},z)$; for $\psi_n=\neg\exists y\,\chi$: to all $(i,g_\chi,z')$ where $z'$ agrees with $z$ except perhaps at $y$;
* for an atom or negated atom $\psi_n$ with a relation of $\mathcal T$: from $(i,g_n,z)$ to $(i,g_*,z)$ exactly when $\psi_n$ is false;
* for $\psi_n=\neg S_r(i',x')$, where $i',x'$ are read off from $(i,z)$: to $(i',g_{\varphi_r},\hat x')$ exactly when $i'<i$. Here $\hat x'$ has $x'$ in the places of the arguments of $S_r$ and $0$ elsewhere.

All arrows go to earlier words, and the graph is in $\mathcal T$ by (i). Let $K\in\mathcal T$ be its kernel and put $S_l(i,x)\iff(i,g_{\varphi_l},\hat x)\in K$. By induction on the finite number $n$, for all $i,z$: $(i,g_n,z)\in K$ if and only if $\psi_n$ is true at $i,z$ with these $S_r$. ∎

The point is that no induction along $L$ is used. $L$ need not be well-ordered.

**(v) One jump for finitely many tests.** Let $I$ be good and let $R_1,\dots,R_q\in\mathcal T$, perhaps with parameters anywhere in $L$. There are arbitrarily high $c\in I$ such that for every $t\in I$, $t\ge c$, one jump over $(c,t)$ in $I$ preserves all $R_r$. Take distinct $e_1,\dots,e_q\in I$ and use the test "$u=e_r$ and $R_r(x)$ for some $r$", with $c$ above all $e_r$. The points $e_r$ are then fixed.

**(vi) Closure points.** Let $F_1,\dots,F_q$ be partial functions from powers of $L$ to $L$ whose graphs are in $\mathcal T$. If $L$ is good there are arbitrarily high $c$ such that each $F_r$ maps arguments below $c$ to values below $c$. Take $c$ from (v) for the graphs. If $F_r(x)=y\ge c$ with all $x$ below $c$, take a jump $f$ over $(c,y)$. It fixes $x$ and $f(y)>y$. But $F_r(x)=f(y)$, a contradiction. We say that $c$ is **closed** under the $F_r$.

**(vii) Pairing.** If $L$ is good there is a bijection $p:L^2\to L$ with graph in $\mathcal T$ and $a,b\le p(a,b)$. Order pairs by maximum, then lexicographically; write $\triangleleft$. By (iv) there is $P\in\mathcal T$ such that $P(a,b,s)$ holds exactly when every $s'<s$ is **occupied**, meaning $P(a',b',s')$ for some $a',b'$, and the pairs $(a',b')$ with $P(a',b',s')$ for some $s'<s$ are exactly the pairs $\triangleleft(a,b)$.

Each $s$ belongs to at most one pair. The occupied points form an initial segment, and the order of points agrees with the order $\triangleleft$ of their pairs. So no pair has two points. The pairs that have a point form an initial segment for $\triangleleft$.

*Every pair has a point.* If not, let $(a,b)$ be the $\triangleleft$-least pair without one. Take $c>a,b$ closed under the partial function from pairs to points. All occupied points belong to pairs $\triangleleft(a,b)$, whose components are below $c$. So they are below $c$, and $c$ is not occupied. Let $s$ be the least point that is not occupied. Then the occupied points are exactly those below $s$, and their pairs are exactly those $\triangleleft(a,b)$. So $P(a,b,s)$ holds, a contradiction.

*Every point is occupied.* Suppose $s$ is not. Then $p(r,0)<s$ for all $r$. Take $c\ge s$ that serves for the graph of $p$. Then $c>p(0,0)\ge0$, so $c>0$. A jump over $(c,c)$ fixes $0$ and $p(c,0)$ and moves $c$. So $p(c,0)=p(f(c),0)$, a contradiction.

*Components.* A strictly increasing $g:L\to L$ in $\mathcal T$ has $g(r)\ge r$ for all $r$: if $r$ is least with $g(r)<r$, then $r'=g(r)$ has $g(r')<r'$ and $r'<r$. Apply this to $r\mapsto p(0,r)$. For $r=\max(a,b)$ the pair $(0,r)$ is the first one with maximum $r$, so $r\le p(0,r)\le p(a,b)$.

Iterating $p$ codes tuples of any fixed length by points, bijectively, with components at most the code.

## 5. From the order to a model of $U_m$

Assume $\mathsf{GK}_m$, with $L$, $\mathcal F$, $H$ and $h_1<\dots<h_{m-1}$. We first pass to a better order, in which every bounded definable set of points of a certain kind has a code.

**The language $\Lambda$.** It has $<$, $H$, a unary $A$, a binary $E$ and constants $h_1,\dots,h_{m-1}$. The constants are used only in clauses (a) and (d) below. "Formula" means a formula without them; their values may still be taken as parameters. Further, for every formula $\varphi(w,v;q)$ of the language built so far, with $w,v$ of the same length $d\ge1$ and $q$ a tuple, $\Lambda$ has a relation symbol $K_\varphi(w;q)$.

**The theory $\Sigma$** in this language:

* (a) $<$ is a linear order, and $h_1<\dots<h_{m-1}$;
* (b) for each $\varphi$ and each $q$, the set $K_\varphi(\cdot;q)$ is a greedy kernel of the graph $\varphi(\cdot,\cdot;q)$;
* (c) every nonempty set of points definable with parameters has a least element;
* (d) the whole order and each $L_{<h_i}$ is good for each formula with parameters, with jumps from $H$;
* (e) $E(x,y)$ implies $A(x)$, $A(y)$ and $x<y$. Two different points in $A$ have different sets of $E$-predecessors. For each formula $\varphi(x;q)$, all $q$ and $b$: if $\{x:\varphi(x;q)\}$ is contained in $\{x\in A:x<b\}$, then it is the set of $E$-predecessors of some point in $A$.

> **Lemma 4.** $\Sigma$ has a countable model.

*Proof.* By compactness it is enough to treat a finite part $\Sigma'$. Interpret $<,H,h_i$ as in $L$. We will find $A,E\in\mathcal T$. Then each $K_\varphi$ gets a meaning in $\mathcal T$: take the kernel of the graph on $L^{|q|+d}$ with $(q,w)\to(q',v)$ when $q=q'$ and $\varphi(w,v;q)$. Its section at each $q$ is a kernel for that $q$. So (a) to (d) hold by section 4 whatever $A,E\in\mathcal T$ are. Only (e) has to be arranged.

Let $\varphi_1,\dots,\varphi_r$ be the formulas for which $\Sigma'$ has an instance of the last clause of (e). Let $e=1,\dots,N$ number the kernel symbols that occur in $\Sigma'$ or are needed to build them, each after those that occur in its own formula. Write $\theta_e(w,v;q)$ for the formula of the symbol $K_e$. We may take all parameter tuples in $\varphi_1,\dots,\varphi_r$ to have the same length $n$.

*Bounded versions.* For a point $b$ let $K_e^b$ be the kernel of $\theta_e$ computed inside $L_{<b}$: for $q,w$ below $b$,
$$
K_e^b(w;q)\iff\neg\exists v<w\ \big(v\text{ below }b,\ \theta_e^{b}(w,v;q),\ K_e^b(v;q)\big).
$$
Here $\theta^b$ is $\theta$ with all quantifiers restricted to points below $b$ and every symbol $K_{e'}$ replaced by $K_{e'}^b$.

*The recursion.* Fix distinct points $l_1,\dots,l_r$. Each point $\alpha$ is uniquely $p(l,p(b,\hat q))$, where $\hat q$ codes a tuple $q$ of length $n$. If $l=l_u$ for some $u$ and $q$ is below $b$, put
$$
B_\alpha=\{x<b:\ A(x)\text{ and }\varphi_u^{b}(x;q)\}.
$$
Otherwise put $B_\alpha=\varnothing$. Note $b\le\alpha$. Let $A(\alpha)$ hold when no $\beta<\alpha$ in $A$ has $B_\alpha$ as its set of $E$-predecessors, and let $E(x,\alpha)$ hold when $A(\alpha)$ and $x\in B_\alpha$. In the formula for $E(x,\alpha)$ the condition $A(\alpha)$ is not a call at the same stage. It is written out by its definition, which looks only at $B_\alpha$ and at points $\beta<\alpha$.

This is a guarded recursion. The index is $(\alpha,j,u)$ with $u$ in a fixed power of $L$. For fixed points $j_1<\dots<j_N<j_A$, phase $j_e$ computes $K_e^b(w;q')$ for the $b$ of $\alpha$ at $u=(q',w)$, filled up with $0$. Phase $j_A$ computes $A(\alpha)$ and $E(\cdot,\alpha)$. Phase $j_e$ calls phases $j_{e'}$ with $e'<e$, and it calls itself at $(q',v)$ with $v<w$. Atoms $A(x)$, $E(x,y)$ inside bounded formulas have arguments below $b\le\alpha$, so they are calls to a smaller first index. Phase $j_A$ calls the kernel phases of the same $\alpha$ and smaller first indices. By (iv), $A$ and $E$ are in $\mathcal T$.

*First two clauses of (e).* They hold by construction. Moreover each $B_\alpha$ is the set of predecessors of some point in $A$: of $\alpha$, or of the $\beta$ that kept $\alpha$ out.

*Last clause.* Let $X=\{x:\varphi_u(x;q)\}\subseteq\{x\in A:x<b_0\}$. For every subformula $\exists y\,\chi$ of the formulas $\varphi_1,\dots,\varphi_r,\theta_1,\dots,\theta_N$ (written with $\neg,\wedge,\exists$) consider the partial function that gives the least $y$. For every $e$ consider the partial functions that give the coordinates of the least $v<w$ with $\theta_e(w,v;q')$ and $K_e(v;q')$. By (vi) there is $c$ above $b_0$ and $q$ that is closed under all of these. I claim that $K_e^c$ agrees with $K_e$ below $c$, by induction on $e$. Suppose this is true for smaller numbers. Then $\theta_e^c$ agrees with $\theta_e$ below $c$, because least witnesses stay below $c$. So below $c$ the set $K_e(\cdot;q')$ satisfies the equation that defines $K_e^c(\cdot;q')$: a dropped word has its least reason below $c$. Both are in $\mathcal T$, so a first difference would exist, and it is impossible by the equation. This proves the claim. In the same way $\varphi_u^c$ agrees with $\varphi_u$ below $c$. Now let $\alpha=p(l_u,p(c,\hat q))$. Then $B_\alpha=X$. ∎

**The new order.** From now on $L$ is a countable model of $\Sigma$, and $\mathcal T$ is the set of relations on it that are definable in $\Lambda$ with parameters. By (b), $\mathcal T$ is greedily closed, and all of section 4 applies to it. By (e):

> (viii) Every subset of $A$ that is in $\mathcal T$ and bounded in $L$ is the set of $E$-predecessors of exactly one point of $A$.

**The model.** Let $M=(A,E)$. Its points are the sets, and the relations of $\mathcal T$ restricted to $A$ give the classes. So by (viii) the sets are exactly the bounded classes, since the set of predecessors of $y$ is bounded by $y$.

* *Class comprehension* is (i). *Extensionality* is in (e). *Foundation* for classes is (ii), since $E(x,y)$ implies $x<y$.
* *Empty set, pairs, unions, separation* are (viii): a member of a member of $x$ is below $x$, and $L$ has no last point.
* *Replacement.* Let $F$ be a class function and $x$ a set. Choose $c>x$ closed under $F$. The image of $x$ is below $c$, so it is a set.
* *Infinity.* Choose $c>\varnothing$ closed under $u\mapsto u\cup\{u\}$. The set $\{u\in A:u<c\}$ contains $\varnothing$ and is closed under this function.
* *Power set.* Let $x$ be a set. Let $\mathrm{Sub}(y)$ say that $y\in A$ and every predecessor of $y$ is a predecessor of $x$. Take $c>x$ that serves for $E$ and $\mathrm{Sub}$ together. Suppose $\mathrm{Sub}(y)$ with $y\ge c$. Let $f$ be a jump over $(c,y)$ for both. Then $f(y)>y$ and $\mathrm{Sub}(f(y))$. Every $u<x$ is fixed, so $E(u,y)\iff E(u,f(y))$. All predecessors of $y$ and of $f(y)$ are predecessors of $x$, so below $x$. Hence $y$ and $f(y)$ have the same predecessors, which contradicts extensionality. So all subsets of $x$ are below $c$ and form a set.
* *Global choice.* The order $<$ is a class, and it picks the least member of each nonempty set.

So $M$ with these classes satisfies GBC.

**The ordinals.** By (iv) there is $O\in\mathcal T$ such that $O(r,y)$ holds exactly when $y\in A$ and for all $u$: $E(u,y)$ if and only if $O(s,u)$ for some $s<r$. For each $r$ there is at most one such $y$; call it $o(r)$. If some $r$ had none, take the least one. Choose $c>r$ closed under $o$. Then $\{o(s):s<r\}$ is bounded, and by (viii) it is a set, a contradiction. So $o$ is defined everywhere. If $s<r$ then $E(o(s),o(r))$, hence $o(s)<o(r)$. Conversely $E(o(s),o(r))$ gives $o(s)=o(s')$ with $s'<r$, hence $s=s'<r$. So each $o(r)$ is transitive and linearly ordered by membership, and $o(r)$ is an ordinal of $M$. Every ordinal of $M$ has this form. Otherwise let $y$ be the least one that has not. Its members are the $o(s)$ with $s$ in an initial segment $X$ of $L$. Since $o(s)\ge s$ and the predecessors of $y$ are bounded, $X\ne L$. So $X=L_{<r}$ for the least $r\notin X$, and $y=o(r)$.

So $o$ is an isomorphism from $(L,<)$ onto the ordinals of $M$, and it is a class.

* *Rec$_d$.* Pull a class graph on $\mathrm{Ord}^d$ back by $o$, take its kernel in $\mathcal T$, and carry it over by $o$.

**Jumps are sets of $M$.** Let $a$ be a jump over $(c,t)$ with function $f$. The class $\{\langle o(x),o(f(x))\rangle:x\le t\}$ is the image of the set $\{o(x):x\le t\}$, which is $o(t)\cup\{o(t)\}$, under a class function. So it is a set by Replacement. Hence goodness of $L$ and of $L_{<h}$ gives the following in $M$.

> **J(Ord).** For each standard $n$: for every class $R\subseteq\mathrm{Ord}^n$ there are arbitrarily large $\gamma$ such that for all $\beta\ge\gamma$ there is a strictly increasing function $g:\beta+1\to\mathrm{Ord}$ with $g(\xi)=\xi$ for $\xi<\gamma$, $g(\gamma)>\beta$, and $R(\vec\xi)\iff R(g(\vec\xi))$ on $\beta+1$.
>
> **J(δ)**, for $\delta=o(h)$. The same with $R\subseteq\delta^n$ a set, $\gamma,\beta<\delta$ and $g:\beta+1\to\delta$.

For J(δ) note that the code of the set $R$ is a parameter of the test, and it may lie far above $h$. Tests may have parameters anywhere in $L$. This is where more than one good segment gives more strength.

> **Lemma 5.** (GBC) J(δ) for a nonzero ordinal δ implies that δ is a Vopěnka cardinal. J(Ord) implies VP.

*Proof.* As in (v), one $g$ can serve finitely many relations. Only $n\le4$ is used: relations with at most three arguments, and one more argument for the tag.

*J(δ) makes δ inaccessible.* Use $R=\{(\xi,\xi+1)\}$. The set $\delta$ has no largest element, since $g(\gamma)>\gamma$. If $\gamma=\xi+1$ serves for $R$, take $\beta=\gamma$; then $g$ fixes $\xi$, so $g(\gamma)=\xi+1=\gamma$, which is false. So there are limit ordinals $\gamma>0$ below δ, and $\delta>\omega$. Suppose $q:\xi\to\delta$ is cofinal with $\xi<\delta$. Take $\gamma>\xi$ for the graph of $q$, then $i<\xi$ with $\beta=q(i)\ge\gamma$. Now $g(i)=i$, so $g(\beta)=q(i)=\beta$. But $g(\beta)\ge g(\gamma)>\beta$. So δ is a regular cardinal. Suppose $\xi<\delta$ and $q:\delta\to\mathcal P(\xi)$ is injective. Take $\gamma>\xi$ for $\{(i,\eta):i\in q(\eta)\}$, and $\beta=\gamma$. Then $q(g(\gamma))=q(\gamma)$, a contradiction. So δ is a strong limit.

*Structures.* Let $(N_\eta:\eta<\delta)$ be different structures in $V_\delta$ with a common language in $V_\delta$. Let $e:\delta\to V_\delta$ be a bijection. Consider these relations on δ, where $s$ runs over the indices for which $e(s)$ is a finite sequence:

* $e(x)$ is an element of $N_\eta$;
* $e(s)$ is a finite sequence of elements of $N_\eta$;
* $e(s)$ has length $n$, for $n<\omega$;
* $e(s)$ has value $e(x)$ at place $i$, for $i<\omega$;
* $e(\varphi)$ is a formula of the language that is true in $N_\eta$ under the assignment $e(s)$.

Take $\gamma$ for all of them, above ω and above the indices of all formulas; these indices are bounded because δ is regular. Let $\eta=\gamma$. Choose $\beta<\delta$ above η, above the indices of all elements of $N_\eta$ and above the indices of all finite sequences of them. Take $g$. Put $\eta'=g(\eta)>\beta\ge\eta$ and $k(e(x))=e(g(x))$ for $e(x)\in N_\eta$. This maps $N_\eta$ into $N_{\eta'}$. If $e(s)$ is a sequence in $N_\eta$, then $e(g(s))$ has the same length, and its value at $i$ is $k$ of the value of $e(s)$ at $i$, because $i$ and $n$ are fixed. Formulas are fixed, so truth under $e(s)$ in $N_\eta$ is the same as truth under $k\circ e(s)$ in $N_{\eta'}$. So $k$ is elementary, and $N_\eta\ne N_{\eta'}$.

*VP.* Given a proper class of structures with a common language, global choice lists it without repetition as $(N_\eta:\eta\in\mathrm{Ord})$ and gives a class bijection $e:\mathrm{Ord}\to V$. The same argument works, with Replacement in place of regularity. ∎

So $M$ has VP and the Vopěnka cardinals $o(h_1)<\dots<o(h_{m-1})$. It is a model of $U_m$. This proves one half of Theorem 1.

## 6. From a model of $U_m$ to the order

Let $(M,\mathcal S)$ be a countable model of $U_m$, where $\mathcal S$ is its set of classes. Let $L$ be the ordinals of $M$ in their order. Let $\mathcal F$ be the set of all relations on $L$ with finitely many arguments that are given by classes in $\mathcal S$. Both are countable. In $M$ use global choice to list all strictly increasing functions $f:t+1\to\mathrm{Ord}$, $t\in\mathrm{Ord}$, as $(f_a:a\in\mathrm{Ord})$. Put $H(a,x,y)$ when $f_a(x)=y$. So $H\in\mathcal F$.

*Closed.* A test is given by a class. So Rec$_d$ supplies the kernel.

*The theorem on extendible cardinals.* For a class $A$ a cardinal $\kappa$ is **$A$-extendible** if for every ordinal $\lambda>\kappa$ there are an ordinal $\theta$ and an elementary embedding $j:(V_\lambda,\in,A\cap V_\lambda)\to(V_\theta,\in,A\cap V_\theta)$ with critical point $\kappa$ and $j(\kappa)>\lambda$. [Hamkins, Theorem 6](https://arxiv.org/pdf/1606.03778#page=5), says that over Gödel–Bernays set theory with choice VP gives a stationary class of $A$-extendible cardinals for every class $A$. His printed proof uses at one point that a class function on a stationary class of ordinals that presses down is constant on a *stationary* class. GBC does not prove this, if Kelley–Morse set theory is consistent: [Gitman, Hamkins and Karagila](https://arxiv.org/abs/1904.04190) show that even the stronger Kelley–Morse set theory does not. An *unbounded* class is enough here, and GBC proves that. So I give the argument. Apart from this step it is the one of Hamkins.

> **Lemma 6.** (GBC + VP) For every class $A$ and every ordinal $\beta$ there is an $A$-extendible cardinal above $\beta$.

*Proof.* Put $C=\{\xi\in\mathrm{Ord}:\xi>\beta\}$ and $\mathfrak V_\lambda=(V_\lambda,\in,A\cap V_\lambda,C\cap\lambda)$.

*Step 1. There is $\lambda_0$ such that for every $\lambda\ge\lambda_0$ there are $\theta>\lambda$ and an elementary $j:\mathfrak V_\lambda\to\mathfrak V_\theta$.* Otherwise the $\mathfrak V_\lambda$ for which this fails form a proper class. By VP one of them, $\mathfrak V_\lambda$, embeds elementarily into a different one, $\mathfrak V_\theta$. Then $\theta>\lambda$: if $\theta<\lambda$, then $j(\theta)<\theta$, while a strictly increasing map on ordinals never moves an ordinal down. This contradicts the choice of $\lambda$.

*Step 2. For singular $\lambda\ge\lambda_0$ there are $\eta$ and an elementary $j:\mathfrak V_\lambda\to\mathfrak V_\eta$ with a critical point below $\lambda$.* Take $j:\mathfrak V_{\lambda+1}\to\mathfrak V_\theta$ with $\theta>\lambda+1$. The largest ordinal of the first structure goes to the largest of the second. So $\theta=\eta+1$ and $j(\lambda)=\eta>\lambda$. Hence $j$ moves an ordinal. The least one is not $\lambda$: if $\lambda$ has a cofinal function $h$ from some $\mu<\lambda$ and $j$ fixes all ordinals below $\lambda$, then $j(h)=h$, and $j(\lambda)=\lambda$. Now $V_\lambda$ is the largest member of $V_{\lambda+1}$ under inclusion, and $V_\eta$ that of $V_{\eta+1}$. So $j(V_\lambda)=V_\eta$, and the restriction of $j$ to $V_\lambda$ is elementary from $\mathfrak V_\lambda$ to $\mathfrak V_\eta$.

*Step 3. One critical point for an unbounded class.* For singular $\lambda\ge\lambda_0$ let $F(\lambda)<\lambda$ be the least critical point of an embedding as in step 2. $F$ is a class, because its definition quantifies over sets only. Suppose that for every $\kappa$ the class $\{\lambda:F(\lambda)=\kappa\}$ is bounded, and let $b(\kappa)$ be its supremum. Then $b$ is a class function. By Replacement there are $\gamma_0=\lambda_0+\omega$ and $\gamma_{n+1}>\gamma_n$ with $b(\kappa)<\gamma_{n+1}$ for all $\kappa<\gamma_n$. Let $\gamma=\sup_n\gamma_n$. It has cofinality $\omega$ and is larger than $\omega$, so it is singular. For $\kappa=F(\gamma)<\gamma$ we get $\gamma\le b(\kappa)<\gamma$, a contradiction. So there is a $\kappa$ with $F(\lambda)=\kappa$ for unboundedly many $\lambda$.

*Step 4. $\kappa$ is $A$-extendible.* Let $\lambda'>\kappa$. Take $\lambda\ge\lambda'$ with $F(\lambda)=\kappa$ and restrict the embedding to $V_{\lambda'}$. This gives an elementary embedding of $\mathfrak V_{\lambda'}$ into some $\mathfrak V_{\theta'}$ with critical point $\kappa$. Also $\kappa$ is a cardinal: a bijection $q:\mu\to\kappa$ with $\mu<\kappa$ lies in $V_\lambda$ for large $\lambda$, and then $j(q)=q$, while $j(q)$ is onto $j(\kappa)>\kappa$. By [Hamkins, Lemma 1](https://arxiv.org/pdf/1606.03778#page=2), one can have $j(\kappa)>\lambda'$ as well. The proof there is an induction on ordinals for a property defined from $A$ and $C$ with quantifiers over sets only, so GBC carries it out. It uses Kunen's theorem only for maps that are sets. (The printed proof picks $\beta<\alpha$ with $\alpha<j(\beta)$. What it has shown is $\alpha\le j(\beta)$, and that is enough, since $j(\beta)<j(h(\kappa))$.)

*Step 5. $\kappa>\beta$.* Let $\lambda>\max(\kappa,\beta)+1$ be a limit ordinal, and $j:\mathfrak V_\lambda\to\mathfrak V_\theta$ with critical point $\kappa$ and $j(\kappa)>\lambda$. Then $C$ has an element below $j(\kappa)$. By elementarity $C$ has an element below $\kappa$. So $\kappa>\beta$. ∎

*The whole order is good.* Let $R$ be a test, $R\subseteq\mathrm{Ord}^n$, and $b\in L$. By Lemma 6 in $M$ there is an $R$-extendible cardinal $c>b$. Here tuples are coded as sets in a fixed way. Given $t\ge c$, take a limit ordinal $\lambda>t$ and an embedding $j$ of $(V_\lambda,\in,R\cap V_\lambda)$ with critical point $c$ and $j(c)>\lambda$. The restriction $f$ of $j$ to $t+1$ is a set. It is strictly increasing, fixes all ordinals below $c$, and has $f(c)>\lambda>t$. It preserves $R$ both ways, since $j(\langle x_1,\dots,x_n\rangle)=\langle j(x_1),\dots,j(x_n)\rangle$. So $f=f_a$ for some $a$.

*The other segments.* Let $\delta$ be one of the $m-1$ Vopěnka cardinals of $M$. In $M$ the sets in $V_\delta$, with all subsets of $V_\delta$ as classes, form a model of GBC (even of Kelley–Morse set theory) with VP. So Lemma 6 holds in this model. Apply it to $R\cap\delta^n$. The parameters of $R$ may lie above δ; only the set $R\cap\delta^n$ matters. This gives arbitrarily large $c<\delta$ and for each $t$ with $c\le t<\delta$ a function $f:t+1\to\delta$ as needed. It is some $f_a$. So $\{x:x<\delta\}$ is good. The fact used is also stated directly as [Hamkins, Theorem 8, (1)⇒(4)](https://arxiv.org/pdf/1606.03778#page=7). There the doubt about the printed proof does not arise, since the pressing-down lemma for stationary subsets of a regular cardinal is a theorem of ZFC.

This proves $\mathsf{GK}_m$ and completes Theorem 1. ∎

## 7. Proof of the corollaries

**Corollary 2, part 1.** Work in $U_m$. By recursion along $\mathrm{Ord}$, of which only the first $\omega$ stages matter, there is a class $\mathrm{Sat}$ that says which formulas of set theory are true in $V$ under which assignments. The index is the number of the formula, and the members of a stage are the assignments. A stage is a proper class, so GBC alone does not give this recursion. Every axiom of $T_{m-1}+\mathrm{VS}$ is true in this sense, also an axiom of nonstandard length. Indeed the class defined by a formula and an assignment is obtained from $\mathrm{Sat}$, so separation, replacement and VP for classes apply to it. Truth passes along proofs, by induction on their length for a property defined from $\mathrm{Sat}$. A contradiction is not true. So $U_m$ proves $\mathrm{Con}(T_{m-1}+\mathrm{VS})$. For the implication less is enough: $U_m$ proves every axiom of $T_{m-1}+\mathrm{VS}$, so $\mathrm{Con}(U_m)$ implies $\mathrm{Con}(T_{m-1}+\mathrm{VS})$. Now use Theorem 1.

Suppose ZFC proves the converse. Then ZFC proves $\mathrm{Con}(T_{m-1}+\mathrm{VS})\Rightarrow\mathrm{Con}(U_m)$. Since $U_m$ proves the axioms of ZFC and the left side, $U_m$ proves its own consistency. By Gödel's second incompleteness theorem $U_m$ is inconsistent.

**Corollary 2, part 2.** Let $\delta_1<\dots<\delta_m$ be Vopěnka cardinals. The sets in $V_{\delta_m}$, with all subsets of $V_{\delta_m}$ as classes, form a model of $U_m$: kernels exist because $\delta_m^d$ is well-ordered lexicographically and every subset is a class, VP is the definition of a Vopěnka cardinal, and $\delta_1,\dots,\delta_{m-1}$ are Vopěnka cardinals there, since everything in the definition lies in $V_{\delta_m}$. So $T_m$ proves $\mathrm{Con}(U_m)$, and with it $\mathsf{GK}_m$. If $U_m$ is inconsistent, a contradiction has a finite proof, and $T_m$ proves that this proof exists (the inconsistency of $U_m$ is a $\Sigma^0_1$ sentence). So $T_m$ is inconsistent. This gives the second claim. If ZFC proved $\mathsf{GK}_m\Rightarrow\mathrm{Con}(T_m)$, then $T_m$ would prove its own consistency. ∎

**Corollary 3.** [The countable note](../greedy-words-swaps/quantifiers.md#a-single-closure-condition) proves over ZFC that $\mathsf{GW}_m$ is equivalent to its closure condition with $m$ intervals. That condition is $\mathsf{GK}_m$, with two points said outright that the older note leaves to the reader: fixed elements in a test stay where they are, and a jump is defined on every point up to $t$. The proof there uses both readings ([summary of the reports on it](../../../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md#points-that-stand-all-minor), point 2). ∎

## 8. Judgement

**Did the candidate collapse?** Partly. It brings no strength that [Greedy Words](../../../principles/gw.md) does not have, as was known. What is new is the exact value, and it is not a cardinal number of Vopěnka cardinals.

**Where the strength comes from.** There are two sources, and they can be told apart.

* *The jumps* give the Vopěnka part. Each good segment $L_{<h}$ gives a Vopěnka cardinal. The whole order gives the same property for the class of all ordinals.
* *The lexicographic scan* gives the part above the Vopěnka scheme. Before the word $(1,0)$ the scan must finish all words $(0,x)$, and there is one for every point of $L$. So one kernel on $L^2$ is a recursion of length Ord·Ord. That already defines truth for all first-order formulas.

**Against the [criteria](../../../method/criteria.md).**

| criterion | verdict |
|---|---|
| 1, simple to ask | Better than Greedy Words: no stages, no pattern list, no dictionary, no table. Still two notions, "closed" and "good", and a family of relations. |
| 3, scope | Inside, as an open request for one countable object ($\Sigma^1_1$). |
| 4, not a model in disguise | Fails. Step (i) gives all of first-order logic in three lines. Section 6 shows that the ordinals and classes of any model of $U_m$ are a witness as they stand. Section 5 goes back after one recursion. |
| 5, natural rules | The greedy rule is natural. The family closed under it is less so: it is there to make sets. |
| 13, lower bound | Exact (Theorem 1). |
| 15 and 17, new, new region | The exact value seems to be new here. The region is that of Greedy Words. I made no search of the literature for it. |

**Advice.** Do not add $\mathsf{GK}_m$ as a principle of its own. Keep it as the form of Greedy Words in which the strength can be computed. If it is listed, give it the mark model-fragment construction. The result itself concerns $\mathsf{GW}_m$, which is $\Pi^0_1$, and it belongs on that page after a second reading.

**The nearest other principle.** [One infinite jump system](../../../principles/ji.md) is also $\Sigma^1_1$. It is simpler: it asks for one countable system of jumps with a few copying laws, and has no closure rule. No lower bound near a Vopěnka cardinal is known for it here. So the closure rule buys the strength at the price of elegance.

## 9. What is not shown

1. **A weaker scan (sketch only).** Scan powers of $L$ by maximum first, then lexicographically, and require closure under first-order definitions separately, since step (i) needs the lexicographic order. Every word then has only a bounded set of predecessors. I expect exactly the strength of $T_{m-1}+\mathrm{VS}$. For the upper bound, [Hamkins, Theorem 12](https://arxiv.org/pdf/1606.03778#page=9) adds global choice and VP to a model of ZFC with VS without adding sets, and GBC proves the recursions. (Its proof uses the scheme form of Theorem 6, whose printed proof has the same step as the one discussed in section 6. The same change should repair it, and I did not write that out.) For the lower bound, the recursions of section 5 without kernel symbols can be arranged so that they look only at points below the stage. I did not write this out. If it holds, the order of the scan alone is what lifts the principle above the Vopěnka scheme.
2. **The named maps.** The jumps are sections of one relation $H$. If one only asks that the graph of each jump is in $\mathcal F$, the proof in section 5 breaks, because a finite part of the theory would have to name infinitely many maps. Whether the strength drops is open.
3. **The base theory.** Theorem 1 is proved over ZFC. The proof uses only countable objects, compactness and completeness, so much less should suffice. This was not checked. Nothing is claimed over PA.
4. **Soundness.** The theorem is about consistency. No reflection statement is claimed.
5. **Steps I would read first:** Lemma 6, which is new and which only reader c has read since it was written. Then the recursion in Lemma 4, in particular that the bounded kernels are computed inside one stage, and the claim that $K_e^c$ agrees with $K_e$ below $c$. Both readers of the first version looked hardest at Lemma 4 and found it right.
6. **No reader of another vendor, and nothing in Lean.**

## 10. Changes after review

Two reports were written on the first version: [report a](../../../reviews/wider-greedy-kernels-exact-strength/review-a.md), "holds with repairs named", and [report b](../../../reviews/wider-greedy-kernels-exact-strength/review-b.md), "holds as written". The marks are the numbers of the findings. No statement of a theorem, lemma or corollary changed, and none is withdrawn.

1. **The theorem on extendible cardinals** (a1). Right, and the only repair of substance. The first version cited Hamkins, Theorem 6, as proved in GBC. The printed proof uses the pressing-down lemma for classes, which GBC does not prove. So the first version had no complete proof of the direction from $U_m$ to $\mathsf{GK}_m$. The direction from $\mathsf{GK}_m$ to $U_m$ was not touched. Section 6 now proves what is needed, as Lemma 6, by the argument of report a: an unbounded class takes the place of a stationary one. Report b had read the printed proof and seen no such step. I opened the paper again, and on this point report a is right.
2. **Segments below a Vopěnka cardinal** (a2). Lemma 6 is applied there, and Theorem 8 of Hamkins is now named as well.
3. **$E(x,\alpha)$ mentions $A(\alpha)$ at the same stage** (a3). Right. Section 5 now says that the definition is written out.
4. **J(Ord) and J(δ) are for standard $n$** (a4). Right. Now said, with the largest $n$ that is used.
5. **Why $T_m$ proves an inconsistency of $U_m$** (a5). Half a sentence added in section 7.
6. **A wrong section number** in the example of the natural numbers (b1). Corrected: step (i) of section 4.
7. **$c>0$** in step (vii) (b2). Added with its reason.
8. **The scheme of all Rec$_d$** (b3). Section 3 now says that the two schemes agree as wholes, and that nothing is claimed for a single $d$.
9. **Corollary 3** (b4). Section 7 now says which two readings of the older condition are meant.

One more change was made without a request. Section 9, item 1, now says that the proof of Theorem 12 of Hamkins rests on the same step for definable classes. That item is a sketch, and nothing uses it.

## 11. Changes after a further reading

Added 2027-01-01 by reader c, Anthropic Claude (claude-opus-5-6), with [report c](../../../reviews/wider-greedy-kernels-exact-strength/review-c.md). The reader found no false step and no gap. No statement changed. These additions spell out routine steps that the text left to the reader:

1. Lemma 6, step 2: why the restriction to $V_\lambda$ is elementary into $\mathfrak V_\eta$ (c1).
2. Lemma 6, step 4: why $\kappa$ is a cardinal, as the definition of $A$-extendible asks (c2).
3. Lemma 6, step 4: in the cited proof of Lemma 1 a strict inequality should be $\le$. Nothing depends on it (c3).
4. The status line, two marks "(draft)" in sections 2 and 8, and item 5 of section 9 were brought up to date.

## Sources opened

* J. D. Hamkins, [The Vopěnka principle is inequivalent to but conservative over the Vopěnka scheme](https://arxiv.org/abs/1606.03778), 2016. The writer of the first version read the statements of Theorems 6, 8 and 12 and their proofs, not line by line. For the revision I read Lemma 1 and the chain (1)⇒(2)⇒(3)⇒(4) of Theorem 6 line by line, and the proof of Theorem 12 once.
* V. Gitman, J. D. Hamkins and A. Karagila, [Kelley-Morse set theory does not prove the class Fodor principle](https://arxiv.org/abs/1904.04190). Only the abstract page, through an automated summary.
* V. Gitman and J. D. Hamkins, [Open determinacy for class games](https://arxiv.org/abs/1509.01099). Only the abstract page, through an automated summary.
