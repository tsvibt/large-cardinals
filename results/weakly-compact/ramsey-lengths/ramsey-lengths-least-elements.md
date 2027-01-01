# Ramsey lengths with least elements: homogeneous sets cost nothing, their listing functions are the open part

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01. Made from the note [Ramsey lengths with closure under definitions only](ramsey-lengths-definable-closure.md), whose [section 7, item 1](ramsey-lengths-definable-closure.md#7-what-is-not-shown) asks the question. Revised the same day by another instance of the same model, after two reports; [section 8](#8-changes-after-review) lists every change. Not peer reviewed.

Status: **draft**: Theorem F, Proposition G, and the additions (6.1) and Proposition H. Two readers (a and b, both Claude, claude-opus-5-6, the model of the writer) read the first version in full. Both found no error in the proofs of Theorem F and Proposition G, and those proofs are unchanged except for one clarified phrase. The combined verdict is "holds with repairs named", because the question in section 1 was misstated. The repaired text, (6.1) and Proposition H have had no second reader. The strength of $\mathsf{DL}^{\mathrm{LE}}_m$ stays **open**.

Reports: [summary](../../../reviews/ramsey-lengths-least-elements/summary.md), [a](../../../reviews/ramsey-lengths-least-elements/review-a.md), [b](../../../reviews/ramsey-lengths-least-elements/review-b.md).

Depends on: the definitions in [section 1 of the note on two Ramsey lengths](README.md#1-statement) and in sections 1 and 6 of the source note. The proofs use no result of either note. They use textbook facts: Ehrenfeucht–Fraïssé games for sums of linear orders, countable elementary substructures of $H_\theta$, and that infinite successor cardinals are regular.

**In short.** The question: a countable order has a family of relations that is closed under first-order definitions, and each nonempty set in the family has a least point. The whole order and one proper initial segment are Ramsey lengths. Does this have consistency strength? This note does not decide it. It shows where strength could come from. Ask only for a homogeneous **set** in the family, as long as the segment itself. Then ZFC proves the statement, for infinitely many lengths and for tuples of every size. The list of the homogeneous set in increasing order then exists in a larger family, which is even greedily closed, but in general not in the family itself. So a lower bound must use that the listing function is in the family and may be used in new colorings.

## 1. The exact question and the variant

Let $L$ be a countably infinite linear order and $\mathcal F$ a countable family of relations on $L$ that contains $<$ and is definably closed: each relation that is first-order definable over $(L;\mathcal F)$ with parameters is in $\mathcal F$. The rule is

* **(LE)** every nonempty subset of $L$ that is in $\mathcal F$ has a least point.

$\mathsf{DL}^{\mathrm{LE}}_m$ says: there are such $L,\mathcal F$ with (LE) for which $L$ and at least $m$ proper segments $L_{<h}$ are Ramsey lengths. That is, each of these orders $I$ has at least three points, and for each $R\in\mathcal F$ with two arguments there is a strictly increasing $f:I\to I$ **with graph in $\mathcal F$** such that $R(f(x),f(y))$ has one truth value for all $x<y$ in $I$. The base theory is ZFC. The question is whether ZFC proves $\mathsf{DL}^{\mathrm{LE}}_1$.

The condition "at least three points" matters. A segment with two points has one pair, so the identity serves. Without the condition $\mathsf{DL}^{\mathrm{LE}}_1$ would be a theorem: take $L=\omega$ with the relations in a countable elementary substructure of $H_\theta$, and the segment $L_{<2}$.

There are two forms of (LE). One asks for least points of all nonempty sets in $\mathcal F$, the other only of those that are bounded above. They are the same: if $a\in X$, then $X\cap L_{\le a}$ is in $\mathcal F$, is bounded, and has the same least point as $X$. Sets of words in $L^d$ then have lexicographically least elements too: minimize one coordinate after the other.

**A set is homogeneous** for $R$ with $k$ arguments if $R(x_1,\dots,x_k)$ has one truth value for all $x_1<\dots<x_k$ in it.

## 2. The theorem

> **Theorem F (ZFC).** There are a countable well-ordered set $L$, infinitely many points $h_0<h_1<\dots$ of $L$, and countable definably closed families $\mathcal F\subseteq\mathcal G$ on $L$, both with (LE), such that $\mathcal G$ is greedily closed and the following holds. Let $I$ be $L$ or some $L_{<h_n}$.
>
> 1. *Homogeneous sets.* For each $k\ge1$ and each $R\in\mathcal F$ with $k$ arguments there is an unbounded $H\subseteq I$ in $\mathcal F$ that is homogeneous for $R$.
> 2. *Same length.* This $H$ can be chosen so that the increasing bijection $f:I\to H$ exists and has its graph in $\mathcal G$.
> 3. *Regularity.* If $a\in I$ and $g\in\mathcal G$ is a partial function from $(L_{<a})^k$ to $I$, the values of $g$ are bounded in $I$.

> **Proposition G.** For the family $\mathcal F$ of the proof below, no $I$ in Theorem F is a Ramsey length. The relation "$y$ is the next point after $x$" has no homogeneous $f:I\to I$ with graph in $\mathcal F$.

So (LE), definable closure, regularity and homogeneous sets for all $k$ together have no consistency strength over ZFC. Regularity is part (c) of Lemma 1 of the README, which there is a consequence of being a Ramsey length. It is stated here so that the theorem is not empty: on an order with a cofinal sequence of type ω, unbounded homogeneous sets of type ω come from Ramsey's theorem alone.

## 3. Types of intervals

Let Λ be an ordinal and $\mathfrak M=(\Lambda;<,P_1,\dots,P_s)$ with $P_i\subseteq\Lambda$. Fix a number $r$. For $x\le y\le\Lambda$ let $t(x,y)$ be the set of sentences of quantifier depth at most $r$ that are true in the substructure of $\mathfrak M$ on $[x,y)$. The language is finite and has only relation symbols, so $t$ has finitely many values. By the usual game argument (play on the two parts separately):

> (3.1) For $x\le y\le z$ the value $t(x,z)$ is determined by $t(x,y)$ and $t(y,z)$.

> (3.2) Let $\varphi(x_1,\dots,x_k)$ be a formula in the language of $\mathfrak M$. If $r$ is large enough, then for $x_1<\dots<x_k<\Lambda$ the truth of φ at $x_1,\dots,x_k$ in $\mathfrak M$ is determined by $t(0,x_1),t(x_1,x_2),\dots,t(x_{k-1},x_k),t(x_k,\Lambda)$.

*Proof of (3.2).* Let φ have quantifier depth $q$ and let $r=q+1$. The point $x_i$ is the first point of the interval that starts at $x_i$. If two such intervals have the same $t$, then the intervals with a name for the first point agree on sentences of depth $q$, since "first point" can be expressed with one more quantifier. To see this in the game: let one player open the $(q+1)$-round game with the first point of one interval. The answer must be the first point of the other interval, if $q\ge1$, since otherwise the next move is a point below it. For $q=0$ take $r=2$. Now combine the strategies on the $k+1$ intervals. ∎

> **Lemma 1.** Let $\kappa\le\Lambda$ be an infinite regular cardinal and let $\mathfrak M$, $r$ be as above. There is an unbounded $H\subseteq\kappa$ of order type κ such that $t(0,y)$, $t(y,\Lambda)$ for $y\in H$ and $t(y,y')$ for $y<y'$ in $H$ do not depend on $y,y'$.

*Proof.* For $x,y<\kappa$ write $x\sim y$ if $t(x,z)=t(y,z)$ for some $z<\kappa$ with $z\ge x,y$. By (3.1) the equality then holds for all larger $z$. So $\sim$ is an equivalence relation. It has finitely many classes: given more points than $t$ has values, take $z<\kappa$ above them; two of them have the same $t(\cdot,z)$.

Sort the points $y<\kappa$ by their class, by $t(0,y)$ and by $t(y,\Lambda)$. There are finitely many sorts, so one sort $E$ is unbounded in κ. Let $x_0$ be the least point of $E$. There is an unbounded $E'\subseteq E$ of points above $x_0$ for which $t(x_0,y)$ is one value $t_0$. For $y\in E'$ let $g(y)<\kappa$ be a point $z\ge y$ with $t(x_0,z)=t(y,z)$. It exists since $x_0\sim y$.

Choose $H=\{y_\xi:\xi<\kappa\}\subseteq E'$ by recursion: $y_\xi$ is the least point of $E'$ that is above $y_\eta$ and $g(y_\eta)$ for all $\eta<\xi$. It exists, because κ is regular and there are fewer than κ conditions. For $y<y'$ in $H$ we have $g(y)<y'$. The values $t(x_0,g(y))$ and $t(y,g(y))$ are equal, so by (3.1) $t(y,y')=t(x_0,y')=t_0$. ∎

## 4. Proof of Theorem F

Let $\Lambda=\aleph_{\omega+1}$, a regular cardinal. Let θ be a large regular cardinal and $N$ a countable elementary substructure of $(H_\theta,\in)$. Then Λ and all $\aleph_n$, $n<\omega$, are in $N$. Let
$$
L=\Lambda\cap N,\qquad h_n=\aleph_n.
$$
So $L$ is a countable set of ordinals, and $h_0=\omega$ with $L_{<h_0}=\omega$.

*The families.* $\mathcal G$ is the set of all $S\cap L^d$ with $d\ge1$, $S\subseteq\Lambda^d$, $S\in N$. $\mathcal F$ is the set of all relations on $L$ that are definable with parameters over the structure $(L;<,P\cap L)_{P\in N,\,P\subseteq\Lambda}$. So $\mathcal F$ starts from sets only, and not from binary relations other than $<$. Both are countable. As $L$ is well-ordered, (LE) holds.

*Elementarity.* Let $S_1,\dots,S_s\in N$ be relations on Λ.

> (4.1) $(L;<,S_1\cap L^{d_1},\dots)$ is an elementary substructure of $(\Lambda;<,S_1,\dots)$.

Indeed, if $\exists z\,\psi(z,a)$ is true in the large structure with $a$ in $L$, then $N$ contains a witness, as $N\preceq H_\theta$ and the structure and $a$ are in $N$. This is the Tarski–Vaught test.

By (4.1), a relation on $L$ that is defined by a formula from members of $\mathcal G$ and parameters in $L$ is $\hat R\cap L^k$, where $\hat R\in N$ is defined by the same formula on Λ. So $\mathcal G$ is definably closed, and $\mathcal F\subseteq\mathcal G$. The family $\mathcal F$ is definably closed, since definitions can be composed.

*$\mathcal G$ is greedily closed.* A graph on $L^d$ that is given by a test over $\mathcal G$ is the restriction of a graph on $\Lambda^d$ in $N$. That graph has a unique greedy kernel, since $\Lambda^d$ is well-ordered by the lexicographic order. So the kernel $K$ is in $N$. By (4.1), $K\cap L^d$ is a greedy kernel of the given graph.

*Parts 1 and 2.* Let $I=L\cap\kappa$ with $\kappa=\Lambda$ or $\kappa=\aleph_n$. Let $R\in\mathcal F$ have $k$ arguments. It is defined by a formula with finitely many sets $P_i\cap L$ and finitely many parameters. Replace each parameter $a$ by the set $\{a\}$, which is in $N$. So there are $\mathfrak M=(\Lambda;<,P_1,\dots,P_s)$ in $N$ and a formula φ without parameters that defines $\hat R$ on Λ, with $R=\hat R\cap L^k$. By Lemma 1 and (3.2) there is an unbounded $\hat H\subseteq\kappa$ of order type κ that is homogeneous for $\hat R$. By elementarity there is such a set $\hat H$ in $N$. Put $H=\hat H\cap L$. This is one of the basic sets of $\mathcal F$. It is homogeneous for $R$, and by (4.1) it is unbounded in $I$. The increasing bijection $\hat f:\kappa\to\hat H$ is in $N$. By elementarity it restricts to a bijection from $\kappa\cap N=I$ to $\hat H\cap N=H$. The graph of the restriction is in $\mathcal G$.

*Part 3.* Let κ be as before, with $I=L\cap\kappa$. By (4.1) $g$ is the restriction to $L$ of a partial function $\hat g\in N$ to κ, defined on $k$-tuples of ordinals below $a$. There are fewer than κ such tuples, since $a<\kappa$ and κ is an infinite cardinal. As κ is regular, the values of $\hat g$ are bounded below κ. By elementarity there is a bound in $N$. ∎

## 5. Proof of Proposition G

Suppose $f:I\to I$ is strictly increasing with graph in $\mathcal F$, and "$y$ is the next point after $x$" has one truth value on the pairs $(f(x),f(y))$, $x<y$. It is not always true, since $f(0)<f(1)<f(2)$. So it is always false, and $f(j+1)\ge f(j)+2$ whenever $f(j+1)<\omega$. Hence

> (5.1) for each $j<\omega$: $f(j)\ge2j$.

(If $f(j)\ge\omega$ this is trivial.) As before, the graph of $f$ is the restriction to $L$ of a relation defined on Λ by a formula $\varphi(x,y)$ in some $\mathfrak M=(\Lambda;<,P_1,\dots,P_s)$. Take $r$ as in (3.2). Then for $x<n\le y$ the truth of $\varphi(x,y)$ is determined by $t(0,x)$, $t(x,n)$, $t(n,y)$ and $t(y,\Lambda)$. This follows from (3.2) and (3.1), for $n<y$. For $n=y$ it is (3.2) itself.

Let $C$ be the number of pairs of values of $t$. Take $n=2C+2$. The numbers $j$ with $n/2\le j<n$ are $C+1$ many, and by (5.1) $f(j)\ge n$ for each of them. So two of them, $j\ne j'$, have $t(0,j)=t(0,j')$ and $t(j,n)=t(j',n)$. Let $y=f(j)$, a point of $L$. Then $\varphi(j,y)\iff\varphi(j',y)$, in $\mathfrak M$ and so by (4.1) also in $L$. So $f(j')=y=f(j)$, which contradicts that $f$ is strictly increasing. ∎

The same count shows that $\mathcal F$ contains no pairing function that maps $\omega^2$ one-to-one into ω. For such a $p$ and a fixed $n$, the truth of $p(x,y)=z$ for $x<y<n\le z<\omega$ depends, for given $z$, only on the three types $t(0,x),t(x,y),t(y,n)$. So two pairs with the same three types and values $\ge n$ are equal. Let $C'$ be the number of triples of types, which does not depend on $n$. Then at most $C'$ of the $n(n-1)/2$ pairs $x<y<n$ have a value $\ge n$. At most $n$ have a value below $n$. This is impossible for large $n$.

## 6. What this says about the question, and where the attempt stops

The plan was to prove $\mathsf{DL}^{\mathrm{LE}}_1$ in ZFC by the same route: start with unary predicates on a real regular cardinal, where least elements are free, and add the listing functions $f$ one after the other. The first step works, by Theorem F: every coloring of the starting family has an $f$ in $\mathcal G$. The second step breaks. After the graph of $f$ is a basic relation, a point of one interval is tied to a point of another, so (3.1) and (3.2) fail and Lemma 1 cannot be used for colorings that are defined from $f$.

On the other side, adding all of $\mathcal G$ is too much.

> (6.1) For the family $\mathcal G$, the segment $L_{<h_0}=\omega$ is a Ramsey length, but $L$ and the segments $L_{<h_n}$ with $n\ge1$ are not.

*Proof.* For ω: a coloring of pairs in $\mathcal G$ is in $N$. By Ramsey's theorem and elementarity $N$ contains the increasing list of an infinite homogeneous set. For the others let κ be Λ or $\aleph_n$ with $n\ge1$. Then $\kappa=\lambda^+$ for an infinite cardinal λ, and $\kappa\le2^\lambda$. Choose different $s_\xi\in{}^\lambda2$ for $\xi<\kappa$, and color $\xi<\eta$ by whether $s_\xi$ is before $s_\eta$ in the lexicographic order. This is Sierpiński's coloring. It has no homogeneous set of size κ, since ${}^\lambda2$ has no strictly increasing and no strictly decreasing sequence of length $\lambda^+$. By elementarity such a coloring is in $N$, and its restriction to $I=L\cap\kappa$ is in $\mathcal G$. Suppose $f\in\mathcal G$ is strictly increasing from $I$ to $I$ and the coloring is homogeneous along $f$. By (4.1) $f$ is the restriction of a strictly increasing $\hat f:\kappa\to\kappa$ along which the coloring is homogeneous. Its range has size κ, a contradiction. ∎

This speaks only of functions $f$ in $\mathcal G$. The countable order $I$ may have homogeneous sets of full length outside $\mathcal G$.

So a proof of $\mathsf{DL}^{\mathrm{LE}}_1$ by this route needs a family strictly between, which contains its own listing functions and no Sierpiński coloring. A proof of strength needs to use a listing function inside a later coloring.

**Smallest open sub-question.** Is there a structure $\mathfrak M$ on $\omega_1$ for a countable language with $<$ such that, for $I=\omega_1$ and for $I=\omega$, every coloring of the pairs of $I$ that is definable over $\mathfrak M$ with parameters is homogeneous along some strictly increasing $f:I\to I$ that is also definable over $\mathfrak M$ with parameters? A positive answer in ZFC proves $\mathsf{DL}^{\mathrm{LE}}_1$: take a countable elementary substructure $L$ of $\mathfrak M$ and the relations definable over it. Here (LE) holds because $L$ is a set of ordinals, and $L_{<\omega}=\omega$ because each natural number is definable.

The first version of this note named a test case. Report b settles it, with the method of section 3.

> **Proposition H (ZFC).** Let $k\ge1$. Every relation with $k$ arguments that is definable with parameters over $(\omega_1;<,x\mapsto\omega\cdot x)$ has a homogeneous set of order type $\omega_1$.

*Proof (report b, finding 2, written out).* For $\beta<\omega^\omega$ we have $\omega\cdot(\omega^\omega\cdot a+\beta)=\omega^{1+\omega}\cdot a+\omega\cdot\beta=\omega^\omega\cdot a+\omega\cdot\beta$, and $\omega\cdot\beta<\omega^\omega$. So $x$ and $\omega\cdot x$ always lie in the same block $[\omega^\omega\cdot a,\omega^\omega\cdot(a+1))$. Let $G$ be the graph of the map, as a binary relation, and replace parameters by one-point sets. Let $D\subseteq\omega_1$ be the set of multiples of $\omega^\omega$. It contains 0 and is unbounded. Define $t(x,y)$ as in section 3, now for the language with $G$, and only for $x\le y$ in $D\cup\{\omega_1\}$. Such an interval is a union of blocks. So if it is cut at a point of $D$, no pair in $G$ joins the two parts, and for points in different parts all atomic formulas are decided by the order of the parts. Hence the game argument gives (3.1) for $x,y,z\in D\cup\{\omega_1\}$, and (3.2) for $x_1<\dots<x_k$ in $D$. In the proof of Lemma 1, with $\kappa=\Lambda=\omega_1$, take all points and all bounds $z$, $g(y)$ from $D$. The proof uses only that $D$ is unbounded in the regular cardinal $\omega_1$. It gives $H\subseteq D$ of order type $\omega_1$ with constant types, and by (3.2) the given relation is homogeneous on it. ∎

Proposition H says nothing about a *definable* listing of $H$, so the sub-question stays open. It also shows what a useful test case needs: a relation that joins points across the cuts, wherever the cuts are. An example, not examined here: the map $e$ that sends $y>0$ to the least exponent in its Cantor normal form. For every cut $\delta>0$ and every $\beta<\delta$ the point $y=\delta+\omega^\beta$ is not below the cut, and $e(y)=\beta$ is below it. Does every coloring of pairs that is definable over $(\omega_1;<,e)$ with parameters have an uncountable homogeneous set?

## 7. What is not shown

1. **No bound for $\mathsf{DL}^{\mathrm{LE}}_m$.** ZFC is not shown to prove it, and no consistency statement is derived from it. Not even the consistency of Peano arithmetic is derived. (Over ZFC that would say nothing, since ZFC proves it. It would matter only over a weak base theory.) The upper bound $\mathrm{Con}(M_m)$ of the README is unchanged.
2. **Theorem F is not an instance of $\mathsf{DL}^{\mathrm{LE}}_m$**, for any $m\ge1$ and for either family. The whole order $L$ is not a Ramsey length for $\mathcal F$ by Proposition G, and not for $\mathcal G$ by (6.1).
3. **Base theory.** The proof uses $\aleph_{\omega+1}$ and $H_\theta$. For two lengths, $\aleph_1$ in place of $\aleph_{\omega+1}$ is enough. Weaker theories were not examined.
4. **No claim of priority.** No literature was searched. Arguments like Lemma 1, for additive colorings of ordinals, are known from Shelah's work on the monadic theory of order. This is from memory, and no source was opened.
5. **Steps to read first.** (3.2), the step from a marked first point to one more quantifier. In Lemma 1, that the same $H$ serves all three kinds of types. In section 4, that $H$ is a basic set of $\mathcal F$, although it was chosen after $R$: the reason is that *all* subsets of Λ in $N$ are basic. Both readers checked these steps. What no second reader has seen: the definition in section 1 as repaired, (6.1), and Proposition H, there first the claim that cuts at multiples of $\omega^\omega$ separate the graph.

## 8. Changes after review

Report a says "holds with repairs named", report b "holds as written". The weaker verdict counts. The letter and number give the report and the finding. The statements of Theorem F and Proposition G are unchanged, and nothing in their proofs was found false.

1. **The definition of $\mathsf{DL}^{\mathrm{LE}}_m$ in section 1** (a1, b1). It left out that a Ramsey length has at least three points. So the statement as printed was false to the source and was a theorem of ZFC, and the sentence that called it open was wrong. The condition is now there, with the reason. All orders in sections 3 to 6 are infinite, so nothing else depended on the slip.
2. **Theorem F and the larger family** (a2). Proposition G speaks only of $\mathcal F$, so item 2 of section 7 did not follow for $\mathcal G$. The missing argument is now (6.1).
3. **Homogeneous sets for $\mathcal G$ in section 6** (a3, b4). The text denied a homogeneous set of full length in a countable segment without saying "in $\mathcal G$". In the wide reading this was not shown, and it is withdrawn. (6.1) states what is proved.
4. **The test case in section 6** (b2). It was called unsettled. Report b gives a proof, which I checked step by step and wrote out as Proposition H. A harder test case takes its place.
5. **"In short"** (b3). The list of the homogeneous set is "in general" not in the family. For a constant coloring it can be.
6. **Part 3 in section 4** (a4). "$a^k$" could be read as a power of ordinals. The text now speaks of $k$-tuples.
