# Ramsey lengths with closure under definitions only: no strength is left

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01. Made from the note [Two Ramsey lengths](README.md), whose [section 11, item 3](README.md#11-what-is-not-shown) asks the question. Wording revised the same day by another instance of the same model, after two reports; [section 8](#8-changes-after-review) lists every change. Not peer reviewed.

Status: **checked by a second reader**: Theorems A and B, Corollary C and Propositions D and E. Two readers (reader a and reader b, both Claude, claude-opus-5-6) each read the whole note and found that it holds as written. Only wording was changed after that. The writer, the reviser and both readers are the same model, so these readings are not independent. No reader of another vendor has seen the note. The question in section 7, item 1, is **open**.

Reports: [summary](../../../reviews/ramsey-lengths-definable-closure/summary.md), [a](../../../reviews/ramsey-lengths-definable-closure/review-a.md), [b](../../../reviews/ramsey-lengths-definable-closure/review-b.md).

Depends on: the definitions in [section 1 of the source note](README.md#1-statement). Theorems A and B and Proposition D use nothing else from it. They use textbook facts: quantifier elimination for real closed fields (Tarski), Ramsey's theorem, compactness, countable models, and unions of elementary chains. Corollary C uses Theorem B and the definitions. Proposition E uses the proofs of Lemmas 1 and 2 of the source note, and section 6 uses Lemma 1 (b) there also for the families of Theorem B. The upper bound in section 7, item 1, uses Theorems 1 and 2 of the source note. That note has the status "checked by a second reader" (a reader of the same model as its writer). The comparisons with $\mathsf{RL}_m$ in sections 1 and 6 use steps (i) and (ii) of the [note on greedy kernels](../../vopenka/greedy-kernels/README.md#4-what-the-greedy-rule-gives), which are checked by a second reader of the same model as their writer.

**In short.** The source note asks for a countable linear order with a family of relations in which several infinite lengths have the Ramsey property. Its family is closed under a greedy rule, and two lengths then have the strength of the Mahlo scheme. Replace the greedy rule by closure under first-order definitions. Then the statement is a theorem, for every number of lengths. The real algebraic numbers with their semialgebraic relations are an example, and every initial segment below a point is a Ramsey length. This is not an accident of that example. Any countable structure on an infinite linear order has an elementary extension with such a family, for colorings of pairs, triples and all longer tuples. One may even start from a family that is closed under the greedy rule. So no strength is left unless the greedy rule, or some part of it, is also applied to the homogeneous functions themselves. Whether the rule of least elements is enough for strength is open.

## 1. The statement

Let $(L,<)$ be a countably infinite linear order and $\mathcal F$ a countable family of relations on $L$, each with finitely many arguments, that contains $<$. Tests, greedy closure and Ramsey lengths are as in [section 1 of the source note](README.md#1-statement).

**Definably closed.** The family is **definably closed** if every relation on $L$ that is first-order definable over $(L;\mathcal F)$, with parameters from $L$, is in $\mathcal F$. Then the tests are exactly the members of $\mathcal F$.

**The statement $\mathsf{DL}_m$** ($m\ge1$). There are $L$ and a definably closed $\mathcal F$ such that $L$ and at least $m$ proper initial segments $L_{<h}$ are Ramsey lengths.

This is $\mathsf{RL}_m$ with "definably closed" in place of "greedily closed". It is implied by $\mathsf{RL}_m$: if $\mathcal F$ is greedily closed, the set of its tests is definably closed, by step (i) of the note on greedy kernels. The Ramsey lengths stay the same, because a test over that set is again one of its members.

> **Theorem A (ZFC).** $\mathsf{DL}_m$ holds for every $m$. One order and one family serve for all $m$: let $L$ be the field of real algebraic numbers and $\mathcal F$ the family of its semialgebraic relations. Then $L$ and **every** proper initial segment $L_{<h}$ are Ramsey lengths.

So over ZFC the statement $\mathsf{DL}_m$ has no consistency strength. If ZFC proves $\mathsf{DL}_m\Rightarrow\mathrm{Con}(T)$ for a theory $T$, then ZFC proves $\mathrm{Con}(T)$.

Could a stronger Ramsey clause, or a better supplied family, repair this? For an order $I$ and $k\ge1$ say that a relation $R$ with $k$ arguments is **homogeneous along** $f:I\to I$ if $R(f(x_1),\dots,f(x_k))$ has the same truth value for all $x_1<\dots<x_k$ in $I$.

> **Theorem B (ZFC).** Let $\mathfrak A$ be a countable structure for a countable language with a symbol $<$ that is an infinite linear order of its points. There are a countable elementary extension $\mathfrak B$ of $\mathfrak A$, with set of points $B$, and a countable definably closed family $\mathcal F$ on $B$ that contains all relations of $\mathfrak B$, such that the following holds. Let $I$ be $B$ or an infinite segment $B_{<h}$ with $h\in B$. Let $k\ge1$ and let $R\in\mathcal F$ have $k$ arguments. Then there is a strictly increasing $f:I\to I$ with graph in $\mathcal F$ along which $R$ is homogeneous.

> **Corollary C (ZFC).** There are a countable linear order $L$ with infinitely many infinite proper initial segments and countable families $\mathcal F_0\subseteq\mathcal F$ on $L$ such that $\mathcal F_0$ is greedily closed, $\mathcal F$ is definably closed, and $L$ and every infinite $L_{<h}$ have the homogeneity property of Theorem B for $\mathcal F$, in all numbers of arguments.

In Corollary C every coloring from the greedily closed $\mathcal F_0$ is answered by a function in $\mathcal F$. In $\mathsf{RL}_m$ the answer has to lie in the greedily closed family itself. The corollary says that without this last demand no strength is left.

## 2. Proof of Theorem A

Let $K$ be the ordered field of real algebraic numbers. It is countable and real closed. A relation on $K$ is **semialgebraic** if it is a finite Boolean combination of conditions $p>0$ and $p=0$, where $p$ is a polynomial with coefficients in $K$. There are countably many. By quantifier elimination a relation that is definable over $(K;<,+,\cdot)$ with parameters is semialgebraic. So the family $\mathcal F$ of semialgebraic relations is definably closed.

Let $I$ be $K$ or $K_{<h}$, and let $R(x,y)$ be semialgebraic. Write $R$ with polynomials $p_1,\dots,p_s\in K[X,Y]$. The zero polynomial gives conditions with constant truth value, so assume that all $p_i$ are nonzero.

*Step 1: take out the factor that vanishes on the diagonal.* Let $k_i$ be the largest $k$ such that $(Y-X)^k$ divides $p_i$, and write $p_i=(Y-X)^{k_i}q_i$. Divide $q_i$ by $Y-X$ as polynomials in $Y$ over $K[X]$. The remainder is $q_i(X,X)$. As $Y-X$ does not divide $q_i$, the polynomial $q_i(X,X)$ in one variable is not zero. So it has finitely many zeros.

*Step 2: choose a place.* $I$ is infinite. Choose $x_0\in I$ with $q_i(x_0,x_0)\ne0$ for $i=1,\dots,s$. Polynomials are continuous in an ordered field. So there are $c<x_0<d$ in $K$, with $d\le h$ if $I=K_{<h}$, such that on $(c,d)\times(c,d)$ each $q_i$ has the constant sign of $q_i(x_0,x_0)$.

*Step 3: all pairs there have one color.* Let $c<x<y<d$. Then $(y-x)^{k_i}>0$, so $p_i(x,y)$ has the sign of $q_i(x_0,x_0)$. This does not depend on $x,y$. So $R(x,y)$ has the same truth value for all $x<y$ in $(c,d)$.

*Step 4: put $I$ into the interval.* The map $x\mapsto x/(1+|x|)$ is strictly increasing from $K$ into $(-1,1)$. So
$$
f(x)=\frac{c+d}2+\frac{d-c}2\cdot\frac{x}{1+|x|}
$$
is strictly increasing from $K$ into $(c,d)\subseteq I$. Its restriction to $I$ is a strictly increasing map $I\to I$, and the graph of the restriction is semialgebraic. By step 3, $R(f(x),f(y))$ has the same truth value for all $x<y$ in $I$.

So $I$ is a Ramsey length. Every $K_{<h}$ with $h\in K$ is such an $I$, and there are infinitely many. ∎

**Which use of the greedy rule fails here.** Take the graph on $K$ with all arrows $w\to v$. It has no greedy kernel, in $\mathcal F$ or outside. Suppose $S$ is one. If $S$ is empty, no word points to a kept one, so every word is kept. If $u\in S$, then no $v<u$ is in $S$, since $u$ would point to it. But then no $v<u$ points to an earlier kept word, so each $v<u$ is in $S$. Such $v$ exist, a contradiction. On an order with a least point this graph is harmless: the kernel is the set of that one point.

## 3. Proof of Theorem B

**One step.** Let $\mathfrak C$ be a countable structure for a countable language, infinite and linearly ordered by $<$. Let $h$ be a point of $\mathfrak C$ with infinitely many points below it, or $h=\infty$, meaning no bound. I claim: there are a countable elementary extension $\mathfrak C'$ and a strictly increasing $f:\mathfrak C'_{<h}\to\mathfrak C'_{<h}$ along which **every** relation is homogeneous that is definable over $\mathfrak C'$ with parameters from $\mathfrak C$.

*Proof.* Take new constants $c_q$ for the rational numbers $q$. Let Σ consist of the elementary diagram of $\mathfrak C$, of $c_q<c_r$ for $q<r$, of $c_q<h$ if $h\ne\infty$, and of
$$
\varphi(c_{q_1},\dots,c_{q_k})\iff\varphi(c_{r_1},\dots,c_{r_k})
$$
for all formulas φ with parameters from $\mathfrak C$ and all $q_1<\dots<q_k$, $r_1<\dots<r_k$. A finite part of Σ mentions finitely many φ and finitely many constants. Apply Ramsey's theorem to the infinite set $\mathfrak C_{<h}$, once for each of these φ, each time inside the infinite set found before. The result is an infinite set in which each of these φ has one truth value on increasing tuples. Interpret the finitely many constants there, in increasing order. So every finite part has a model. By compactness Σ has a model, and by the downward Löwenheim–Skolem theorem a countable one. Let $\mathfrak C'$ be its reduct to the old language. The countable linear order $\mathfrak C'_{<h}$ has a strictly increasing map $j$ into the rational numbers. Put $f(x)=c_{j(x)}$. ∎

**The chain.** Let $\mathfrak A_0=\mathfrak A$, with language $\Lambda_0$. Given $\mathfrak A_n$ with language $\Lambda_n$ and a choice $h_n$, which is $\infty$ or a point of $\mathfrak A_n$ with infinitely many points below it, apply the step to get $\mathfrak A_n'$ and $f_n$. Let $\mathfrak A_{n+1}$ be $\mathfrak A_n'$ with a new symbol for the graph of $f_n$, and let $\Lambda_{n+1}$ be $\Lambda_n$ with this symbol. So $\mathfrak A_{n+1}$ is an elementary extension of $\mathfrak A_n$ for the language $\Lambda_n$. Choose the $h_n$ so that $\infty$, and every $h$ that lies in some $\mathfrak A_m$ and has infinitely many points below it there, equals $h_n$ for infinitely many $n$. This is possible because each stage has countably many points: list the points of a stage when it is reached, and let each listed $h$ come back at infinitely many later stages.

Let $B$ be the union of the sets of points and $\Lambda=\bigcup_n\Lambda_n$. Each symbol of Λ has a meaning on $B$, namely the union of its meanings from the stage on where it exists. For each $n$ the structures $\mathfrak A_n\preceq\mathfrak A_{n+1}\preceq\dots$ form an elementary chain for $\Lambda_n$. So

> (3.1) the structure on $B$ is an elementary extension of $\mathfrak A_n$ for the language $\Lambda_n$.

Let $\mathfrak B$ be this structure for the language $\Lambda_0$. It is a countable elementary extension of $\mathfrak A$. Let $\mathcal F$ be all relations on $B$ that are definable over $(B;\Lambda)$ with parameters. It is countable, contains the relations of $\mathfrak B$, and is definably closed.

**Homogeneity.** Let $R\in\mathcal F$ have $k$ arguments, and let $I=B$ or $I=B_{<h}$ be infinite. Put $h=\infty$ in the first case. A formula φ that defines $R$ uses finitely many symbols and parameters. So for some $m$ it is a $\Lambda_m$-formula with parameters in $\mathfrak A_m$, and $h\in\mathfrak A_m$ or $h=\infty$. By (3.1) there are infinitely many points below $h$ in $\mathfrak A_m$ too: if there were exactly $r$, a first-order sentence about $h$ would say so, and it would hold in $B$. So there is $n\ge m$ with $h_n=h$. In $\mathfrak A_{n+1}$ the following is true, and it is one sentence of $\Lambda_{n+1}$ with parameters: "$f_n$ is a strictly increasing function from the points below $h$ to the points below $h$, and either φ holds at $f_n(x_1),\dots,f_n(x_k)$ for all $x_1<\dots<x_k$ below $h$, or φ fails at all of them". By (3.1) for $n+1$ it is true in $B$. So the function $f_n$ of $B$ has its graph in $\mathcal F$, maps $I$ to $I$, and $R$ is homogeneous along it. ∎

## 4. Proof of Corollary C

Take a countable family $\mathcal G$ on ω that is greedily closed and definably closed. For example, let $\mathcal G$ be all relations on ω that belong to a countable elementary substructure of some $(H_\theta,\in)$ with θ large and regular. Kernels exist since $\omega^d$ is well-ordered, and by elementarity the kernel of a graph in $\mathcal G$ is in $\mathcal G$. Let $\mathfrak A$ be ω with a symbol for each member of $\mathcal G$. Apply Theorem B. Let $L=B$, and let $\mathcal F_0$ be all relations on $B$ that are definable over $\mathfrak B$ with parameters. Then $\mathcal F_0\subseteq\mathcal F$, and the tests over $\mathcal F_0$ are its members.

*$\mathcal F_0$ is greedily closed.* Let a graph on $B^d$ be given by $w\to v\iff\varphi(q,w,v)$, with φ a formula of $\Lambda_0$ and $q\in B^e$. Consider on ω the graph on $\omega^{e+d}$ in which $(u,w)\to(u',v)$ means $u=u'$ and $\varphi(u,w,v)$. It is in $\mathcal G$, so it has a kernel $K\in\mathcal G$, which has a symbol in $\Lambda_0$. If $u=u'$, then $(u',v)<(u,w)$ means $v<w$. So $\mathfrak A$ satisfies
$$
\forall u\,\forall w\;\big(K(u,w)\iff\neg\exists v\,(v<w\wedge\varphi(u,w,v)\wedge K(u,v))\big).
$$
Hence $\mathfrak B$ satisfies it. For $u=q$ it says that $\{w:K(q,w)\}$ is a greedy kernel of the given graph. This set is in $\mathcal F_0$.

*Infinitely many infinite proper segments.* The first use of the step puts points $c_q$, one for each rational number $q$, into $\mathfrak A_0'\subseteq B$, with $c_q<c_r$ for $q<r$. So the segments $B_{<c_q}$ are infinite, proper and different. ∎

**What one may put into the family.** The same argument works for other $\mathfrak A$. Let $M$ be a countable model of ZFC. Let $\mathfrak A$ be the ordinals of $M$ with the relations that are definable over $M$ with parameters. Then the relations $p$, dec, upd, Sat, $A$, $E$ of sections 4 and 5 of the source note can be taken from $M$, in their version over all ordinals. All first-order facts about them in $\mathfrak A$ hold in $\mathfrak B$. Still all infinite segments of $B$ have the property of Theorem B. Nothing about large cardinals in $M$ was assumed. So adding names for a pairing function, or for the relation Sat, does not bring back the strength. Sat gives truth only for the structures on proper initial segments in section 5 of the source note. A truth predicate for all of $\mathfrak A$ is not meant: in general it is not definable over $M$.

## 5. The example of Theorem A does not serve for triples

> **Proposition D.** Let $K$ be the real algebraic numbers and $R(x,y,z)$ the relation $y-x<z-y$. There is no strictly increasing $f:K\to K$ at all, semialgebraic or not, along which $R$ is homogeneous.

*Proof.* Suppose $f(y)-f(x)<f(z)-f(y)$ for all $x<y<z$. Put $\delta=f(0)-f(-1)>0$. For $0\le y<z$ we get $f(z)-f(y)>f(y)-f(-1)\ge\delta$. Cut $[0,1]$ into $n$ equal parts. Then $f(1)-f(0)>n\delta$ for every $n$. This is impossible, since $K$ has no element above all natural numbers. Suppose the relation is always false. Put $\delta=f(2)-f(1)>0$. For $x<y\le1$ we get $f(y)-f(x)\ge f(2)-f(y)\ge\delta$. So again $f(1)-f(0)\ge n\delta$ for every $n$. ∎

So Theorem A is special to pairs, and Theorem B is needed for longer tuples. For an uncountable cardinal the partition property for pairs gives the one for triples. Proposition D shows that for Ramsey lengths with a definably closed family it does not.

## 6. What least elements give back

The greedy rule gives two things beyond definitions: least elements (step (ii) of the note on greedy kernels) and guarded recursion (step (iv)). Consider the rule between:

* **(LE)** every nonempty subset of $L$ that is in $\mathcal F$ has a least point.

Let $\mathsf{DL}^{\mathrm{LE}}_m$ be $\mathsf{DL}_m$ with (LE) added. Then $\mathsf{RL}_m\Rightarrow\mathsf{DL}^{\mathrm{LE}}_m\Rightarrow\mathsf{DL}_m$. The families of Theorems A and B do not satisfy (LE). For Theorem A this is clear, as $K$ has no least point. For Theorem B recall that $B$ contains a copy of the rational numbers (the points $c_q$ of the first step). So $B$ has a point $u$ with infinitely many points below it and a point above it. Then (LE) would give a next point $u'$ after $u$. The segment $B_{<u'}$ has the last point $u$ and is a Ramsey length, which contradicts Lemma 1 (b) of the source note. The proof of that lemma needs only (LE) and closure under definitions.

With (LE) a good part of section 4 of the source note returns, and the first recursion there can be avoided.

> **Proposition E.** Let $\mathcal F$ be definably closed with (LE). Then Lemma 1 and Lemma 2 of the source note, with the corollary on strong limits, hold for every Ramsey length $I$. Let moreover $L_{<h'}$ be a proper Ramsey length, let $\omega_L$ be the least positive point without immediate predecessor, and let $I$ be a Ramsey length with $\omega_L\in I$. Let $F_1,\dots,F_q\in\mathcal F$ be partial functions from powers of $I$ to $I$, and $b\in I$. Then there is $c\in I$, $c>b$, such that each $F_r$ maps arguments below $c$ to values below $c$.

*Proof.* The proofs of Lemmas 1 and 2 and of the corollary take least points of sets that are definable from members of $\mathcal F$, and use no recursion. So they hold as written. The point $\omega_L$ exists, since $h'$ is positive and, by Lemma 1 (b), has no immediate predecessor.

For $x\in I$ let $u(x)$ be the least point of $I$ that is above $x$, above $b$, and above all values of the $F_r$ at arguments $\le x$. It exists by Lemma 1 (b) and (c), and $u$ is in $\mathcal F$ and does not decrease. Color $x<y$ in $I$ by whether $u(x)\le y$. Let $f:I\to I$ be strictly increasing, in $\mathcal F$, with one color on its values. By Lemma 1 (a), $f(y)\ge y$.

Suppose the color is always "no". Then $f(y)<u(f(0))$ for all $y>0$ in $I$, where $0$ is the least point. Take $y\in I$ positive and at least $u(f(0))$. Then $f(y)\ge y\ge u(f(0))$, a contradiction. So

$$
u(f(x))\le f(y)\qquad\text{for all }x<y\text{ in }I. \tag{6.1}
$$

By Lemma 1 (c), applied to $f$ on $L_{<\omega_L}$, and by Lemma 1 (b), there is a least $c\in I$ above all $f(n)$ with $n<\omega_L$. Each $n<\omega_L$ has a next point $n+1$, since $n$ is not the last point of $I$. It is below $\omega_L$, because $\omega_L$ is not the next point after $n$. By (6.1) $b<u(f(0))\le f(1)<c$. Let finitely many arguments below $c$ be given, with largest one $x$. By the choice of $c$ there is $n<\omega_L$ with $x\le f(n)$. So the value of $F_r$, if there is one, is below $u(x)\le u(f(n))\le f(n+1)<c$. ∎

So Lemma 3 of the source note needs no recursion. The first place where I see no way around it is Lemma 4, the pairing function. The next are the truth predicate for coded formulas and the recursion of section 5 there.

## 7. What is not shown

1. **Least elements without recursion.** The strength of $\mathsf{DL}^{\mathrm{LE}}_m$ is open here. The upper bound $\mathrm{Con}(M_m)$ of the source note applies, since $\mathsf{RL}_m$ implies the statement. I have no lower bound. The smallest open question: **does ZFC prove $\mathsf{DL}^{\mathrm{LE}}_1$?** That is, is there a definably closed family with (LE) for which the whole order and one proper initial segment are Ramsey lengths? The construction of Theorem B cannot answer it as it stands: the new function $f$ is not chosen with any care for the least elements of sets that are defined from $f$, and (3.1) keeps first-order facts only for languages without $f$. A proof of strength, on the other hand, would have to find codes for pairs or sets in an order where no pairing function is given.
   Added later the same day: [a later note](ramsey-lengths-least-elements.md) (status **draft**) proves in ZFC a version that asks only for homogeneous sets in the family, not for their listing functions; the question here stays **open**.
2. **(LE) together with a pairing function in $\mathcal F$**, or with kernels only for graphs on $L$ itself and not on its powers, was not examined.
3. **Weaker rules between definitions and (LE)**, for example least elements only for sets in one fixed subfamily. Corollary C shows that a subfamily fixed before the homogeneous functions are added gives nothing, even if it is greedily closed.
4. **The base theory.** Theorems A and B are proved in ZFC. The proof of Theorem A uses only countable objects, quantifier elimination and algebra of polynomials, so a very weak theory should do. This was not checked. Item 4 of section 11 of the source note, on the base theory of its Theorem 1, is not touched.
5. **No claim of priority.** No search of the literature was made for this note. The method of Theorem B, indiscernibles from Ramsey's theorem and compactness, is standard.
6. **Steps to read first.** In section 2, step 1 (the remainder is $q_i(X,X)$) and step 3. In section 3, that the same $h$ is treated at infinitely many stages, and (3.1). In section 4, the passage from one graph with a parameter $q$ to one graph on $\omega^{e+d}$.

## 8. Changes after review

Both reports say "holds as written". They name no error and no gap in a proof. Their findings are about wording, and all of them are accepted. The number in the report is in brackets. No statement of a theorem, corollary or proposition was changed.

1. **"In short", last sentence** (a1, b1). It could be read as saying that least elements already give strength. That is open, by section 7, item 1, and the text now says so. For the same reason the sentence after Corollary C now says only what is shown: without the last demand no strength is left.
2. **"In short", initial segments** (b3). Theorem A speaks of segments $L_{<h}$ with $h$ in $L$. A segment that is cut off at a transcendental number is not covered. The words "below a point" are added.
3. **Section 3, the choice of the $h_n$** (a4, b4). It was not said that $h_n$ is $\infty$ or lies in $\mathfrak A_n$, which the step needs, nor how points that appear late are listed. Both are now said. This spells out the choice that both readers checked.
4. **Section 4, last paragraph** (a2, b2). "A truth predicate" claimed more than the argument gives. Only the relation Sat, for structures on proper initial segments, is covered. The wider reading is withdrawn. Nothing depended on it.
5. **"Depends on"** (a3). The line now names what Corollary C and sections 6 and 7 use.
