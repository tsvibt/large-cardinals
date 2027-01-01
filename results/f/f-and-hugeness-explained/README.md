> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-and-hugeness-explained, commit fd8a8a8af980, path jobs/2026-12-27-f-and-hugeness-explained/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 8 links remapped, 1 private link replaced by a link to the imported draft, mention of an unpublished PDF version cut. Not peer reviewed.

# F, hugeness and the Laver tables

27 December 2026

## F and full-domain triples

**Definition of F.** For every $k\in\mathbb N$ there must exist a finite set $A$, a binary operation $\ast$ on $A$, an element $e\in A$ and a set of $k$ marked levels as follows. For all $x,y,z\in A$ require

$$
e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$

Write $L_x(y)=x\ast y$. Require $x\preceq y\iff L_x^3(y)=e$ to be a total preorder. Its equivalence classes under mutual comparison are the *levels*. Write $\delta(x)$ for the class of $x$ and $\infty=\delta(e)$. Mark $k$ distinct levels strictly below $\infty$.

**1. Triples.** For each three marks $a\lt b\lt c$ there exists an $x\in A$ with

$$
\big(\delta(x),\,\delta(x*x),\,\delta(x*(x*x))\big)=(a,b,c).
$$

**2. Full domain.** For each four marks $a\lt b\lt c\lt d$ there exists an $x$ witnessing the first three as above and satisfying

$$
\forall y\in A\qquad \delta(y)<c\ \Longrightarrow\ \delta(x*y)<d.
$$

The witness may depend on the quadruple. Rule 1 also covers triples ending at the last mark.

### In plain English

Build a multiplication table where each row is a function. Reading row $e$ returns the column label, every row sends $e$ to $e$, and applying a row to a product gives the product of the two outputs. Rank the labels by a three-step test. Label $x$ ranks at or below $y$ if using row $x$ three times starting at $y$ ends at $e$. These comparisons must give a consistent ranking, allowing ties.

Mark as many ranks as requested below the top. Pick any three marks in order. You must be able to start with a label on the first mark and use its own row twice, reaching the second mark and then the third. If you also pick a fourth mark, you must be able to choose a row for those same two steps that sends *every* input below the third mark to somewhere below the fourth. That includes the unmarked ranks.

### Two rows that agree on the triple

In a 45-label example the ordinary levels are numbered $0$ through $7$. Mark $0,1,3,7$. Both rows below start at level $0$ and follow $0\to1\to3$. The entries shown are output levels.

| Input level | **0** | **1** | 2 | **3** | 4 through **7** | Test at 2 |
|---|---:|---:|---:|---:|---:|---|
| Row 65551 | 1 | 3 | **4** | $\infty$ | $\infty$ | $4\lt 7$ |
| Row 129039 | 1 | 3 | **$\infty$** | $\infty$ | $\infty$ | Fails |

The decisive input is the unmarked level $2$. The first row sends it to $4$, below the fourth mark $7$. The second reaches the top one input too soon. The table needs just one successful witness for these four marks. [The example below](#reproducing-the-example) gives the construction and the other three triples.

[Project definition](../full-domain-triples/README.md#the-finite-question) · [Worked example](../full-domain-triples/drafts/huge-P-variants.md)

## Why the gaps between marks matter

### How a row can act on another row

In a familiar setting, a function $j$ acts on points. If it can also act on a function $h$ by moving its graph, write the resulting function as $j\ast h$. On points in the image of $j$ we expect

$$
(j*h)(j(t))=j(h(t)).
$$

Indeed, the pair $(t,h(t))$ on the old graph becomes $(j(t),j(h(t)))$ on the new graph. For elementary embeddings one can apply this idea to appropriate set-sized restrictions. In the classical rank-into-rank setting this operation is called *application*.

A row of an F-table does exactly this for the other rows. Left distributivity, with $z$ as the input, reads

$$
L_{x*y}\big(L_x(z)\big)=L_x\big(L_y(z)\big).
$$

So if $y$ sends $z$ to $w$, then $x\ast y$ sends $x\ast z$ to $x\ast w$. This explains why the problem needs a multiplication table. A list of unrelated increasing maps could realize the marked jumps without having to supply the transported rows.

### The first point moved

The order comes from multiplication alone. Every row respects ties, so we can define a map on levels by $f_x(\delta(y))=\delta(x\ast y)$. The three-step test has useful consequences, [proved below](#why-levels-behave-like-critical-points). For a row $x\ne e$,

- $f_x$ fixes all levels below $\delta(x)$ and raises every ordinary level at or above $\delta(x)$.
- $f_x$ is strictly increasing until it reaches $\infty$, where it stays.
- Three applications send exactly the levels at or above $\delta(x)$ to $\infty$.

Thus $\delta(x)$ is the first level moved by the row. This is the finite counterpart of an embedding's *critical point*, the least ordinal moved. The identity $\delta(x\ast y)=f_x(\delta(y))$ says that acting on a row moves its critical point along with it.

### What the fourth mark buys

A triple witness necessarily follows $a\to b\to c\to\infty$. The row can never give an ordinary value at $c$. Full domain means that it still gives ordinary values all the way up to $c$, with the sharper bound $d$ on those values. In consecutive numbering, the only extra test is $f_x(c-1)\lt d$.

Now take *any* level $i\lt b$. Since $f_x(b)=c$ is ordinary, strict increase and full domain give

$$
i<b\quad\Longrightarrow\quad f_x(i)<c\quad\Longrightarrow\quad f_x^2(i)<d.
$$

A whole configuration of levels below $b$ can therefore be moved twice, with distinct levels staying distinct. The table law carries its rows and their relationships along. This is the starting point for the proposed lower bound. The earlier triples-only question $P$ allows a row to stop just after $b$ and has a primitive recursive construction.

[Dougherty on application](https://arxiv.org/abs/math/9205202) · [The triples-only construction](../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md) · [Level laws](../full-domain-triples/reports/F-upper-bound-audit.md)

## What 2-hugeness supplies

A cardinal $\kappa$ is *2-huge* if there is an elementary embedding $j:V\to M$ into a transitive class, with critical point $\kappa$, satisfying the following closure condition. Set $\kappa_0=\kappa$ and $\kappa_{i+1}=j(\kappa_i)$. Require

$$
{}^{\kappa_2}M\subseteq M.
$$

Elementarity means that $j$ preserves truth with the parameters moved by $j$. Closure means that every $\kappa_2$-long sequence of members of $M$ made in the ambient universe is in $M$. Ordinary hugeness asks for closure at $\kappa_1$. We use the usual set-coded formulation of these hypotheses.

### Why four points appear

Consider the action of $j$ up to and including input $\kappa_2$. It exhibits

$$
\kappa_0\xrightarrow{\ j\ }\kappa_1\xrightarrow{\ j\ }\kappa_2\xrightarrow{\ j\ }\kappa_3.
$$

Even a much weaker embedding moves these four ordinals. What costs closure is making the whole action, including what it does to other rows, available *inside* $M$.

The intermediate finite assertion $Q$ changes the comparison exponent from three to four and asks that every marked quadruple occur as the first four levels of a row's orbit from its own level. Here is the strategy of the project's upper-bound proof.

### How one embedding gives arbitrarily many marks

**Encode the action.** The proof first works in an auxiliary algebra. Its elements record increasing maps and, recursively, how they act on smaller elements. The relevant family through input $\kappa_2$ has size at most $\kappa_2$. Closure puts the entire graph $u\mapsto j(u)$ on that family in $M$. This graph supplies a new row there with the four displayed points.

**Extend and reflect.** Suppose a list of $n$ marks ends in $\kappa_0,\kappa_1,\kappa_2$ and has rows for every four consecutive marks. For $n=3$ this is automatic. Inside $M$, retain the old list and its rows and append $\kappa_3$. The new row handles the only new quadruple. The last three marks are now $j(\kappa_0),j(\kappa_1),j(\kappa_2)$. By elementarity, back in $V$ a list of length $n+1$ exists ending in the original three marks. Repeat with the same $j$.

**Extract a finite table.** Truncate each row just after its fourth point. The auxiliary algebra has the special property that finitely many generators produce a finite subalgebra. Transporting overlapping quadruples supplies every increasing quadruple. This gives $Q$.

### Cut off the fourth point

If $z$ realizes $a\to b\to c\to d$, then $f_z(i)\lt d$ whenever $i\lt c$. Cut outputs at $d$, sending $d$ and everything higher to $\infty$. The triple survives, as does the entire inequality below $c$. This is precisely F's second rule. One spare mark handles triples ending at the last retained mark. [The finite proof](#how-to-cut-a-four-point-trajectory-inside-a-table) shows how to carry out the cut using multiplication itself.

[Upper proof and review, §§ U1–U4](../full-domain-triples/reports/F-upper-bound-audit.md) · [Hu, §14 on n-hugeness](https://hexagonmath.org/pdf/2612.03816v1#page=39)

## F and the Laver period principle

### One row of a prescribed table

The classical Laver table $A_n$ on residues modulo $2^n$ is uniquely specified by left distributivity and $a\ast 1=a+1\bmod 2^n$. Read the columns in the order $1,2,\ldots,2^n$, writing $0$ for the last residue. In $A_2$ the first row reads $2,0,2,0$. Its least period is $2$. In general, write $p_n$ for this first-row period. Then

$$
\mathsf{LT} \quad\equiv\quad \forall k\in\mathbb N\ \exists n\ge 1\quad p_n\ge 2^k.
$$

The same language of levels makes the comparison precise. Group nonzero residues by the exponent of $2$ dividing them, with $0$ at the top. A row has output zero exactly on multiples of its period. Since $p_n$ is a power of two, if $p_n=2^m$ the first row gives ordinary outputs on exactly the input levels $0,\ldots,m-1$.

**LT** asks that this initial segment grow without bound for the one distinguished row. Equivalently, its orbit starting at level $0$ can be arbitrarily long before reaching the top. Indeed, nonzero outputs retain their levels on passage to larger tables, so unbounded domains let us extend the orbit one step at a time. Conversely, a long strictly rising orbit needs many distinct inputs with ordinary outputs.

**F** allows the table to vary freely subject to its laws. Each row reaches the top in at most three steps from its own level. What grows is the number of marked levels on which *all* the prescribed short trajectories have to coexist with one another.

### Why the comparison is strict over Peano arithmetic

Write $H(n)$ for the existence of an $n$-huge cardinal. Put $S=\mathsf{ZFC}+H(2)$ and $T=\mathsf{ZFC}+\lbrace H(n):n=1,2,\ldots\rbrace$, with a separate axiom for each numeral. Write $R(U)$ for uniform arithmetic $\Sigma^0_1$ reflection, meaning that every concrete halting assertion proved by $U$ is true. Boyang Hu's Theorem A gives

$$
\mathsf{PA}\vdash\mathsf{LT}\ \longleftrightarrow\ R(T).
$$

The [upper proof](#what-2-hugeness-supplies) gives $S\vdash F$. F is a $\Pi^0_2$ sentence, $\forall k\,\exists w\,\mathrm{Check}(k,w)$, with a primitive recursive test. Uniformly in $k$ one obtains a proof in $S$ and hence in $T$ that the search for a witness halts. Reflection gives $\mathsf{PA}\vdash\mathsf{LT}\to F$.

Conversely, suppose $\mathsf{PA}$ proved $F\to\mathsf{LT}$. Then $S$ could prove $\mathsf{LT}$ and hence $R(T)$, which implies the consistency of $S$ itself. By Gödel's second incompleteness theorem, this is impossible if $S$ is consistent. This comparison only uses the upper proof and Hu's theorem.

### How close is F to hugeness?

A separate project draft proposes $\mathsf{PA}+F\vdash R(\mathsf{ZFC}+\text{an almost huge cardinal})$. Almost hugeness requires closure at every length less than $\kappa_1$. The lower argument remains provisional. It concerns arithmetic soundness. The exact strength of F is open.

> As of 27 December 2026 the upper proof has been reviewed on paper. Hu also gives $\mathsf{LT}\leftrightarrow R(\mathsf{ZF}+\mathsf{WA}_0)$ over PA for the Wholeness Axiom, with or without Choice.

[Hu, Theorem A and §3](https://hexagonmath.org/pdf/2612.03816v1#page=2) · [Comparison proof](../full-domain-triples/reports/F-upper-bound-audit.md#lt-comparison-and-limits) · [Almost-huge draft](../exact-structural-reflection/F-almost-huge.md)

## Finite proofs and example

### Why levels behave like critical points

Here $r=3$ or $4$ and $U_x=L_x^r$. Every endomorphism $T$ preserving $e$ satisfies $TL_x=L_{T(x)}T$, so it preserves the preorder and ties. Left translations are such endomorphisms. The top class is $\lbrace e\rbrace$ since $L_e$ is the identity.

Reflexivity gives $U_x(x)=e$. Therefore $U_xL_x=L_{U_x(x)}U_x=U_x$ and $U_x$ is idempotent. Also $a\preceq b$ iff $U_aU_b=U_a$, by transporting $b$ with $U_a$ in one direction and evaluating at $b$ in the other.

Suppose $a\prec b$. Let $w=U_b(a)$. Then $w\ne e$ and $U_b(w)=w$, hence $w\prec b$. This gives $U_w=U_wU_b=U_bU_a$. Evaluating at $a$ shows $w\preceq a$, and $U_a(w)=U_aU_b(a)=e$ gives $a\preceq w$. Thus $U_b$ fixes lower levels and sends all others to the top.

If $T(a)\ne e$, then $U_{T(b)}T(a)=T(w)\ne e$ because $w$ ties with $a$. Hence $T(a)\prec T(b)$. On a finite chain, strict increase up to the top forces each output to be at least its input. Since $f_x^r$ fixes every level below $\delta(x)$ and kills every level from $\delta(x)$ onward, $f_x$ itself fixes the former and raises the latter until the top.

### From consecutive marks to arbitrary quadruples

Suppose $w$ witnesses $(p,a,b,c)$ and $y$ witnesses $(a,b,c,d)$ on five increasing marks. Applying $y$, $y\ast y$ and $y\ast (y\ast y)$ separately to $w$ gives witnesses for $(p,b,c,d)$, $(p,a,c,d)$ and $(p,a,b,d)$. Each translation fixes everything below its first move. For any nonconsecutive quadruple insert a missing interior mark. The two overlapping quadruples have smaller span, so induction applies.

### How to cut a four-point trajectory inside a table

Start with a $Q$-table with at least $\max(4,k+1)$ marks. Retain the subalgebra $B=\lbrace t:L_t^3(t)=e\rbrace$. It is closed since every left translation preserves the defining test. For $t\in B$, $L_t^4=L_{L_t^3(t)}L_t^3=L_t^3$. Thus comparison on $B$ with exponent three is the old comparison.

For $z$ witnessing $a\to b\to c\to d$, take $v$ at level $d$, $U=L_v^4$ and $x=U(z)$. The orbit of $x$ is the $U$-image of the orbit of $z$, so $x\in B$ and the first three levels survive. For any $y\in B$ below $c$, $U(y)$ ties with $y$. Consequently

$$
\delta(x*y)=\delta(x*U(y))=\delta(U(z*y))=\delta(z*y)<d.
$$

Use the first $k$ marks. Each desired triple has a later original mark for the cut. This also shows that all retained marks are represented in $B$ for $k\ge3$. For smaller $k$ just thin a three-mark example.

### Reproducing the example

In $A_{17}$ close $\lbrace 0,15,130944\rbrace$ under multiplication, obtaining 46 labels. Delete $15$. The surviving valuation levels are $0,4,7,8,11,12,15,16$ and the top. Renumber them in order. Witnesses for the four triples of $0,1,3,7$ in lexicographic order are $65551,65295,255,240$. The table can be computed in descending order of nonzero rows via $a\ast (b+1)=(a\ast b)\ast (a+1)$, starting at $a\ast 0=0$ and using $0\ast b=b$.

[Finite reduction, §§ U3–U4](../full-domain-triples/reports/F-upper-bound-audit.md) · [Example code](../full-domain-triples/drafts/check-huge-variants.py)
