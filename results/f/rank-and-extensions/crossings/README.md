> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/crossings/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped, one internal link label reworded. Not peer reviewed.

# What a crossing costs in the rank-map approach to F

28 December 2026 · Paper proofs for review · [Previous notes](../README.md)

## Main results

The [one-map paper][I] left open whether replacing cofinal families by single selected maps lowers the reflection bound for the recursive union. **It does not.** This remains true even if the construction uses products as triple witnesses and takes quotients of subalgebras of arbitrary direct products of the usual rank-generated algebras.

At the same time, a single $D^-$ triple suffices for arbitrary finite complete bipartite graphs of first pairs, including consecutive edges among the sources. With all consecutive pairs present, the earlier noncrossing result is sharp for the rank construction at a least endpoint. The crucial obstruction is a path between the targets of crossing edges.

These are results about sufficient hypotheses and representations. We have no new unconditional lower bound on F, no proof of F from $D^-$ or huge, and no proof that F implies reflection for huge. The arguments are informal and have not been checked in Lean.

## Statements and proof order

**F.** In a finite nonempty left-distributive algebra require $e*x=x$, $x*e=e$ and a total preorder given by $x\le y$ iff $L_x^3(y)=e$, where $L_x(y)=x*y$. Let $\delta$ be quotient level and $x(\delta(y))=\delta(x*y)$. For $F(N)$ choose $N$ increasing ordinary levels below $\delta(e)$. Every marked $a<b<c$ requires a row $x$ with $\delta(x)=a$, $x(a)=b$, $x(b)=c$. For every further marked $d$ a witness must send all realized levels below $c$ below $d$. F asks for all finite $N$.

**Rank hypotheses.** A map for inaccessibles $a<b<c$ is elementary $u:V_r\to V_s$ between full ZFC ranks, with $b<r<c<s$, critical point $a$, $u(a)=b$ and $u(b)=c$. The condition $D^-(a,b,c)$ asks that for each $w<b$ some map satisfy $u(w)<r$. Write $D^-$ for existence of such a triple.

* $A(n)$ puts cofinal families on every triple of $n$ inaccessible marks, with a fixed image at any one prescribed input below the middle mark, and targets below the next mark after the endpoint whenever present. See [the earlier characterization](../spectrum.md). In particular $A(3)$ is equivalent to $D^-$.
* $I(n)$ asks for one map per triple with the two cutoffs and elementary substructures of [I §2][I]. The notation $I_G$ restricts this to first pairs that are edges of an ordered graph. Every later third mark still counts.
* $R(T)$ denotes uniform arithmetic $\Sigma^0_1$ reflection for $T$.

### 1. The comparison is sharp up to one mark

[Crossing](crossing.md) and [insertion](insertion.md) prove uniformly for $n\ge3$
$$
 \begin{aligned}
 A(n)&\Longrightarrow\exists D\ (V_D\models\mathrm{ZFC}+I(n+1)),\\
 I(n+1)&\Longrightarrow\exists c\ (V_c\models\mathrm{ZFC}+A(n-1)).
 \end{aligned}
$$
Thus at fixed indices the reflection principle for $I(n+1)$ lies strictly between those for $A(n)$ and $A(n-1)$ assuming consistency of the strongest theory. Passing to the recursive unions gives
$$
 \mathrm{PA}\vdash
 R(\mathrm{ZFC}+\{A(n):n\in\mathbb N\})
 \ \longleftrightarrow\
 R(\mathrm{ZFC}+\{I(n):n\in\mathbb N\}).
$$
The two unions prove the same theorems by uniform proof translations. The corresponding universal assertions are also equivalent in ZFC.

The short proof of the obstruction uses $p<q<t<b<c$ and maps $A:(p,t,b)$, $B:(t,b,c)$, $C:(q,b,c)$. If $s_C\le s_B$ then $B$ pulls back the tests supplied by $C$ to get $D^-(q,t,b)$. Otherwise $C$ pulls back the tests supplied by $B(A)$ to get $D^-(p,q,b)$. Either answer gives a triple below $c$. It also supplies one of $p,q$ to the family of good critical points at $b,c$. Counting over all pairs yields the theorem. This comparison explains why trying only the decreasing order of the heights also fails.

### 2. Where crossings work

[Open crossings](open-crossings.md) constructs arbitrary pairwise crossing matchings. [Complete bipartite graphs](bipartite.md) strengthens this to every cross edge from an initial block of sources to a final block of targets, with consecutive pairs among the sources. An extra terminal mark follows the targets. This uses just $D^-$. The proof chooses sources going forward and adds edges to a new target going backward through successively larger ranks.

For at least two sources and targets, even one extra edge between targets creates the three-map obstruction at a least endpoint. More generally, in $I_G$ an increasing path joining the targets of a crossing suffices, if a further mark follows them. With all consecutive edges included, $I_G$ at a least endpoint is possible exactly for noncrossing graphs after deleting the last vertex. At the level of F the first relevant obstruction has six marks since the final full-domain test needs its own bound.

### 3. How far the obstruction extends

[Products](products.md) proves that the generators, their raw restrictions and paddings, and all their products retain elementary maps through each ordinary input. [Local maps](local-maps.md) uses only such maps at **realized** inputs of the chosen interval rows. [Quotients](quotients.md) shows that a finite table's ordinary level comparisons can be recovered in a single coordinate of a representing product when the factors have bounded saturation. [Equations](equations.md) handles the remaining case and gives an explicit identity $T_n=e$ with linearly many symbols. Every $F(n+3)$ table violates it. A violation in the rank-generated class gives a rank model of $A(n)$.

Write $H(N)$ for existence of an $F(N)$ table in the closure described in [equations.md §1](equations.md). For $n\ge3$ we get
$$
 A(n+1)\ \Longrightarrow\ \exists D\ (V_D\models\mathrm{ZFC}+H(n+3)),
 \qquad
 H(n+3)\ \Longrightarrow\ \exists c\ (V_c\models\mathrm{ZFC}+A(n)).
$$
In particular, assuming consistency, $\mathrm{ZFC}+D^-$ cannot prove even $H(6)$. None of the algebraic closure operations just listed will give a proof of unrestricted F from this weaker hypothesis if the construction stays in that class.

## Checks and next question

Run `python3 check_equations.py 20` to repeat the [finite checks](check_equations.py). The comparison and Boolean terms were verified on all cube-saturating rows in the classical residue tables of sizes 8, 16, 32 and 64. With the usual valuation levels, the search found no assignment of the three cube-saturating rows satisfying [equations.md (1)](equations.md) for $n=3$ in residue tables of sizes $2^3$ through $2^{20}$. This finite computation does not test the set-theoretic proofs or arbitrary LD algebras.

**Audit priorities.** Check the exact-height case in the local comparison, the positivity and rank indices of the bipartite records, and the uniformity in the earlier [spectrum proof](../spectrum.md). The graph results rely on [the earlier two measure transfers](../noncrossing.md). The reflection comparisons use the original [tree construction][V] and its arithmetic proof translations.

**Next question.** Look for a finite algebra violating $T_3=e$ by a construction that does not use full rank actions. The three rows and their exact tests are in [equations.md §2](equations.md). A proof of the equation in a proposed class rules out even $F(6)$ there. Finding a violation would test the specific obstruction, leaving both the other six-mark requirements and uniform extension to be proved. For the huge approach, the internal ranks in the one-extension proof must be distinguished from full ranks of the ambient model when applying this test.

[V]: ../../variable-prefixes/README.md
[I]: ../../variable-prefixes/single-maps.md
