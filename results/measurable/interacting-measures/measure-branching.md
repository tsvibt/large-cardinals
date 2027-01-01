> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/measure-branching.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# What a finite test of interacting normal measures can see

*Research note · December 23, 2026*

## Main conclusion

Normal measures give a natural operation on sets that can be fed back into itself. It sees branching and, with a small extension, whether branches share a predecessor. I get a uniform bound on the size of a finite witness to any one test in the language described below. It rules out uniform arithmetic soundness as a consequence of a whole family of seemingly plausible combinatorial principles. The bound applies to the existence of abstract patterns. A demand about realizing them in set theory is a different assertion.

These are deductions in this investigation. I have not established novelty or machine-checked the proofs. The underlying ungraded modal semantics has close prior work [1]. The small-model argument uses a standard idea from provability logic, choosing witnesses as low as possible.

## 1. A test that examines the measures themselves

Work below a fixed ordinal bound, large enough for the cardinals in use. For a set $X$ of ordinals put

$$
D_k X=\{\alpha:\text{at least }k\text{ distinct normal measures on }\alpha
\text{ contain }X\cap\alpha\},\quad k\ge1.
$$

If $U,W$ are normal measures on $\kappa$, write $W\triangleleft U$ if $W\in M_U=\operatorname{Ult}(V,U)$, using the transitive collapse. This is the strict, transitive, well-founded Mitchell order [1,2]. Take the domain of $X$ to be $\kappa$ for tests at $U$. Then

$$
D_k X\in U\quad\Longleftrightarrow\quad
\#\{W\triangleleft U:X\in W\}\ge k.
\tag{1}
$$

Indeed, $D_k X\in U$ means that $\kappa\in j_U(D_k X)$. In $M_U$ the section being tested is $j_U(X)\cap\kappa=X$. The normal measures on $\kappa$ in $M_U$ are exactly the actual normal measures on $\kappa$ that belong to $M_U$. The ultrapower contains all subsets of $\kappa$ and is closed under $\kappa$-sequences, so the ultrafilter, completeness and normality tests agree. A finite list of such measures belongs to the model.

Thus iterating $D_k$ really does cause one measure to test others. For example, $D_1(\kappa)$ is the set of measurables below $\kappa$. It is seen by precisely the measures that have a predecessor. With just $D_1$, Boolean operations and constants, a point's behavior at finite rank is determined by height. With $D_2$ one can distinguish a point above a single minimal predecessor from one above a pair of minimal predecessors.

**Relations among witnesses.** In $M_U$ the comparison $W\triangleleft Z$ between its normal measures on $\kappa$ is absolute. To see this, a witness for membership of $W$ in the ultrapower by $Z$ can be represented by a function $f$ on $\kappa$ with $f(\xi)$ a normal measure on $\xi$ for $Z$-almost every $\xi$. Change the other values to the empty set. This function belongs to $M_U$ by closure. Its value in the ultrapower is identified as an ultrafilter by

$$
X\in[f]_Z\quad\Longleftrightarrow\quad
\{\xi<\kappa:X\cap\xi\in f(\xi)\}\in Z .
$$

All parameters and subsets tested here are available in both universes. This also proves the converse. So (1) extends to existential tests on a finite tuple of predecessor measures, with prescribed comparisons among them and with each witness asked to contain specified sets.

## 2. Exact finite profiles for thresholds one and two

Consider all strict well-founded partial orders with a distinguished point. Only the point and its predecessors matter. For this section use Boolean operations, the constants true and false, and $D_1,D_2$ as in (1), with no extra colors. Give minimal points height one. A point has height at most $h+1$ if all predecessors have height at most $h$.

Start with $T_0=\varnothing$. Given the finite set $T_h$ of profiles through height $h$, a candidate profile in $T_{h+1}$ is a vector $v:T_h\to\{0,1,2\}$. Count all strict predecessors of each profile, capping at two. Earlier profiles are regarded as extended by zeros on newly available coordinates. The exact test is

$$
\boxed{v(w)>0\ \Longrightarrow\ w\le v\text{ coordinatewise}.}
$$

Necessity follows by transitivity. For sufficiency make $v(w)$ copies of each $w$ beneath a new root. Label copies starting at zero. Below a copy of $w$ place exactly the first $w(t)$ copies of each type $t$. There are enough by the test. Every edge goes down in the stage of first appearance and transitivity follows from the same inequalities. Induction verifies every type. Conversely different vectors are distinguishable. Each earlier profile can be singled out among the earlier ones by a Boolean combination of distinguishing tests, and one of the two thresholds detects any differing count. This proves the recursion and shows that all subsets of $T_h$ are definable on the bounded class.

| Height bound $h$ | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| Number of profiles | 1 | 3 | 13 | 62,163 |

These are numbers of point profiles. The corresponding Boolean algebras of tests have $2^{|T_h|}$ elements. Restriction from height $h+1$ to $h$ commutes with the operations because predecessors of a low point all have smaller height. These are finite quotients across the abstract class. One particular cardinal could realize only a subset of the profiles. Ben-Neria's realization theorem [2] explains why arbitrary finite orders are relevant, under additional hypotheses and passage to forcing extensions.

## 3. What even unrestricted counting misses

Use five vertices $a,b,x,y,t$. In both orders $t$ is above all four other vertices, $a,b$ are minimal, and $x,y$ are incomparable.

- In the first order, $x,y$ are both above $a$ alone.
- In the second, $x$ is above $a$ alone and $y$ is above $b$ alone.

The roots agree on **all** closed expressions built using Boolean operations and every finite counting threshold. This follows by induction. Each root sees two minimal points and two points with exactly one minimal predecessor. But the following additional operation distinguishes them on input true.

$$
J(X)(t)\iff\exists x,y,z<t\quad x\ne y,\quad z<x,\quad z<y,\quad X(z).
$$

The first root admits a shared witness and the second does not. Here $<$ denotes the strict partial order, including indirect predecessors. By the absoluteness argument in §1 this test has an interpretation in terms of actual normal measures.

## 4. Even overlap tests have small witnesses

Fix an expression with Boolean connectives, any finitely many initial unary colors, and the following operations. At the current point a test asks for a tuple of $k\ge1$ strict predecessors satisfying a specified pattern of equalities, inequalities, order relations and nonrelations **among the tuple members**. Each member can also be required to satisfy arbitrary previously formed expressions. Each operation is existential in its tuple. Outer Boolean negation is allowed. Count all occurrences of these tests in the full expression, including nested ones. Write $m$ for their number and $B$ for the sum of their arities.

**Claim.** If the expression holds at a point of any well-founded strict partial order, it holds at a point of a finite such order of size at most

$$
1+B+B^2+\cdots+B^m.
$$

**Proof.** Work first in the original order. A successful existential test at a point stays successful at every point above it, since the same tuple still works. Hence along a downward chain the set of successful tests can only shrink. This remains true when the arguments contain negations.

For each successful test at a selected point choose a witnessing tuple minimizing the maximum well-founded rank of a member. **That same test fails at every member of the tuple.** Otherwise a successful tuple below such a member would also work at the original point with strictly smaller maximum rank.

Begin at the designated root and keep all these chosen witnesses, recursively. Each generated edge loses at least one successful test. There are at most $m$ edges per branch and $B$ children per point. Retain the induced partial order on the selected points with their original colors. Induction on subexpressions shows that all their truth values at all retained points are unchanged. Successful tuples were retained. Any allegedly new witness would already have had the same relations and argument truth values in the original order. This proves the bound.

**Exclusions.** The tuple pattern cannot compare a witness to the current point except by strict descent. In particular it cannot demand an immediate predecessor, coverage of an entire interval, or access to the current point as a parameter within a nested test. Such features can break persistence. The bound concerns existence of expressions at a point, with no additional global constraints on the ambient order.

## 5. Why this limits the large-cardinal search

Suppose a primitive recursive recipe produces an expression $E_n$ of the above form. Consider the arithmetic principle that for each $n$ there is some finite partial order on which $E_n$ succeeds somewhere, allowing arbitrary initial colors. Even if the intended witness was found using large cardinals, the small-model proof for finite orders is elementary and formalizable in PA, using finite heights. The search is bounded by a primitive recursive function. Thus over PA this principle is equivalent to a $\Pi^0_1$ sentence $\pi$.

If $\mathrm{PA}+\pi$ is consistent, it cannot prove uniform arithmetic $\Sigma^0_1$ reflection even for PA. Otherwise, since $\neg\pi$ is $\Sigma^0_1$, it would prove that a PA proof of $\neg\pi$ implies $\neg\pi$. With $\pi$ it would therefore prove that PA has no proof of $\neg\pi$. By the formalized deduction theorem this proves its own consistency, contradicting Gödel's second incompleteness theorem. The same objection applies to reflection for ordinary extensions of PA. A consistency lower bound alone is not excluded by this argument.

The result also applies to a search over whatever finite height is needed to make a fixed expression succeed. It does **not** exclude strong unbounded statistics of the whole tower of finite algebras. In Laver's case one can compute each table separately, but has no comparable elementary bound on the first level where a requested period occurs.

**Next target.** Preserve an argument across two successive applications of a measure operation so that the inner observation can compare its answer with the outer argument. First test whether the minimum-rank proof still applies. An operation that can discard the original argument will often reduce to the preceding case.

## References and scope

1. M. Golshani and R. Zoghifard, [Completeness of the Gödel–Löb provability logic for the filter sequence of normal measures](https://arxiv.org/abs/2110.02786), especially §§2–3. Their normal-measure semantics underlies the single-witness case.
2. O. Ben-Neria, [The structure of the Mitchell order II](https://math.huji.ac.il/~omerbn/MOII.pdf), Theorem 1.1. The realization hypotheses and change of universe matter.
3. For related background see [A Note on the Complexity of the Satisfiability Problem for Graded Modal Logics](https://arxiv.org/abs/0905.3108). The proof in §4 is supplied in full and relies only on strict transitivity, well-foundedness, and the specified form of each pattern.

The companion program **measure-branching-check.py** generates the four profile counts, checks their canonical finite realizations, and checks the pair of five-point examples. It does not verify the general metamathematical deductions.
