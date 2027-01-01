> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-common-parameter/avoidance.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Simultaneous avoidance for bounded systems of lifts

Use the fixed higher-truth map $H:B_a\to B_b$ of [lifting §1][J], its lift $j:X\to Y$, and the seed measure $U_0$ at $S=j\,''a$. Thus $r=\operatorname{crit}(j)$, $j(r)=a$, $j(a)=b$, and $I$ consists of the subsets of $a$ of order type $r$. As in [partial lifts][L], assume $a$ is supercompact and use $W(r,a)$ for weak reflection on $\mathcal P_r(a)$ to a set of order type $r$. A **counterexample** is a weakly stationary $B\subseteq\mathcal P_r(a)$ with no such reflection point. A local test on $x$ is any $d:[x]^{<\omega}\to x$.

Call a class of tuples *definable with the old parameters* if it is defined over $V_{s(a)}$ with $a,B_a$ and finitely many members of $B_a$ as parameters. This allows arbitrary parameters in $V_a$. The class itself need not be a member of $X$. We use closure of $B_a$ under subsets of $V_a$ so defined, and the higher truth comparison for formulas with these parameters. The discussion below is conditional on failure of $W(r,a)$ whenever counterexamples are used.

## 1. One choice for many coordinates

Let $0<\kappa<r$. Let $\mathcal H$ be a class of $\kappa$-tuples $A=(A_i)_{i<\kappa}$ of subsets of $\mathcal P_r(a)$, definable with the old parameters. Suppose there is a tuple $A^*\in\mathcal H$ all of whose coordinates are weakly stationary. For each $\theta<a$, we may restrict to
$$
 \mathcal H'=\{A\in\mathcal H:\forall i<\kappa\quad
                 A_i\cap V_\theta=A_i^*\cap V_\theta\}.
$$
The tuple of restrictions belongs to $V_a$, whether or not $A^*$ is old.

**Lemma.** There is a set $G\in U_0$ such that for every $x\in G$ and every assignment of lists $\mathcal D_i$ of fewer than $r$ local tests on $x$, there is **one** $A\in\mathcal H'$ such that
$$
   \forall i<\kappa\ \forall d\in\mathcal D_i\ \exists y\in A_i\quad
                   y\subseteq x\ \land\ d\,''[y]^{<\omega}\subseteq y.
$$
The lists may be chosen after seeing $x$. Each test may have its own closed witness.

**Proof.** Form the relation
$$
 Q=\{(u_i)_{i<\kappa}:\ u_i\in[\mathcal P_r(a)]^{<a}\ (i<\kappa),
                 \ \exists A\in\mathcal H'\ \forall i<\kappa\ u_i\subseteq A_i\}.
$$
Every such tuple belongs to $V_a$ by regularity. Thus $Q\in B_a\subseteq X$, and $Q$ is downward closed coordinatewise. Define $G$ from $Q$ by requiring, for each assignment of the stated lists, a tuple in $Q$ whose $i$th coordinate supplies closed witnesses contained in $x$ for all tests in $\mathcal D_i$. This definition is correct in $X$ because all individual lists, candidates and test computations have rank below $a$. In particular $G\in X$.

At $S$, take any lists of fewer than $a$ tests per coordinate. There are still $\kappa$ coordinates, since $j(\kappa)=\kappa$. Pull back each test along $j|a$ and select a closed witness in the corresponding $A_i^*$. Let $u_i$ collect these witnesses. The tuple $u=(u_i)_{i<\kappa}$ is in $Q$, so $j(u)\in j(Q)$. Its $i$th coordinate contains $j(y)=j\,''y$ for each chosen witness $y\in u_i$, since $|y|<r$. These are the required closed witnesses inside $S$. One can also shrink each coordinate to the pointwise images by downward closure. The test computations and the tuples of these images belong to $V_b\subseteq Y$. Hence $S\in j(G)$, proving the lemma. $\square$

The use of a single relation $Q$ preserves the requirement that the witnesses come from one tuple. Applying reflection separately to the unions of the possible values in each coordinate would lose this requirement. No simultaneous closure property of any one $A_i^*$ is needed.

## 2. Avoid an arbitrary small list everywhere in the tuple

**Theorem.** Suppose $\mathcal H$ is nonempty and consists of tuples of counterexamples as above. Let $\mathcal Y$ be any set of fewer than $a$ counterexamples. Given $A^*\in\mathcal H$ and $\theta_0<a$, there is $A\in\mathcal H$ agreeing with $A^*$ coordinatewise on $V_{\theta_0}$ and satisfying
$$
                          \operatorname{ran}(A)\cap\mathcal Y=\varnothing .
$$
In addition one may choose a set $G\in U_0$ first and require the conclusion at each $x\in G$ together with all the test requests of §1 at $x$.

**Proof.** Choose $\theta\ge\theta_0$ below $a$ such that restriction to $V_\theta$ is injective on $\mathcal Y\cup\operatorname{ran}(A^*)$. For each pair of different predicates take one element of the symmetric difference, then bound the ranks by regularity of $a$. This step is external. Only the tuple of restrictions of $A^*$ is needed in the definition of $\mathcal H'$.

Take $G$ from §1 for this $\theta$. At $x\in G$, add to the list in coordinate $i$ a test excluding $A_i^*$ on $x$, possible by nonreflection. The lemma yields one $A\in\mathcal H'$ with $A_i\ne A_i^*$ for every $i$. If $A_i\in\mathcal Y$ then the agreement below $\theta$ would force $A_i=A_i^*$. This is impossible. $\square$

For any further list of fewer than $r$ counterexamples chosen after seeing $x$, one can even require that no coordinate of the resulting tuple be contained in any of these predicates on $\mathcal P_r(x)$. Include an excluding test for each of them in each coordinate. Distinct coordinates in the original tuple need not be disjoint or have a weakly stationary intersection.

## 3. Application to common parameters

Use a fixed $g:V_r\to V_a$ and a bounded system of partial lifts as in [partial lifts][L]. The following formulation spells out what data may be frozen. Fix a set of fewer than $r$ lengths below $r$, fixed transitive domains $K_\delta$ of size $\delta$, fixed transition maps between them when required, and prescribed preimages for the common counterexample. Ask for realizations by elementary $k_\delta:K_\delta\to H_{a^+}$ satisfying the partial lift conditions, the indicated commutative diagrams, and equality of the images of the prescribed preimages. One may also use an elementary diagram on a fixed subset of size $<r$ of a transitive structure of size $r$ as in the bounded realization argument. All these source data, including $g$, belong to $V_a$. The assertion that the target images are counterexamples is computed correctly in the designated rank.

Assume such a realization exists. Enumerate the image positions in which counterexamples are required, including the shared one, in a tuple of length $<r$. The possible tuples form a nonempty class $\mathcal H$ definable with the old parameters. In fact one may include **every** counterexample in all the ranges by fixing the corresponding domain positions from an initial realization. Elementarity and correctness of $H_{a^+}$ for the counterexample test make this classification of positions invariant. There are fewer than $r$ positions altogether by regularity of $r$. Repeated positions cause no problem.

Section 2 gives new realizations of exactly these bounded requirements in which **all** counterexamples in the ranges avoid any prescribed $<a$ list. They may at the same time agree with the initial realization on the restrictions of those predicates to any prescribed bounded rank. No condition here freezes an arbitrary preassigned upper counterexample as a named parameter.

In particular one can choose $a$ many realizations whose sets of counterexamples in the ranges are pairwise disjoint, with their predicate tuples converging on every bounded rank to the initial tuple. At stage $\xi<a$ avoid all earlier counterexamples, still fewer than $a$ of them, and require agreement below $\xi$. The same recursion works across up to $a$ bounded systems by scheduling pairs of a system and an agreement bound in length $a$.

This concerns the freedom of the choices. It shows why membership in the ranges of long bounded chains does not by itself force a repeated parameter by counting. It leaves open whether a suitable choice can make one counterexample recur on a stationary set of lengths.

[J]: ../normality/lifting.md
[L]: ../agreement-branches/lifts.md
