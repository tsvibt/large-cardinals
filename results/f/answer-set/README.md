> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-answer-set/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# Full-Domain Triples and the answer set

29 December 2026 · [Previous construction](../normal-cut/README.md) · [Hypotheses](../rank-and-extensions/factor.md) · [Scope for F](../normality/README.md)

**The answer can be made externally weakly stationary for every allowed choice of the lower families.** With a particular choice it is the limit of one old list of guesses under a genuine normal measure on $b$. We obtain a decreasing sequence of extension requirements, every subfamily of size below $a$ accepted by some normal measure. A common measure for just one of these sequences would give generic capture.

The common measure, generic capture and the huge lower bound remain open. These are paper arguments in ZFC assuming $P_*(a,b)$ and supercompactness of $a$, except where fewer hypotheses are stated. The application to F uses the proposed interpretation of $T_*$. There is no new Lean verification. Even the positive answer to the present capture question would give $W(a,b)$, leaving a separate [simultaneous normality problem](../selector-lists/reflection.md) for $\mathrm{PA}+F\vdash R(\mathrm{ZFC}+\mathrm{huge})$.

## The set to capture

Write $\mathcal P_p(t)$ for subsets of $t$ of size less than $p$. A family on this space is weakly stationary if it has a closed member for every single-valued function on the finite subsets of $t$ into $t$. Reflection at $x$ means weak stationarity after restriction to subsets of $x$ and tests taking values in $x$. Write $W(p,t)$ for reflection of every such family at some $x\subseteq t$ of order type $p$.

As in [Answers](../normal-cut/answers.md), at each inaccessible $\delta<a$ choose $C_\delta$ witnessing failure of $W(\delta,a)$ when possible and the whole space otherwise. Use empty defaults elsewhere. For $t\subset b$ of order type $a$ let $e_t:a\to t$ enumerate it increasingly. With the fixed old trace $D^0$ take
$$
 C=\{u\in\mathcal P_a(b):
   \{t:t\cap a\text{ inaccessible},\ u\subseteq t,\
       e_t^{-1}[u]\in C_{t\cap a}\}\in D^0\}.
$$
The earlier result says that $W(a,b)$ is equivalent to this $C$ belonging to **one** ambient generic extension $N_b[G]$ of the specified kind. Under failure $C$ reflects nowhere. Earlier it was known to meet every closure test in those extensions.

## New steps

1. [Seed](seed.md) constructs a common elementary map $j:H_{a^+}\to H_{b^+}$ extending to $K:V_{a^+}\to V_{b^+}$, with $K(a)=b$ and $K(N_a)=N_b$. The answer is exactly $K(\vec C)(a)$. External weak stationarity follows, and we can choose the lower families to get membership in every normal fine $a$-complete measure on $\mathcal P_a(b)$. With $\nu$ the normal measure derived from $K$ at $a$, capture is equivalent to the existence of lower generics capturing $C_\delta$ for $\nu$-almost every $\delta$. The lower generics can vary freely.
2. [Tower](tower.md) proves that the almost huge limit $Q$ contains the chosen generic model $Y$ and the answer, with $(H_{b^+})^Q\prec H_{b^+}$. This same hereditary-size structure is a proper elementary substructure of the corresponding structure in every generic seed ultrapower for the trace. We can choose a correct seed ultrapower for each generic while keeping $K$ fixed. The generic model and its seed ultrapower play different roles here.
3. [Rows](rows.md) gives the ordinary normal measure $\lambda=K(\nu)$ and an old list $D_\gamma$. On a set $S\in\lambda$ we have $D_\gamma=C\cap\mathcal P_a(\gamma)$. For each generic, sampling $t$ by a suitable witness and then a position by $\nu$ reproduces every decision of $\lambda$ in that model. Under failure **every** such sampling rejects $S$. Getting even an unbounded subset of $S$ into a generic model suffices.
4. [Dense requirements](dense.md) proves reflection for a positive reading of an arbitrary branch meeting one specified dense set. It applies to rules in the whole definable ground used to construct $N_b$. [Hulls](hulls.md) gives uniform local omission and admissibility at smaller cuts. [Outer models](outer.md) shows that forcing which preserves one stationary set of cuts and regularity of $b$ cannot first capture a ground nonreflecting answer.

## The remaining test

See [Rows §§3–4](rows.md). On an old positive set of points $t$, a $\nu$-large set of positions picks a cofinal chain of guesses agreeing on their entire overlaps. The union reflects at $t$. For each node $\gamma$ let $F_\gamma$ be the set of later cuts whose guesses extend that node. Along the chain these sets decrease, and every fewer than $a$ of them have intersection in some normal measure on $b$.

It suffices to get one normal measure covering cofinally many requirements along **one** chain. Under failure the whole intersection is empty, because a terminal guess would have to be nonreflecting yet contain the reflecting trace at $t$. Each measure is $b$-complete. The issue is choosing the same measure often enough. In particular an enumeration of $a$ witnesses whose indices can be chosen regressively on a $\nu$-positive set of positions suffices. Simply listing one witness at its own position gives no such conclusion.
