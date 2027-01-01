> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-exact-structural-reflection, commit 2b086f618514, path jobs/2026-12-27-f-exact-structural-reflection/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped; one remark about the working branch cut. Not peer reviewed.

# F and exact structural reflection

27 December 2026 · Theoretical work and adversarial reviews

Start with [the fixed-pair argument](F-exact-structural-reflection.md) and [its review](F-ESR-referee.md). Sections 1 and 6 of the argument give the statements and their relative strength. Sections 7–8 distinguish unrestricted reflection from what has been obtained from F. The papers and reviews are drafts. The finite interpretation, forcing arguments and proof translation into PA remain dependencies.

## What the bounds say

Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection over $T$. For each fixed positive $m$, the proposed implications are

$$
\mathrm{PA}+F\vdash R(T_m),\qquad T_{m+1}\vdash R(T_m),\qquad T_2\vdash R(T_\dagger).
$$

Here $T_\dagger$ is the previous [super $A_2$ and iterated approximation bound](F-super-A2.md). Each $T_m$ gives one pair of inaccessible cardinals $\kappa<\lambda$ and one normal measure on $\kappa$. For classes defined with small parameters, the reflection conclusion gives a source of domain rank exactly $\kappa$ embedding elementarily into the specified rank-$\lambda$ target. The class formula may have arbitrary complexity. The target's **complete elementary diagram** must have a $\Sigma_m$ definition over $V_\lambda$ using the parameters allowed in §1.

The levels strictly increase in reflection strength under the respective consistency assumptions. The argument from F treats one fixed $m$ at a time. A single PA proof of reflection for their recursive union is open here. The unrestricted $\Pi_1$-ESR benchmark gives one rank model of that entire union, using [Bagaria and Lücke, corrected Theorem 1.7](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf). This compares the lower theories. It leaves the strength of F itself relative to unrestricted ESR and huge unresolved.

On the upper side, §7 of [the upper argument](F-almost-2-huge-upper.md) isolates a sufficient rank-embedding hypothesis $B$. Its theory lies between huge and almost 2-huge in the reflection comparison. The $A_2$ property on the lower side concerns the first critical image. Almost 2-huge involves closure up to the second image.

## The unchanged finite question

For every $k$, ask for a finite nonempty table with distinguished $e$ satisfying $e*x=x$, $x*e=e$ and $x*(y*z)=(x*y)*(x*z)$. Write $L_x(y)=x*y$. Require $x\leq y$ iff $L_x^3(y)=e$ to define a total preorder. Let $\delta(x)$ be the quotient level of $x$, and let $x(i)$ denote the induced action of $L_x$ on levels. Mark $k$ distinct levels below $\delta(e)$.

- For every marked $a<b<c$ there is a row with $\delta(x)=a$, $x(a)=b$ and $x(b)=c$.
- For every marked $a<b<c<d$ some such row also has $x(i)<d$ for **every** level $i<c$, including unmarked levels. The row can depend on $d$.

In the classical size-32 Laver table on residues, delete 1 and mark valuation levels $0,1,2,4$. The four triples in lexicographic order have witnesses $17,13,3,2$. Row 17 handles the extra interval. The interval gives $x^2(i)<d$ for all $i<b$, enabling two successive transports in the lower proof. The [version with triples alone](../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md) has a direct construction.

## Reading order

| Stage | Argument | Independent check |
| --- | --- | --- |
| Bounded embedding and arithmetic interpretation | [Bounded embedding](F-bounded-embedding.md) | [Review](F-bounded-embedding-review.md) |
| Almost huge tower | [Almost huge](F-almost-huge.md) | [Review](F-almost-huge-review.md) |
| Extendibles above the tower | [Continuation](F-almost-huge-with-extendibles.md) | [Joint review](F-new-bounds-referee.md) |
| Upper bound | [Almost 2-huge and the sufficient hypothesis $B$](F-almost-2-huge-upper.md) | [Joint review](F-new-bounds-referee.md) |
| Iterated approximations | [Super $A_2$](F-super-A2.md) | [Review](F-super-A2-referee.md) |
| Hierarchy at a fixed pair | [Exact structural reflection](F-exact-structural-reflection.md) | [Review](F-ESR-referee.md) |

The earlier notes record the status at the time they were written. For example, the joint review covers the two drafts that initially requested a review. For context see the [original finite interpretation and audits](../full-domain-triples/README.md) and the [literature review][lit]. Reference letters are local to each paper.

## Next step

**Continue with F.** Try to meet equation (10) of the fixed-pair argument for a carefully chosen family of failures of ESR. It suffices to find one index where the class and small parameters agree and the embedding preserves the selected diagram. Diagonal intersection only controls earlier indices. Section 8.1 explains why requiring the same transport for arbitrary presentations, even plain membership structures, would already cost reflection for the entire hierarchy. Keep the finite question unchanged. No implication from F to the Laver period benchmark is established here.

[lit]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
