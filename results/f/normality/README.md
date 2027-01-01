> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normality/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Full-Domain Triples and the huge lower bound

29 December 2026 · Paper arguments for review

**Open.** We do not prove $\mathrm{PA}+F\vdash R(\mathrm{ZFC}+\mathrm{huge})$. Here $R$ is uniform arithmetic $\Sigma^0_1$ reflection. The results below use the proposed interpretation of [the predicate-family theory $T_*$][T] from F. The arguments from that ZFC theory can be reviewed separately. No Lean check or new end-to-end audit of the interpretation is claimed.

The finite question is unchanged. Take a finite nonempty left-distributive algebra with $e*x=x$, $x*e=e$ and total preorder $x\le y$ iff $L_x^3(y)=e$, where $L_x(y)=x*y$. On quotient levels write $x(\delta(y))=\delta(x*y)$. F asks for arbitrarily many marked levels below $\delta(e)$. For each marked $p<q<u$ require a row $x$ with $\delta(x)=p$, $x(p)=q$, $x(q)=u$. For each further mark $v>u$ some such row must send every level below $u$ below $v$.

## 1. The main new argument

Start with [prediction §2](prediction.md). Let $a<b$ be inaccessible with open-rank coverage. Every $x\in V_b$ is hit by some elementary $h:V_a\to V_b$ with critical point $r$ going to $a$. Then stationarily many $r<a$ have a **single** function $g:r\to\mathcal P(r)$ such that for every $C\subseteq a$ some such $h$ at that $r$ has
$$
                              h(g)(r)=C .
$$
The proof packs all the missed predictions into a single predicate. Its preimage can recover the index of its own failed prediction.

[Lifting](lifting.md) uses $P_*(a,b)$ to obtain two fixed transitive ZFC models $X,Y$ of sizes $a,b$, containing $V_a,V_b$ respectively as well as their endpoints. They are closed under shorter ambient sequences. Every element of $Y$ is hit by some elementary $j:X\to Y$ with $r\mapsto a\mapsto b$. This gives external normal fine measures on all the subsets of $I=\{x\subseteq a:\operatorname{otp}(x)=r\}$ in $X$.

[Prediction §§3–5](prediction.md) combines the two results. One fixed $a$-sequence in $X$ of measure queries realizes **every** ambient answer pattern as $j$ varies, even fixing $r$. With the pattern fixed, one can still form a sequence of length $a^+$ of measures on that same domain in which each ultrapower contains the sequence of all its predecessors. For the $a$ with the supply of $\Phi$ maps, the measures extend to fine $r$-complete ultrafilters on every ambient subset, retaining normality for all selectors in $X$.

## 2. Why these measures do not yet prove hugeness

There are two distinct problems.

* **Inside $X$.** For the concrete maps from the earlier iteration, every lift in this construction fails weak amenability. Already the well-order codes from $r$ go too high for $X$ to contain all the resulting subsets of $a$. See [lifting §§4–5](lifting.md), especially the bound $\sup h\,''(r^+)\le (a^+)^X$ that weak amenability would require. This persists under changes of generic at that height.
* **In the ambient universe.** [Normality §1](normal.md) gives an exact one-point test for a normal projection in the [factorization construction][F]. After applying a sufficiently large $\Phi$ map, the old constraints admit solutions with a specified initial segment of order type $a$. The unresolved condition is that every transported selector pick inside that segment. [Normality §§2–3](normal.md) also exhibits almost huge compositions of arbitrarily high strength with fixed first image and proves that the constructions in question omit their own huge seed.

The next test for the prediction method is whether it can give normality for one prescribed list of $a$ **external selectors**, with the list varying and the domain $I$ fixed. The present argument can put that list in the ultrapower. It cannot apply the original measure to the selectors just because they are there. A proof for such lists would still have to address simultaneous normality for all selectors.

## 3. Direct route from the finite algebra

[Columns](columns.md) gives a conditional construction of a larger ground embedding using an intermediate column with ordinary eligibility. Two sufficient extra bounds are isolated there. The first is a square estimate on one transported row in an interval missed by the transporting action. The second is that the actual successor stage data fit in the enlarged source rank. The certified stopping rank calculation in [T] lets one transfer the data from that size bound without proving agreement of the entire iteration inside the enlarged ranks. Neither bound has been proved from F.

[T]: ../columns-and-reflection/F-truth-above-the-image.md
[F]: ../rank-and-extensions/factor.md

