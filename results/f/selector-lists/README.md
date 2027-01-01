> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-selector-lists/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# External selectors and the huge lower bound for Full-Domain Triples

29 December 2026 · Paper arguments for review · [Previous results and definition of F](../normality/README.md)

**The goal remains open.** We are trying to prove $\mathrm{PA}+F\vdash R(\mathrm{ZFC}+\mathrm{huge})$, where $R$ is uniform arithmetic $\Sigma^0_1$ reflection. The results here are ZFC arguments under hypotheses supplied by the earlier proposed interpretation of $T_*$. They have not been checked in Lean and do not independently verify that interpretation.

## 1. The main reduction

Use the fixed maps of [lifting](../normality/lifting.md) at an $a$ with the unbounded supply of $\Phi$ maps. Fix $j:X\to Y$ with critical point $r$ and $j(r)=a$, $j(a)=b$. Let
$$
               I=\{x\subseteq a:\operatorname{otp}(x)=r\}.
$$
A selector chooses $f(x)\in x$. Handling a list means finding one fine $r$-complete ultrafilter on $I$ making each listed selector separately constant almost everywhere. Handling all $2^a$ selectors together would give a huge measure.

Start with [reflection](reflection.md). Let $K=a\cup P$ where $P$ is a disjoint parameter set. A family $B\subseteq\mathcal P_r(K)$ passes the global test if for each function $d:[K]^{<\omega}\to a$ some $y\in B$ is closed under $d$. In the local test use $x\cup P$ and $x$ in place of $K$ and $a$, and require $y\subseteq x\cup P$.

**Every list of length $|K|$ can be handled if and only if every family passing the global test passes the local test at some $x\in I$.** It suffices to test families belonging to all normal fine $r$-complete measures on $\mathcal P_r(K)$.

* $P=\varnothing$ gives weak stationary reflection at order type $r$. It even implies diagonal simultaneous reflection for sequences of length $a$.
* $|P|=2^a$ gives the huge measure problem. This formulation retains the extra arguments that are lost by projecting to $a$.

[Reflection §§3–4](reflection.md) shows what the earlier maps actually supply. Factor the open map by $i:V\to M$ with $i(r)=a$, $i(a)=\sigma$, $V_\sigma\subseteq M$ and closure under shorter than $a$ sequences. The trace of $i(B)$ on $i\,''a\cup i\,''P$ is large for a transported normal measure whenever $B$ belongs to all the indicated measures. This proof also gives supercompactness of this very $r$ from that of $a$.

The distinction is that $i\,''a$ is cofinal in $\sigma$. Every member of $i(I)$ is bounded there. A failed list forces the local test to fail at **every bounded** candidate of order type $a$, even keeping only $i\,''P$ as parameters. For the next attempt the precise positive-set test at the end of [reflection §4](reflection.md) is enough. A single bounded set replacing the whole cofinal trace is not required.

## 2. How much normality can be obtained at once?

* [Closure](closure.md) handles every finite list with a common fixed filter of closure requirements. It characterizes shorter-than-$r$ lists by closure under functions of the corresponding arity. Even the countably infinite arbitrary case is left open by that argument.
* [Capture](capture.md) handles a comeager family of lists of length $a$, preserving the original seed decisions on $X$. On any one generic list all $a$ answers can be prescribed freely. This is compatible with [the earlier prediction theorem](../normality/prediction.md).
* [Splitting](splitting.md) splits **all** lists simultaneously into pairs whose pointwise sums recover the originals. Any choice of at most one component per pair admits one full fine $r$-complete ultrafilter with arbitrary prescribed answers and normality on the associated small generic extensions. A compatible pair of side measures suffices for hugeness. Compatibility means each set large on one side meets each set large on the other. Agreement on shared supports alone does not suffice.
* [Global](global.md) separates solving each list from solving them all. One bound per selector working across arbitrary sublists of size $<a$ would suffice. If every $a$-list works but simultaneous normality fails, the note identifies the least size of the failure inside every normal fine supercompactness ultrapower at $a$.

The reflection and closure arguments allow changing the old measure. The generic extension arguments preserve it. No implication from the generic families to all external lists is assumed.
