> **Provenance.** Imported 2026-12-31. Source: branch cardinals/finite-principles-shortlist, commit 37003323106b, path jobs/2026-12-31-finite-principles-shortlist/README.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The fixed-level bounds in section 4, that for each standard d ≥ 1 PA proves that A_(d+2) implies R(M_d) and that R(M_d) implies A_d, are checked by a second reader (Claude, claude-opus-5-6, two reports). They assume the bounds for Leftmost Paths, which are checked by a second reader under conditions of their own (parts of an earlier grid draft, and a published theorem of Martin for the second implication). Changes at import: 26 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md](../../../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md), for that claim only.

# Five finite principles by large-cardinal target

31 December 2026 · Comparative research note · [Criteria](../../../method/criteria.md)

**My first choices are Conflicting Trees and Full-Domain Triples.** For a relatively uncovered target I would prioritize the Woodin and Vopěnka lines. For Vopěnka, UNF has the cleaner mathematics and Greedy Words has the more precise proposed reversal. The latter ranks fifth because of the risk of encoding finite model construction.

The ranking weighs simplicity including auxiliary definitions, distance from model fragments, identifiable new content, evidence beyond ZFC and room below the Laver period principle. It concerns gaps in *finite calibrations*. The large cardinals and much of the underlying machinery are familiar. I found no basis for an absolute priority claim.

Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection, i.e. soundness for halting assertions. $\mathrm{RFN}_{\Pi^0_2}$ denotes uniform arithmetic reflection in the indicated class. The arrows below report the project's **paper arguments**, some with substantial dependencies. The formal checkpoints refer to the linked project builds. This comparison did not rerun Lean or audit the full proofs.

## 1. Conflicting Trees (Replay Windows)

For every $d,k\ge1$ some $n\ge1$ works. Put $m=2^n$, $A=\{0,\ldots,m^2-1\}$. Use finite prefix-closed trees of words over $A$ containing the empty word, with exactly $k$ internal vertices and exactly $m$ children at each internal vertex. Edge labels are the appended letters. Two trees conflict if some vertex has more than $m$ children in their union.

For every coloring $c:A^d\to\{1,2,3,4\}$ and every family of $\binom{m^2}{m}^k$ pairwise conflicting trees, there are a member $T$ and $1\le t<2n$ such that

* $\nu_2(a-b)\equiv t\pmod2$ for any distinct sibling labels $a,b$ in $T$.
* $|\{c(y):y\in A^d,\ y\equiv x\bmod 2^t\}|\equiv t\pmod2$ at every internal $x$ of $T$ at depth $d$, with coordinatewise congruence.

The family size is maximum. Each tree prescribes $k$ independent choices of child sets, and conflict makes the corresponding events disjoint. Taking a prescribed chain of forks following the least child attains the bound. The same $t$ has to work across all branches. The [finite reductions over PA](../../rw/conflicting-trees/README.md) even permit $k=d^2$ throughout.

**Bounds.** Let $W_1,W_\omega$ extend ZFC by one or infinitely many Woodins respectively, the latter a single axiom. The [RW draft](../../rw/replay-windows/README.md) gives $W_\omega\vdash RW$ and $\mathrm{PA}+RW\vdash\operatorname{Con}(W_1)$. The [Lean results](../../../lean/replay-windows/README.md) include the original game's upper implication in Mathlib's set universe and a transfer to PA + RW for each arithmetic $\Pi^0_2$ theorem of the determinacy calculus. The [one-Woodin step](../../../lean/replay-windows/ONE-WOODIN.md) takes a coded version of [Koellner–Woodin, Theorem 7.10](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=186) as input. The tree equivalence is on paper. No diagonal equivalence with uniform reflection for determinacy follows.

**Comparison.** [Taranovsky, Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html) has finite games using a sufficiently good estimator for projective determinacy. Here all inputs after $n$ are explicitly bounded and the extremal tree question contains no estimator or strategy quantifiers.

## 2. Full-Domain Triples (F), in words

For every $k\ge1$ find $N\ge1$ and words $w_0,\ldots,w_{N-1}$ of lengths at most $N$ over $\{0,\ldots,N-1\}$. Treat $w_i$ as a partial map with domain $[0,|w_i|)$. Put $D(i)=w_i(i)$ where defined, and interpret a word with undefined subscript as the identity. Require equality as partial maps
$$
w_i\circ w_j=w_{w_i(j)}\circ w_i\quad(i,j<N),\qquad D^3=\varnothing.
$$
Select rows of at least $k$ distinct lengths. All letters of each shorter selected row must be below the length of each longer selected row. For any three selected lengths $a<b<c$, some selected row of length $c$ must take $a$ to $b$ and $b$ to $c$.

The length $c$ forces the *entire* interval below $c$ to be available. In the original formulation, [just realizing triples](../../f/f-and-hugeness-explained/README.md) admits a primitive recursive construction. The [word reduction](../../f/words-and-cuts/README.md) costs one extra mark or length each way over PA.

**Bounds.** A standard [sufficient assumption](../../f/exact-structural-reflection/F-almost-2-huge-upper.md) is one almost 2-huge cardinal, with closure for lengths strictly below the second critical image. The [review](../../f/exact-structural-reflection/F-new-bounds-referee.md) and [shorter rank embeddings](../../f/variable-prefixes/README.md) give sharper sufficient hypotheses. One particularly useful [criterion](../../f/rank-and-extensions/README.md) asks for arbitrarily many distinct inaccessible $p<b$ sharing an inaccessible pair $b<c$ such that for every $t<b$ some elementary $u:V_r\to V_s$ between ZFC ranks has critical point $p$, sends $p\mapsto b\mapsto c$, and satisfies $b<r<c<s$, $u(t)<r$. The pair can vary with the finite count.

On the [lower side](../../f/columns-and-reflection/README.md), the proposed $\mathrm{PA}+F\vdash R(T_*)$ includes reflection for ZFC with proper classes of extendibles and super almost huge cardinals (almost huge with arbitrarily high targets). The [full theory](../../f/columns-and-reflection/F-truth-above-the-image.md) has extra coverage and truth requirements. The [huge lower bound](../../f/normality/README.md) and a proof from huge are both open. The [Lean diagonal Mahlo checkpoint](../../../lean/cardinals/MAHLO.md) is substantially lower and applies to the original algebraic F.

**Comparison.** The question is what a *fixed* degree of closure buys. [Hu's Theorem A](https://hexagonmath.org/pdf/2612.03816v1#page=2) concerns reflection for the scheme of all finite degrees of hugeness. See the [prior-art review](../../../literature/f-hugeness/F-hugeness-literature-review.md) for Dougherty, Van Name and Friedman. Given the upper arguments and Hu's theorem, the usual second incompleteness comparison puts both F and RW strictly below LT over PA under the corresponding consistency assumptions.

## 3. Copying jumps with unique normal forms (UNF)

For every $n\ge1$ find a finite chain and a finite collection of labeled strictly increasing maps $f$ into it, with domain the prefix through $A_f$ and endpoint $B_f=f(A_f)$. The least moved point $c_f$ must exist with $f(c_f)>A_f$. Distinct labels can carry the same map.

Define $h=f*g$ exactly when $B_g<A_f$, as a label in the collection satisfying
$$
(c_h,A_h,B_h)=(f(c_g),f(A_g),f(B_g)),\qquad h(f(x))=f(g(x))\quad (x\le A_g).
$$
For each $f$, multiplication on the left is injective on its domain and fixes $g$ if $B_g<c_f$. Require $f*(g*r)=(f*g)*(f*r)$ when $B_r<A_g$ and $B_g<A_f$.

Undo $f(x)\to x$ when $f(x)>x$. Call irreducible points roots. Every point must reduce to a unique root, with at least $n$ roots in all. For consecutive roots $b<d$, every $a<b$ must be $c_f$ for some $f$ with $A_f=b$ and $B_f<d$.

**Bounds.** [One Vopěnka cardinal suffices](../../unf/copying-jumps/Normal-forms.md). The [two-collapse draft](../../unf/copying-jumps/UNF-squares.md) proposes that PA + UNF proves $\mathrm{RFN}_{\Pi^0_2}$ for ZFC with both a proper class of strong cardinals and a proper class of Woodin cardinals. The critical steps to check include the choiceless interpretation and preserving the failure of square through the second collapse, before [Stacking mice](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/stacking-mice/5FE4C7F6D358BF987EFC292B1E55CAB7) can be applied. A [different argument](../../unf/copying-jumps/UNF-extenders.md) targets a proper class of cardinals of maximal Mitchell order. The [supercompact bound](../../unf/copying-jumps/UNF-supercompact.md) needs an additional covering result.

**Why keep it.** Unique reduction extends any coloring of the roots to a coloring invariant under all jumps. Without closure under copying, disjoint copies of successive suffixes suffice. The amount of lower-bound strength added by confluence itself is open. Vopěnka is an upper hypothesis here.

## 4. A Family of Arrows

Use the fixed-level form to make the calibration visible. Write $[j]=\{1,\ldots,j\}$, $S_j=S\cap[j]$. Compare subsets of $[n]$ lexicographically by membership bits with $1>0$.

$A_d$ for $d\ge1$ asks that for every $k\ge4$ some $n\ge d+k+1$ work. Use rows $x\in\{0,1\}^{2n}$ and columns
$$
Y=\{S\subseteq[n]: S\cap[d]\ne\varnothing\}\cup\{\{d+1,\ldots,n\}\}.
$$
A diagram consists of $k$ arrows $(x,T)\to(x,S)$ with distinct starts, loops allowed. Two diagrams conflict if they disagree at a shared start.

Given any family such that each choice of $2^n$ rows contains $|Y|^k$ pairwise conflicting members supported on those rows, find a member and $k\le a<h\le n$ such that

1. After projecting every point to its first $2h$ row bits and first $h$ column bits, each end in the member is a start somewhere in the family.
2. Each arrow either stops with $S=T_h\subseteq[a]$, or advances with $S_h\ge T_h$ and $|S_h|>a$.
3. Advancing arrows on the same row have the same full destination. For any two advancing arrows on distinct rows, both third-smallest destination elements have the parity of the first differing row position, counted from 1.

The [diagonal form](../../measurable/arrows/Arrows.md) is equivalent over PA to $\forall d\ge1\, A_d$. It sets $d=k$, omits the extra column and only asks $n>k$. Erasing condition 1 gives an elementary solution in that form.

**Fixed-level bounds.** For $M_d=\mathrm{ZFC}+\text{at least }d\text{ measurables}$, the proposed PA implications for each standard $d\ge1$ are
$$
 A_{d+2}\ \Longrightarrow\ R(M_d)\ \Longrightarrow\ A_d.
$$
Here is the index check. The arrow reductions give $A_i\leftrightarrow L_i$. The [one-board proof](../../measurable/grid-and-path-windows/One-board-leftmost-paths.md) gives $L_{d+1}^+\Rightarrow R(M_d)\Rightarrow L_d$. To see $L_{d+2}\Rightarrow L_{d+1}^+$, put the extra A entry at $(0,0)$ in the last grid, which has no delay. Give all its remaining entries only the empty path. A live answer in one of those entries fails the very next inspection. In the last round replace it by an empty path of the same side in an original grid. Real attacks and cuts carry over unchanged. This finite padding argument avoids claiming a lower bound at the wrong level. No single uniform reflection theorem for the union is inferred.

**Comparison.** [Friedman's FOM 406, Thm. 3.2](https://www.fomarchive.ugent.be/2010-March/014488.html) announces a Ramsey-to-measurable consistency interval. The interesting target here is the dependence of soundness on the number of measurables.

## 5. Greedy Words with swaps

For each $m\ge1$, $S_m$ asks the following for all $n,d\ge2$ and all sets $P$ of ordered triples of distinct positions in $[2d]$. Find a finite chain $A$ in $m$ consecutive nonempty intervals, a permutation $s_a$ for each $a$ swapping disjoint pairs of letters below $a$ and fixing everything else, a set $K\subseteq A^d$, and
$$
 \varnothing=X_{-1}\subseteq X_0\subseteq\cdots\subseteq X_n=A.
$$
All interval minima belong to $X_0$. In each interval $I$ the maxima $b_i=\max(X_i\cap I)$ for $0\le i\le n$ strictly increase.

For distinct words concatenate the lexicographically larger first. They are neighbors exactly when each triple of $P$ reading three different letters $a,b,c$ satisfies $s_a(b)=c$.

* For $0\le i<n$, require $s_a(x)\in X_{i+1}$ for $a,x\in X_i$. For $w\in X_i^d$, membership in $K$ is equivalent to having no lexicographically earlier neighbor in $K\cap X_{i+1}^d$.
* For every interval $I$ and $0\le i<j<n$, some $a\in X_{j+1}$ moves letters only in $I$, with least moved letter $b_i$ sent above $b_j$. For that same $a$ require $w\in K\iff s_a(w)\in K$ letterwise for all $w\in(A_{\le b_j}\cup X_{i-1})^d$.

**Bounds.** Let $V_m$ be ZFC plus at least $m$ Vopěnka cardinals, $V_0=\mathrm{ZFC}$. The [draft](../../vopenka/greedy-words-swaps/strength.md) gives $V_m\vdash S_m$ and $\mathrm{ZFC}\vdash S_m\to\operatorname{Con}(V_{m-1})$. Its most interesting conclusion over ZFC is
$$
 (\forall m\ge1\ S_m)\ \longleftrightarrow\ \operatorname{Con}\left(\bigcup_{m<\omega} V_m\right).
$$
The theory has separate numeral axioms. The argument uses compactness and bounded coding. No equivalence over PA or with soundness is claimed. The [sparse version](../../vopenka/greedy-words-swaps/README.md) allows just seven triples per position, each triple meeting both halves. Arbitrary patterns can still encode logical gates. This is the main reservation under the model-fragment criterion.

## Why these five

[Exact and Cover](../../supercompact/exact-and-cover/Strength.md) fell into the finite-subtlety interval. [Common-source copies](../../supercompact/exact-and-cover/Weaker-bounds.md) have a regressive $\omega$-Erdős upper bound. The lower bound for full Shared Team Prices still comes from the Friedman fragment. None currently gives comparable evidence for a new strongly compact or supercompact calibration. The best targets for narrowing an actual gap are the measurable index shift and fixed hugeness. The priority question is especially interesting for the Woodin tree problem and the Vopěnka diagonal.
