> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 6 links remapped; working-process wording cut or restated. Not peer reviewed.

# Full-domain triples, one column and the next lower bound

27 December 2026 · Summary and open steps · [Project criteria](../../../method/criteria.md)

**Current decision. Continue on F.** [Truth above the first image](F-truth-above-the-image.md) gives the latest proposed lower bound. Write $R$ for uniform arithmetic $\Sigma^0_1$ reflection. The notation $T_s$ here is local to this note.
$$
 \mathrm{PA}+F\vdash R(T_*)\ \Longrightarrow\ R(T_s)
 \ \Longrightarrow\ R(T_i)\ \Longrightarrow\ R(T_\omega^{\rm rank})
 \ \Longrightarrow\ R(T_1^{\rm rank})\ \Longrightarrow\ R(T_{\rm deep}).
$$

* In $T_s$, retain the single graph with unboundedly many extendible targets from $T^+$ below. At each witnessing pair $a<b$ every $x\in V_b$ is in the range of some elementary $h:V_a\to V_b$ sending its critical point to $a$. This map also preserves truth between $V_{s(a)}$ and $V_{s(b)}$ on parameters in $V_a$, with $a$ moving to $b$. Here $s(t)$ is the first inaccessible $d>t$ with $V_t\prec V_d$. The additional version $T_*$ permits a fixed family of predicate parameters on each side.
* The four arrows starting at $R(T_s)$ are strict assuming consistency of the stronger theory in each comparison. The intermediate heights are the next inaccessible, $t+\omega$ and $t+1$. No strictness is claimed for the family refinement. An almost 2-huge cardinal or unrestricted $\Pi_2$-ESR suffices for $R(T_s)$. A huge cardinal suffices for $R(T_1^{\rm rank})$. These upper comparisons are about the theories extracted from F.
* The key is to compare what an early condition forces about higher ranks. Homogeneity lets those tests quantify over the new subsets in the final ZFC model. The remaining obstacle to a huge measure is taking each such subset as an individual input. Sections 2–4 give the proof and the precise restriction. Section 5 gives the strict comparisons independently of the forcing argument.

The proposal has had informal adversarial review and depends on the earlier interpretation, proof transformation, iteration and its homogeneity. There is no Lean verification here.

## Previous lower bounds

[Iterated coverage and the measure at the endpoint](F-coverage-and-endpoint.md) proposes two lower bounds, with $R$ denoting uniform arithmetic $\Sigma^0_1$ reflection.
$$
 \mathrm{PA}+F\vdash R(T_{\rm deep}),\qquad
 \mathrm{PA}+F\vdash R(T_{\rm measure}).
$$

* With Choice, every object in a target rank is covered by an elementary map whose critical point leads to a smaller pair with the same coverage up to its own maximum possible depth. The theory $T_{\rm deep}$ proves reflection for the earlier $T^+$ even when that theory includes the optional coverage clause. Section 5 proves the strict comparisons under the corresponding consistency assumptions. Unrestricted $\Pi_1$ exact structural reflection proves reflection for this new lower theory. This comparison leaves the strength of F itself open.
* In ZF we can include the endpoint cell and get a graph on the full power set. The resulting $T_{\rm measure}$ has arbitrarily high cardinals $a$ with fine normal $a$-complete ultrafilters of the huge type at arbitrarily high targets. The first successor collapse adds new predicates outside the measured domain. See §6 for the specific obstruction.

[The full-rank argument](F-full-rank.md) supplies the underlying comparison and the previous bounds
$$
 \mathrm{PA}\vdash F\ \Longrightarrow\ R(T^+)\ \Longrightarrow\ R(E_{\rm full})\ \Longrightarrow\ R(D_\omega).
$$
Here $T^+$ adds to ZFC the assertion that for arbitrarily high $p$ there are arbitrarily high inaccessible $q$ and a graph $f$ elementary from $V_q$ into $V_d$ for arbitrarily high extendible $d$, with critical point $p$ and $f(p)=q$. The graph can depend on $p,q$. This implies a proper class of super almost huge cardinals by [Bagaria–Lücke, corrected Lemma 8.1](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf). No lower bound of hugeness with Choice is claimed.

The key is a different use of the simultaneous triples. On one edge only the first position needs the full initial segment fixed. That transfers low qualification. The other positions can move more levels, allowing a comparison of the two complete rank segments. The next critical point is aligned with the target rank so the two endpoints used for the lower lift are regular. This route does not assume the iteration result below.

**Status.** These are theoretical drafts with adversarial informal review. There is no Lean check of the lower bounds. The full-rank draft specifies its dependencies on the older label interpretation, graph, collapse iteration and arithmetic coding. Its finite construction in §§1–2 can be checked separately. The iterated coverage argument uses those same imports.

## Earlier separation and iteration

* [The finite construction and iteration](F-internal-C.md) gives the proposed $F\Rightarrow R(T+\{C_r:r\in\mathbb N\})\Rightarrow R(T_\omega)$, where $T=E_{\rm sch}$, $T_0=T$, $T_{i+1}=T_i+R(T_i)$ and $T_\omega=\bigcup_i T_i$. The first six sections give the finite argument. The last two use the older interpretation and forcing drafts.
* [The direct arithmetic proof](F-C-separation.md) gives the shorter $F\Rightarrow R(\mathrm{PA}+C)$ using only numbers and finite columns after the finite construction. Thus if $\mathrm{PA}+C$ is consistent, it cannot prove F. For the quickest independent check start here alongside §§1–6 of the finite construction.

The distinction between supplying a new witness in a table and bounding its code in the selected arithmetic is crucial.

## The question to keep fixed

In a finite nonempty table put $L_x(y)=x*y$. Ask for a distinguished $e$ with
$$
  e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z),
$$
and require $x\le y$ iff $L_x^3(y)=e$ to be a total preorder. Write $\delta(x)$ for the level in the quotient chain, with top $\delta(e)$. Write $x(\delta(y))=\delta(x*y)$.

For $F(k)$ mark $k$ levels below the top. Each marked $a<b<c$ requires a row $x$ with $\delta(x)=a$, $x(a)=b$, $x(b)=c$. For each further mark $d>c$ some such row must also satisfy $x(i)<d$ for **every** level $i<c$, including unmarked ones. F asks for all $k$.

For a small example, in the classical size-32 residue table delete 1. Mark valuation levels $0,1,2,4$. Witnesses in lexicographic order of triples are $17,13,3,2$. Row 17 works for the quadruple. The interval condition is automatic here. The [original examples and proof][L] discuss the general condition. Deleting it altogether gives an [elementary construction][triple].

## Earlier finite improvements

* **Finite theorem.** [Reusing the auxiliary rows](F-linear-columns.md) gives $F(2H+3+3L)\Rightarrow C(H,L)$ over PA. In particular $F(5n+3)\Rightarrow C(n)$, improving the former quadratic mark budget. Only $4n$ specified rows and $e$ are needed as generators. The same lower list works throughout. A second action agrees with the main row on the entire initial interval below one fixed mark, then jumps past all the double images at the next input. The crucial calculation is equation (4) of that note.
* **Quantitative lower bound.** [Witness size](F-size-lower.md) applies the proposed reflection bound to that subalgebra. Take computable $h,g$ provably total in $E_{\rm sch}$, with $g(n)\ge n$. For arbitrarily large $n$, throughout $n\le m\le g(n)$ every such subalgebra of every $F(5m+3)$ witness has more than $h(m)$ elements. The estimate leaves eventual domination open. It is conditional on the lower proof for $C$. The analogous total-table bound needs only the lower proof for F.
* **Review.** [The recursive-union review](F-uniform-referee.md) finds the new proof transformations sound on paper under the listed imports. It gives a test for the first potentially missing degree in a single forced rank and explains why bounding *all* the selected integers by source numerals would contradict incompleteness. There has been no independent reconstruction here of the entire earlier graph interpretation or collapse iteration.

## Reflection strength

Use arithmetic uniform $\Sigma^0_1$ reflection $R(T)$, with PA as comparison base. Write $e(m)$ for existence of inaccessible $p<q<d$, some $q<t<d$ and an elementary $i:V_q\to V_t$ satisfying
$$
 \operatorname{crit}(i)=p,\quad i(p)=q,\quad \sup i\,''q=t,\quad
 V_p\prec V_q\prec V_t\prec_{\Sigma_m}V_d .
$$
The theory $E_{\rm sch}$ adds a separate such assertion to ZFC at each positive numeral. $D_\omega$ adds the single assertion $\forall m\ge1\ e(m)$. The difference is whether every degree inside the selected model is covered, including ones beyond every numeral of the arithmetic doing the construction.

The earlier paper comparisons, with $T_X=\mathrm{ZFC}+X$, are

$$
 R(T_B)\ \Longrightarrow\ F\ \Longrightarrow\ C\
          \Longrightarrow\ R(E_{\rm sch})\
          \longleftrightarrow\ R(T_{<\omega}).
$$

Here $B$ is the [previous upper hypothesis for F][U]. The lower proof uses [the one-column argument](F-one-column.md) and [the union argument](F-uniform-reflection.md), with the dependencies recorded there. The comparison with $T_{<\omega}$ concerns the recursive union of the fixed diagram degrees with shared constants. The argument recovers any finite part of the isolated two-pair theory $G$ from a sufficiently high degree of the scheme. Assuming consistency of $D_\omega$, an improvement to $R(D_\omega)$ therefore has to use more than $R(G)$.

## What C taught us

The whole one-column question $C$ asks for $n$ successive moves over a single list $s_0<\cdots<s_n$ of ordinary levels, for every $n$. Start at $w=s_n$. Choose a row $P$ at $s_0$ with $P(s_0)>w$ and $P^2(w)<\infty$. For each $1\le i\le n$ a competing row at $s_0$ must agree with $P$ through $s_{i-1}$ and send $P(s_{i-1})$ at most to $P(s_i)$. Update $w$ to $P^2(w)$. Composition here is on levels. The [size-64 failed move](F-one-column.md) shows why the competing rows matter.

The earlier lower proof through C uses the new first image to clear the entire old chain, the double application to carry it, and the competitors to create edges. It can discard almost all the other triple choices. Conversely [the improved upper proof for C](C-endpoint-upper.md) can choose auxiliary trees first and then ask the main tree to work at just two specified inputs. This is how it avoids constructing one row that covers an interval of levels generated later.

The resulting sufficient hypothesis $J$ for $C$ is strictly below $B$ in arithmetic reflection, assuming consistency as in that note. It still proves reflection for hugeness. Neither comparison places a lower bound of hugeness on F or $C$. The new proposed separation above uses a different argument. See [the first review](F-one-column-referee.md) and [the endpoint review](C-endpoint-referee.md).

**Correction to the closing suggestion of the first C draft.** Under the fixed-degree lower bounds and consistency, $E_{\rm sch}\nvdash C$. A single proof uses a maximum degree $m$, so the corresponding theory would prove its own consistency. The open reversal is $\mathrm{PA}+R(E_{\rm sch})\vdash C$. The new proposed separation rules out using a reversal from C to F under consistency. I would return to this only for implications that help decide F.

## Open next steps on F

1. Check the [higher-rank argument](F-truth-above-the-image.md) against the original graph argument and iteration. Focus on the choice of stopping ranks using a common low parameter in §2, then the prefix homogeneity in §3.3.
2. Check the [full-rank argument](F-full-rank.md), especially (9) against the original graph record and the use of regular direct limits in §5. The [shared-column note](F-shared-columns.md) explains the earlier obstruction. Full fixation at every position remains a separate finite question.
3. Try to extend the endpoint map to names at the successor collapse as in [the endpoint argument §6](F-coverage-and-endpoint.md), or recover a full measure without this extension. Raising the height of the quantified truth test alone leaves this issue open.
4. Independently audit the [direct separation proof](F-C-separation.md) and [the iteration argument](F-internal-C.md). The [auxiliary comparison approach](F-auxiliary-comparison.md) remains open, although the new route bypasses its rank cost.

The nearest precedents are [Hu §§5–9,12][Hu] and the [two-copy draft][L]. The [literature review][lit] covers related LD systems, the one-generator check, and why the LT comparison requires attention. There is no new priority or LT separation claim here. All new predicates on interpreted ranks are proof devices. The finite witness test remains unchanged.

[old]: ../exact-structural-reflection/README.md
[U]: ../exact-structural-reflection/F-almost-2-huge-upper.md
[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[triple]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[lit]: ../../../literature/f-hugeness/F-hugeness-literature-review.md

