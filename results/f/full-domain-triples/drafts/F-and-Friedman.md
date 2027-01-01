> **Provenance.** Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/drafts/F-and-Friedman.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped; one word restated. Not peer reviewed.

# Where F stands relative to Friedman’s finite principles

> **Historical comparison.** This note predates the proposed reduction of Proposition B to F in [All finite subtleties](F-all-finite-subtleties.md) §9. For current bounds see the [program summary](../README.md).

26 December 2026 · Conditional research note · [Project criteria][guide]

**The main comparison is still open.** The interval proposed for F contains the finite subtle hierarchy of Harvey Friedman’s published Proposition B. Neither direction between F and B has been established here. The argument below potentially moves F above the finite Mahlo benchmark. It depends on unverified parts of the earlier draft, especially §§3, 6 and 7 of `F-two-copies-Mahlo.md`.

## Two different finite questions

F asks for arbitrarily many marked levels in a finite left-distributive table. Require $e*x=x$, $x*e=e$, $x*(y*z)=(x*y)*(x*z)$, and that $x\le y$ iff $L_x^3(y)=e$ be a total preorder, with $L_x(y)=x*y$. Write $\delta(x)$ for the level of $x$ and $x(i)$ for its induced action on levels. Each increasing triple of marks below the top must have a row with $\delta(x)=a$, $x(a)=b$ and $x(b)=c$. For every four marks $a<b<c<d$, some such row must also have $x(i)<d$ whenever $i<c$. This last test can be checked at $c-1$. Delete label 1 from the 32-element classical Laver table in residue notation. On the original valuation levels $0,1,2,4$, the four triple witnesses in lexicographic order are $17,13,3,2$. Row 17 meets the additional test.

In [Friedman’s Proposition B][B], for each dimension $k$ and size $p$, a sufficiently large finite grid must work for **every** suitably decreasing assignment of functions to subsets. Somewhere in the assignment one function takes at most $k^k$ distinct regressive values on a subgrid $E^k$ with $|E|=p$. The key issue is controlling arbitrary input data by finding a regular configuration. In F the issue is constructing a single multiplication table where many prescribed short trajectories coexist. Distributivity transports them through each other. The proposed lower argument uses the extra domain to copy an earlier chain twice.

Both questions have a $\forall\exists$ arithmetic formulation with finite verification. Different mathematical mechanisms leave room for the same proof-theoretic strength.

## The comparison that matters most

Let $S$ be ZFC plus a separate axiom “there is a $k$-subtle cardinal” for every positive standard $k$. Let $S^+$ use the single sentence with an internal universal quantifier over $k$. Write $R(U)$ for uniform arithmetic $\Sigma^0_1$ reflection for $U$, equivalently soundness on halting assertions, and $C(U)$ for consistency.

Friedman proves $S^+\vdash B$ and $\mathrm{ZFC}\vdash B\to C(S)$ in [Theorems 3.14, 4.18 and 5.91][B]. His introduction conjectures equivalence with $R(S)$. The cited result does not supply that equivalence. The [finite subtle hierarchy][sub] is substantially above finite Mahlo iteration.

Following the [project comparison test][plan], a sufficient target is
$$
              \mathrm{PA}\vdash F\to R(S^+).
$$
Indeed, instantiate the fixed proof of B in $S^+$ at each pair of numerical parameters. The remaining assertion that a suitable bound exists is $\Sigma^0_1$ because every assignment at a given size can be checked by finite search. Reflection yields B. Conversely, a PA proof of $B\to F$ would then allow $S^+$ to prove its own consistency. This gives strictness over PA if $S^+$ is consistent. For the exclusion alone, $F\to C(S^+)$ over PA would suffice. Mere $C(S)$ would leave the gap.

## The Mahlo comparison can be sharpened

The previous draft gives a proper class of ordinary Mahlo cardinals. That conclusion by itself does not justify silently passing to all finite iterations. Here is a proposed extra argument using the stronger intermediate statement in §7.

Use that draft's ambient Zermelo universe $V$, transitive set interpretations $N_c\prec N_d$, and their ordinal heights $\kappa<\lambda$. Assume the comparison verified there for each fixed ambient formula with old parameters,
$$
 V\models\varphi(\kappa,\vec a)\leftrightarrow\varphi(\lambda,\vec a)
              \qquad(\vec a\in N_c).
$$
Also assume the certificate comparison of §7B. Every constructible set of $N_d$ is certified in $V$ by a set-length constructible hierarchy with satisfaction data and coherent well-orders. A nonempty definable collection of certified objects has a uniquely selectable first member. The definition is uniform and needs no new parameters.

Let $M_0$ mean strongly inaccessible and $M_{n+1}$ mean strongly inaccessible with stationarily many $M_n$ below it. This convention suffices for the finite levels in [Friedman’s MAH and MAH⁺][ma]. Let $D_0(\tau)$ be the original ambient failure predicate of §7C. It says $\tau\le\omega$, or there is a certified cofinal map from a smaller ordinal into $\tau$, or there is a certified injection of $\tau$ into the power set of a smaller ordinal. Define
$$
 D_{n+1}(\tau)\ \longleftrightarrow\
 D_0(\tau)\ \lor\
 \exists C\big(C\text{ is a certified club in }\tau\
               \land\ \forall \xi\in C\,D_n(\xi)\big).
$$

**Uniformity.** This is one formula with a number parameter. For a bound $\beta$, start with the subset of $\beta+1$ defined by $D_0$ and apply the displayed rule by Separation on $\beta+1$, keeping the finite sequence of subsets. Ordinary finite induction gives existence and uniqueness, and restriction to a smaller bound commutes with each step. Thus the comparison can be applied with $n$ among the old parameters. No truth predicate for a variable family of ambient formulas is needed.

**Induction.** The earlier argument gives $\neg D_0(\kappa)$. Suppose $\neg D_n(\kappa)$ but $D_{n+1}(\kappa)$. Choose the first certified club witnessing the latter at $\kappa$. The same definition at $\lambda$ gives a club whose membership below $\kappa$ agrees pointwise, by comparison with parameters $n$ and $\xi<\kappa$. Hence the second club contains $\kappa$ by closure. This implies $D_n(\kappa)$, a contradiction. The induction is internal over the common natural numbers, since the premise about the two first clubs and their membership is uniform in $n$.

In the other direction, failure of $M_n(\tau)$ in $L^{N_d}$ implies $D_n(\tau)$ in $V$ for $\tau<\lambda$. At zero use §7C. At a successor, either inaccessibility already fails or there is a club in the inner model avoiding the previous level. That club is certified, closed and unbounded also in $V$, and each point satisfies the previous failure predicate by induction. This induction can likewise be carried out in $V$ with the set $N_d$ as parameter, using the fixed formula for the finite hierarchy relativized to its constructible class. This parameter is used only for the comparison of failure predicates. It must not occur in the selection of the first club above.

It follows conditionally that $L^{N_d}$ sees the **same** $\kappa$ satisfying every $M_n$. Reflect “above $\alpha$ there is such a cardinal” to $L^{N_c}$ for every old ordinal $\alpha$. With the arithmetic interpretation of the previous note this would give $R(\mathrm{MAH}^+)$ from F over PA, and in fact reflection for a theory asserting unboundedly many simultaneous witnesses. This extension has not been independently verified.

Thus a finite $\Pi^0_2$ statement proved by $\mathrm{MAH}^+$ with the usual uniform finite check would follow by instantiation and reflection. It could not imply F over PA under the consistency assumption and the draft argument. See [FOM 216][m216] for an announced finite Mahlo comparison. The argument leaves the subtle benchmark unresolved.

## Other Friedman claims

[FOM 406, Theorem 3.2][m406] announces a finite tower result between Ramsey and measurable consistency. Its stated range also fits inside the proposed interval. The printed statement has a free size parameter, so this is a lead rather than a calibration used here.

The same post uses HUGE for the scheme of all positive finite orders of hugeness and announces a different equivalence with $C(\mathrm{HUGE})$. If the previous upper argument from one 2-huge cardinal holds, HUGE proves F. Assuming consistency, PA then cannot prove $F\to C(\mathrm{HUGE})$. That observation alone gives no reverse implication. Check the convention and the proof separately for each such announcement, as discussed in the [project prior-art review][prior].

**Decision — continue.** Audit the two-cutoff comparison first. The open step for Proposition B is to obtain simultaneous coherence for higher-arity regressive assignments, or to find a different direct reduction. Iterating the club argument keeps using a single membership question at a time.

[guide]: ../../../../method/criteria.md
[B]: https://emis.muni.cz/journals/Annals/148_3/friedman.pdf
[sub]: https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/subtlecardinals-1tod0i8.pdf
[ma]: https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2020/08/TangibleIncomReport080920.pdf#page=27
[plan]: ../../../program/questions-by-cardinal/README.md
[m216]: https://fomarchive.ugent.be/2004-June/008250.html
[m406]: https://fomarchive.ugent.be/2010-March/014488.html
[prior]: ../../../../literature/woodin-hugeness/woodin-hugeness-prior-art.md
