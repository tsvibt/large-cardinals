> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-upper-seeds/guesses.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped. Not peer reviewed.

# Every possible guess below one covering measure

Use the old predicate family $B_a$ of [the setup][O], with $a$ supercompact. An old list has a tagged code in $B_a$. We ask whether an old singleton list guessing a predicate on a measure-one set must guess it along an **old unbounded** set. This fails even when keeping the answers to a separate prescribed old list, the directedness property of [Chains][C] and a common Mitchell upper bound. We also treat the least-counterexample form of the list in [Rows][R].

## 1. A relative anticipation theorem

Let $\mathcal D_t^\infty$ be the normal measures on $t$ which project from supercompactness at every height. At height $\rho\ge t$ use a normal fine $t$-complete measure on $\mathcal P_t(\rho)$ and project by $z\mapsto z\cap t$. We allow two choices of the class $\mathcal D_t$ below. Take either $\mathcal D_t^\infty$ itself, or its subclass satisfying $\Psi(t,\mu)$ of [C, §5][C]. Recall that $\Psi$ asks for a Mitchell predecessor agreeing with $\mu$ on any prescribed list of at most $t$ subsets of $t$ and giving the same values as $\mu$ on at most $t$ prescribed representatives of predecessors. Using the explicit operation $A_F(\mu)$ of [C], the check of $\Psi$ involves only sets of rank below $t^+$ and is absolute given this rank.

Fix one old list $\vec X=\langle X_i:i<a\rangle$ of subsets of $a$. Put
$$
             p(\mu)=\{i<a:X_i\in\mu\}.
$$

**Theorem.** There is one old list $L_\eta\subseteq V_\eta$ at inaccessible $\eta<a$ such that for **every** $\mu\in\mathcal D_a$ and every $P\subseteq V_a$ there is $\tau\in\mathcal D_a$ with
$$
       p(\tau)=p(\mu),\qquad
       S_L(P)=\{\eta<a:\eta\text{ inaccessible},\ L_\eta=P\cap V_\eta\}
                   \in\tau.                                      \tag{1}
$$
The list can depend on $\vec X$ and the choice of requiring $\Psi$. The theorem is simultaneous for all realizable answers to $\vec X$.

**Construction.** Use a Laver recursion with a restriction on the permitted projections. Fix an old well-order $w$ of $V_a$. Recursively define $\ell:a\to V_a$. At inaccessible $\eta<a$ with $\ell\,''\eta\subseteq V_\eta$, use
$$
       X_i^\eta=X_i\cap\eta\quad(i<\eta),\qquad
       p^\eta=\{i<\eta:\eta\in X_i\}.
$$
At a cardinal $\rho\in[\eta,a)$ allow a normal fine $\eta$-complete measure $U$ on $\mathcal P_\eta(\rho)$ just when its projection $n$ satisfies
$$
                X_i^\eta\in n\iff i\in p^\eta\qquad(i<\eta),
$$
and, in the second version, $\Psi(\eta,n)$. This local test demands no additional projection heights. A target $x\in H_{\rho^+}$ is anticipated if some allowed $U$ has
$$
                      j_U(\ell|\eta)(\eta)=x .
$$
Take the least such cardinal $\rho$ at which some target is missed, and set $\ell(\eta)$ to the $w$-first missed target at this cardinal. Use the empty set if the stage is skipped or no target is missed. Put $L_\eta=\ell(\eta)$ when this is a subset of $V_\eta$, and use the empty set otherwise.

All local tests are computed in $V_a$. In particular the ultrapower value can be computed from the functions on $\mathcal P_\eta(\rho)$ into $V_\eta$, by collapsing their quotient and reading the representative $z\mapsto\ell(z\cap\eta)$ with defaults. This quotient contains all predecessors needed for that value. All these computations have bounded rank below $a$ by inaccessibility. The recursion defines an old list by higher definable closure. It uses $w$ and $\vec X$ as predicates, with no use of $B_a$ in the recursion itself.

**Proof of anticipation at $a$.** Fix $\mu\in\mathcal D_a$. For each cardinal $\rho\ge a$ consider the analogous anticipation problem with $\ell$, $\vec X$, and $p(\mu)$ replacing the stage data. Suppose a target is missed. Take a supercompactness ultrapower $j:V\to N$ projecting to this same $\mu$, with $j(a)>\rho$ and closure sufficiently high for all tests through $\rho$ to be correct. This is possible since the tests, including the quotient computations just specified, are set-sized. At stage $a$ of the moved recursion,
$$
              j(\ell)|a=\ell,\quad j(\vec X)_i\cap a=X_i,\quad
              a\in j(\vec X)_i\iff i\in p(\mu)\qquad(i<a).
$$
Thus $j(\ell)(a)$ is a missed target $y$ at some cardinal $\rho'\le\rho$.

Project the ultrapower to $\mathcal P_a(\rho')$ by the seed $j\,''\rho'$. The resulting $U$ is allowed, since its projection on $a$ is precisely $\mu$. The factor from $\operatorname{Ult}(V,U)$ to $N$ fixes all ordinals through $\rho'$ by the order-type representations using initial segments of the seed. It fixes all of $H_{(\rho')^+}$ by coding transitive closures on $\rho'$ and using closure of the smaller ultrapower under $\rho'$-sequences. Consequently $j_U(\ell)(a)=y$, a contradiction.

In particular each $P\subseteq V_a$ is anticipated at every cardinal height $\rho\ge a$. At the seed $a$ we have $j_U(P)\cap V_a=P$, so the corresponding projection on $a$ contains $S_L(P)$. Among the set of normal measures on $a$ satisfying these decisions and the optional $\Psi$, one must project at arbitrarily high cardinals. Otherwise take a common bound on their projection heights. By projecting down, that measure belongs to $\mathcal D_a$, proving (1). $\square$

## 2. Preserving a common Mitchell upper bound

Assume the unbounded covering hypotheses and let $\lambda$ be the distinguished covering measure of [C, §1][C]. In both versions of §1, for **every** $P\subseteq V_a$ one can take
$$
                   \tau_P\triangleleft\lambda,\qquad
                   p(\tau_P)=p(\lambda),\qquad S_L(P)\in\tau_P,
                   \qquad \tau_P\in\mathcal D_a .                  \tag{2}
$$

Work in $M=\operatorname{Ult}(V,\lambda)$. First there is $m\in M$ such that $M$ sees $m\in\mathcal D_a$, with $p(m)=p(\lambda)$ externally. As in [Mitchell predecessors, §1][M], on a $\lambda$-large set take covering maps $h_\xi$ of critical point $\xi$ hitting $\vec X$, with $n_\xi$ the measure derived at $\xi$ and $h_\xi(n_\xi)=\lambda$. Require the target rank to exceed $a^+$ by hitting $a^+$ as well. For $i<\xi$, the preimage of $X_i$ is $X_i\cap\xi$, so $X_i\cap\xi\in n_\xi$ iff $X_i\in\lambda$. Each $n_\xi$ projects from supercompactness at every height by the trace argument there. Also $\Psi(\xi,n_\xi)$ holds by transfer from $\Psi(a,\lambda)$, since the rank bounds on the tests give correctness in both open ranks. Take $m=[\xi\mapsto n_\xi]_\lambda$ and apply Łoś.

The construction of §1 inside $M$ from $w,\vec X$ gives the same $\ell,L$, since $M$ has all subsets of $V_a$ and the recursion below $a$ uses only the true open rank and these predicates. The proof of anticipation there uses $m$, which witnesses supercompactness of $a$ in $M$. It needs no old predicate family in $M$. For any $P\subseteq V_a$, obtain $\tau_P$ there using (1). The decisions about $p$ and $S_L(P)$ are absolute. For the remaining assertions write $\tau_P=[F]_\lambda$ with $F(\xi)$ a local measure almost everywhere. In **any** supercompactness ultrapower $j$ projecting to $\lambda$, $j(F)(a)=\tau_P$, by testing every $Y\subseteq a$ at $j(Y)\cap a=Y$ as in [M, §1][M]. Thus $j(F)(a)$ satisfies the internal all-height projection assertion and the required $\Psi$, by transfer of the same large set of local tests. Take $j$ with arbitrarily high closure to obtain these conclusions in $V$. This proves (2).

Distinct $P$ have bounded intersection of their guessing sets, so (2) supplies $2^a$ different predecessors. For $P\notin B_a$, **no unbounded subset of $S_L(P)$ is old**. Otherwise the union of the entries along that subset defines $P$ from old parameters. There are $2^a$ such $P$ since $|B_a|=a$.

In particular take $\vec X$ to be the list of all decision tests for a fixed old sequence of [Rows, §3][R]. The entire original answer is unchanged across (2). The additional old list can still give every possible answer. By [C, §5][C], if $\Psi$ is imposed, each new measure can itself support a chain of length $a^+$ below it agreeing on all old subsets of $a$. Thus all the measures of that chain still guess the same $P$ on measure-one sets. Indeed each coordinate test $\{\eta:y\in L_\eta\}$ is old and the singleton-list calculation in [R, §3][R] applies.

## 3. Even the least-counterexample format allows arbitrary valid answers

Suppose $r<a$ is supercompact and $W(r,a)$ fails. Here $r$ need **not** come from a covering. There are such $r$ under the unbounded covering hypotheses by [Minimal heights, §6][B]. Call a counterexample at $(r,t)$ eligible if it belongs to every normal fine $r$-complete measure on $\mathcal P_r(t)$. An eligible counterexample exists at $a$ by [the selector equivalence][S], as used in [Decisions][D].

We may choose a second old well-order of $V_a$ so that the list of [D, §1][D] using this well-order as its tie breaker realizes **every eligible counterexample** $P$ at $(r,a)$ as its answer under a measure as in (2). The prescribed old tests $\vec X$ can still be those of the first well-order.

Indeed order first by rank. Within rank $\eta$, put $L_\eta$ first if defined and of that rank, then use the old well-order $w$ for all remaining ties. This new well-order is old. Every weakly stationary family at $(r,\eta)$ for inaccessible $\eta>r$ has rank exactly $\eta$, since its members have bounded rank there and it covers every ordinal below $\eta$ by the constant closure tests. For the measure $\tau_P$ in (2), almost every $\eta$ is relevant to [D] and $P\cap V_\eta$ is eligible at $(r,\eta)$. To see this take a supercompactness ultrapower projecting to $\tau_P$ with closure high enough for the eligibility tests at $a$. The preimage condition holds at $a$ because the moved $P$ restricts to $P$ itself. Intersect with $S_L(P)$. At these lengths the modified rule chooses precisely $P\cap V_\eta$. Thus its answer is $P$.

There are $2^a$ eligible counterexamples, by arbitrarily varying membership of the singleton subsets of $a$ in one of them. The measure-one assertions survive by fineness. Weak stationarity follows from membership in a normal fine measure, and nonreflection survives because one may enforce infinitude in an excluding test. Explicitly, given a test $d$ on a point of order type $r$, choose distinct markers $c_n$ for $n<\omega$. Send each finite initial set $\{c_i:i<n\}$ to $c_n$. For each finite input $u$ put the output $d(u)$ at $u\cup\{c_{k(u)}\}$ with $k(u)$ chosen larger by at least two than every marker index in $u$, using $k(u)=1$ if none occurs. These new inputs are distinct and never initial sets. Any set closed under the combined test contains all markers and is closed under $d$. Complete the function arbitrarily elsewhere.

Thus even in this format $2^a$ many answers to the second list admit no old unbounded subset of their sets of correct guesses. The construction changes the well-order and varies the answering measure within one prescribed list of decisions. It gives no negative conclusion about the designated covering critical point or the specific answer of the fixed top $\lambda$.

[O]: ../rank-and-extensions/factor.md
[R]: ../comparison-codes/rows.md
[C]: ../comparison-codes/chains.md
[M]: ../comparison-codes/mitchell.md
[B]: ../lift-barriers/minimal.md
[D]: ../lift-barriers/decisions.md
[S]: ../selector-lists/reflection.md

## 4. Preserving all sections of an old table

The local tables in [the companion argument](measures.md) give a stronger form of (2). Take one old bit table $D_\eta:S_\eta\to\{0,1\}$ and one old table $G_\eta:S_\eta\to V_a$ for $\eta<a$, where $S_t=\mathcal P(V_t)$. For $y\in S_t$ write
$$
 Z^t[y]=\{\eta<t:D_\eta(y\cap V_\eta)=1\},\qquad
 G^t[y](\eta)=G_\eta(y\cap V_\eta)\quad(\eta<t).
$$
Use $Z[y],G[y]$ for $t=a$. All these definitions allow an external $y$. We will preserve the following additional decisions of a measure $\mu$ at $a$:
$$
 \begin{aligned}
   Z[y]\in\tau &\iff Z[y]\in\mu,\\
   A_{G[y]}(\tau)&=A_{G[y]}(\mu)
              \qquad\text{whenever the right side is defined}.
 \end{aligned}                                                     \tag{3}
$$
Here equality includes definedness. In particular in (2) every new $\tau_P$ is a strict upper bound of all the indicated predecessors represented by sections of $G$ below $\lambda$. The old guessing list may now depend on the tables.

Add these two requirements on the projection $n$ in §1, at stage $\eta$ for all $y\in S_\eta$:
$$
 \begin{aligned}
        Z^\eta[y]\in n &\iff D_\eta(y)=1,\\
        A_{G^\eta[y]}(n)&=G_\eta(y)
             \quad\text{if }G_\eta(y)\text{ is a normal measure on }\eta .
 \end{aligned}                                                     \tag{4}
$$
The old recursion still works below $a$. At stage $a$ of a sufficiently closed ultrapower projecting to $\mu$, every $y\in S_a$ equals $j(y)\cap V_a$. Hence $j(D)_a(y)$ is the decision of $\mu$ on $Z[y]$, and $j(G)_a(y)=j(G[y])(a)$. The latter is normal just when $A_{G[y]}(\mu)$ is defined, in which case it equals that value by the projection calculation of §2. Thus at $a$ the new conditions are exactly (3). Choose the closure in §1 high enough for all the table tests as well. Projecting $j$ to the first missed height still gives the original $\mu$ as base, so the proof goes through.

To get (2) with (3), in the construction of $m$ require the covering at $\xi$ to hit both tables as well. Their preimages are the tables through stages strictly below $\xi$, since all the earlier arguments lie in $V_\xi$ and the preimage values belong to $V_\xi$. For each $y\subseteq V_\xi$,
$$
        h_\xi(Z^\xi[y])=Z[h_\xi(y)],\qquad
        h_\xi(G^\xi[y])=G[h_\xi(y)] .
$$
Since $h_\xi(y)\cap V_\xi=y$, the first equation gives the bit test of (4) for $n_\xi$. If $G_\xi(y)$ is normal, the moved sequence in the second equation has a normal value at $\xi$, so $A_{G^\xi[y]}(n_\xi)$ is defined. For $U\subseteq\xi$,
$$
 U\in A_{G^\xi[y]}(n_\xi)\iff h_\xi(U)\cap\xi\in G_\xi(y)
                                  \iff U\in G_\xi(y).
$$
Thus $n_\xi$ satisfies both tests simultaneously. In $M=\operatorname{Ult}(V,\lambda)$ they say exactly that $m$ satisfies (3) with $\mu=\lambda$, using the moved tables at $a$ as above. This calculation only needs the normal ultrapower to contain every subset of $V_a$, to compute normality on $a$ for its own candidate measures and to compute the defining equations of $A_F$. All these hold by closure under $a$-sequences. Now apply the strengthened §1 internally with $m$ as before. It preserves the tests of $m$, hence those of $\lambda$. The rest of §2 applies unchanged.

## 5. One old table for the new predecessors

In (2)–(3) take the version requiring $\Psi$. A **single old table** $K$ gives witnesses
$$
                      \tau_P=A_{K[P]}(\lambda)\qquad(P\subseteq V_a).
$$
The projections still extend to every height.

At an inaccessible $\xi<a$ and $x\subseteq V_\xi$, choose as $K_\xi(x)$ the $w$-first normal measure $n$ on $\xi$ satisfying the following conditions. Use empty defaults otherwise.

* It projects from supercompactness at every cardinal height in $[\xi,a)$ and satisfies $\Psi(\xi,n)$.
* It satisfies the local decisions on $\vec X$ of §1 and (4) on all indices at $\xi$.
* It contains $\{\eta<\xi:\eta\text{ inaccessible},\ L_\eta=x\cap V_\eta\}$.

These are old tests over the designated higher rank. For existence at $x=P\cap V_\xi$ almost everywhere under $\lambda$, use the **internal** witness in $M$ from §4. There it projects at *every* height, satisfies $\Psi$ and the moved local decisions at $a$, and contains $S_L(P)$. Represent it by a function on $a$. Łoś shows that almost everywhere the local representative satisfies even the unrestricted projection condition in $V$, as well as all the other tests since $j_\lambda(P)\cap V_a=P$. This gives existence for the bounded search.

The chosen representative $K[P]$ therefore gives the desired local decisions, $\Psi$ and membership of $S_L(P)$ at $a$ in $M$. For any supercompactness ultrapower $j$ projecting to $\lambda$, $j(K[P])(a)$ is the very same measure by the projection calculation. It projects there at every cardinal height in $[a,j(a))$, by transfer of the **bounded** search requirement. Taking $j$ with arbitrarily high closure gives projection at every height in $V$ and confirms $\Psi$ externally. This argument does not assert that the first local choice has the unrestricted projection property.

One more application with $G=K$ gives a single strict common upper bound below $\lambda$ for all the new $\tau_P$. It too can satisfy $\Psi$, project at every height and agree on the original $\vec X$. It can have an old representative by taking the new table at the empty predicate. The new guessing list used for this last application need not be the previous one.

## 6. Every nonstationary pattern at the upper endpoint

Now use a designated covering $H:B_a\to B_b$ with $h=H|V_a$, $r=\operatorname{crit}(h)$ and $h(r)=a$. Assume $W(r,a)$ fails. Put $\sigma=\sup h\,''a$, $x=h\,''a$ and $z_\delta=h\,''\delta$ for $\delta<a$. Let $D^0$ be the old sequence in [D] for the original choice of well-order. Include all its membership tests $\{\eta<a:y\in D^0_\eta\}$ for $y\in\mathcal P_r(a)$ in $\vec X$, using an old enumeration. Use the unrestricted version of §1 and the second well-order of §3 to obtain $D^1$. Write primes for images under $H$.

For inaccessible $t$, put $\Lambda_t=|V_{t^++\omega}|$. Let $q$ be **any** normal measure on $b$ projected from supercompactness at $\Lambda_b$. For every nonstationary $E\subseteq a$ there is a normal measure $p$ on $b$, agreeing with $q$ on the entire moved list $\vec X'$, such that
$$
       \{\theta<b:\{\delta<a:z_\delta\in (D^1)'_\theta\}=E\}\in p.       \tag{5}
$$
Thus the first row keeps all of its decisions, including the ones about $z_\delta$ for $\delta<a$, while the second has exactly the specified pattern. This applies to the measures projected at $\Lambda_b$ used in [the two-covering argument](multiple.md). If $\Psi(b,q)$ is imposed, use the version of the construction requiring $\Psi$ to obtain $\Psi(b,p)$ as well. We only claim normality of $p$ in (5), with no prescribed high projection of $p$.

Conversely, every pattern obtained from the second row at a relevant $\theta>\sigma$ is nonstationary. Indeed $(D^1)'_\theta$ is a counterexample at $(a,\theta)$ by higher truth. An excluding test on $x$ pulls back to a test on $a$, whose club of closed initial segments misses the indicated pattern.

**The bounded statement to transfer.** Already at $a$, the conclusion of §3 about a single eligible target $P$ holds for the decisions of any $q_0$ projecting at $\Lambda_a$, provided we only ask that the new answering measure $p_0$ be normal. If required, include $\Psi$ on both sides. Use the proof of §1 for the single height $\rho=a$. A witnessing supercompactness ultrapower for $q_0$ is closed under $\Lambda_a$-sequences and correct through $V_{a^+}$. This suffices for the local tests at $a$, including the bounded quotient computation for measures on $\mathcal P_a(a)$. In detail, the functions into $V_a$, the quotient relation, the transitive collapse and the computation of the indicated value are available. The value has rank below the image of $a$ in the small ultrapower, and the whole quotient has size at most $2^a$. Even if its collapsed rank exceeds $a^+$, closure under $\Lambda_a$-sequences gives the collapse by coding the relation on at most $2^a$ points. The projection to the seed $j\,''a$ therefore gives the same contradiction to a missed target as before. This gives $p_0$ with the prescribed decisions and $S_L(P)\in p_0$.

The eligibility check of §3 still goes through. The normal ultrapower by $p_0$ contains every subset of $V_a$ and computes weak stationarity and reflection at $(r,a)$ correctly. It need not contain every normal fine measure on $\mathcal P_r(a)$. However, every such measure it does see is genuine, since $|\mathcal P_r(a)|=a$ and closure under $a$-sequences puts all individual subsets, selection functions and completeness tests in the ultrapower. Hence the actual eligible $P$ is eligible there. This proves $S_{D^1}(P)\in p_0$, where we require relevance of the lengths in the definition of $S_{D^1}$.

The resulting assertion about $q_0,P,p_0$, the list $\vec X$ and the row $D^1$ is first-order over $V_{s(a)}$ and correct there. The projection tests at $\Lambda_a$ fit below $s(a)$ by inaccessibility. The same correctness holds at $b$. Thus higher truth gives the assertion for $q$ and **every** eligible counterexample at $(a,b)$, using $\vec X'$ and $(D^1)'$. This transfer is of the bounded conclusion. No projection from supercompactness at every height of $b$ is assumed.

**Specifying the trace.** Fix any eligible counterexample $P_0$ at $(a,b)$. Existence transfers from $a$, as does failure of $W$. Define
$$
            P=(P_0\setminus\mathcal P_a(x))\cup\{z_\delta:\delta\in E\}.
$$
Every normal fine $a$-complete measure on $\mathcal P_a(b)$ gives measure zero to $\mathcal P_a(x)$ by fineness at an ordinal outside $x$. Hence $P$ retains all the required measure-one assertions and is weakly stationary. Such a measure exists by transfer of supercompactness up to the endpoint.

For nonreflection take any $u\subseteq b$ of order type $a$. If $u$ contains a point outside $x$, force that point in a closure test. If $u\subsetneq x$, fix $h(\alpha)\in x\setminus u$. All $z_\delta\subseteq u$ have $\delta\le\alpha$. Force a point of $u$ above $h(\alpha)$, which exists by the order type. For $u=x$, choose a club $C\subseteq a$ disjoint from $E$ and use on $a$ a test forcing the least member of $C$ and sending a singleton $\{\xi\}$ to the next member of $C$ strictly above $\xi$. Every closed initial segment then belongs to $C$. Move the test along $h|a$. Thus the added family has an excluding test in every case.

One can combine this test with an excluding test for $P_0$ by the marker construction of §3. For finitely many tests use distinct residue classes for the added largest marker index, so each test can be recovered from its inputs. This proves nonreflection of $P$. The bounded statement now gives a $p$ with the required decisions and $(D^1)'_\theta=P\cap V_\theta$ for $p$-almost every relevant $\theta$. On the tail $\theta>\sigma$ this gives (5) at once.

**Small subsets as well.** The same construction gives an exact description of the possible traces
$$
                 R_\theta=\{y\in\mathcal P_r(a):h\,''y\in(D^1)'_\theta\}.
$$
A family $R\subseteq\mathcal P_r(a)$ occurs at relevant $\theta>\sigma$ precisely if for every $v\subseteq a$ of order type $a$ some closure test on $v$ excludes all $y\in R$ contained in $v$. Necessity follows by pulling back an excluding test on $h\,''v$. For sufficiency replace the added family by $\{h\,''y:y\in R\}$. At $u\subseteq x$ of the required order type use the test on the corresponding $v$, and for other $u$ force an outside point as before. One can prescribe this trace and (5) simultaneously by adding both families, provided they agree on the overlap, namely $\delta\in E\iff\delta\in R$ for ordinals $\delta<r$ viewed as sets. The same finite combination of tests works. In particular the freedom of the second row never gives a weakly stationary trace on the entire $a$ under the failure assumption.
