> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/factor.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Factoring the F lower-bound maps at their singular second image

28 December 2026 · ZFC argument · [Higher truth and predicate families][T] · [Full rank][R] · [Coverage][K]

## 1. Scope

This note works **after** the earlier proposed interpretation of $T_*$ from F. The argument from that theory is independent of the forcing construction. It extracts a standard large-cardinal consequence and gives a precise normality test. It does not prove reflection for a huge cardinal, or strict improvement over $T_*$.

Recall the inputs from [T §§1,4][T]. For arbitrarily large inaccessible $a$, for unboundedly many inaccessible $b>a$, we have both of the following.

* $\Phi(a,b)$ gives an elementary map $V_b\to V_d$ with critical point $a$ and first image $b$, with $d$ available arbitrarily high and extendible. We only need one sufficiently high target per pair.
* $P_*(a,b)$ provides families $V_t\subseteq B_t\subseteq\mathcal P(V_t)$ of size $t$ for $t=a,b$. Put $s(t)=\min\{d>t:d\text{ inaccessible},\ V_t\prec V_d\}$. The families contain codes for well-orders of their open ranks and are closed under tagged sequences of length $<t$ and subsets of $V_t$ definable over $V_{s(t)}$ with $t,B_t$ and finitely many members of $B_t$ as parameters.

For every $x\in B_b$ there is a map $H:B_a\to B_b$ hitting $x$. Its restriction is elementary
$$
 h:V_a\to V_b,\qquad \operatorname{crit}(h)=r,\quad h(r)=a.             \tag{1}
$$
For all formulas and finite tuples from $B_a$,
$$
 V_{s(a)}\models\varphi(a,B_a,\vec z)
 \quad\Longleftrightarrow\quad
 V_{s(b)}\models\varphi(b,B_b,H\vec z).                                \tag{2}
$$
In particular, if $x\in V_b$ its preimage is in $V_a$. Closure under tagged sequences means that the relation with fiber $Z_\xi$ at $\xi$ belongs to the family whenever the list of $Z_\xi$ is short. When the index set is a member of $V_t$, a bijection in $V_t$ and definable closure permit that index set in place of a short ordinal. Throughout, an ordinal subset of $t$ or a relation on elements of $V_t$ is coded as a subset of $V_t$.

## 2. The full-rank map alone

Let $h$ be as in (1), with $a,b$ inaccessible, and put $\sigma=\sup h\,''a$. Then $\sigma<b$ and $\operatorname{cf}^V(\sigma)=a$ by regularity and strict increase.

**Lemma.** There is a set-derived elementary $i:V\to M$, with $M$ transitive, such that
$$
 i|V_a=h,\qquad i(r)=a,\quad i(a)=\sigma,\quad
 V_\sigma\subseteq M,\qquad {}^{<a}M\subseteq M.                       \tag{3}
$$
In particular $r$ is 2-superstrong in the terminology of [Bagaria and Lücke, Definition 8.8][BL]. This witness fails the extra closure in *hugely* 2-superstrong. The cofinal sequence $h\,''a$ is missing from $M$, which regards $\sigma$ as inaccessible.

**Proof.** For each $\alpha<a$ and $u\in V_{h(\alpha)}$ use the ultrafilter on $V_\alpha$ given by
$$
                 X\in E_{\alpha,u}\quad\Longleftrightarrow\quad u\in h(X).
$$
Allow arbitrary set functions $f:V_\alpha\to V$ as representatives. For a finite tuple of representatives take the product of their domains, and test the corresponding subset of that product by applying $h$ and evaluating at the tuple of seeds. These tests are legitimate since every subset of the finite product has rank below $a$. Projection and repeated coordinates are respected by elementarity. This gives the usual extender ultrapower. Explicitly, Łoś induction uses the Boolean tests just described. A witness for an existential formula can be chosen pointwise on the true tuples by Collection and Choice and represented using the tuple of seeds, coded into one larger rank. Constant representatives give $i$. Predecessors of any representative are set-sized modulo equality, since on the large set of membership one can restrict their values to the union of the original range, with a fixed default off that set.

For well-foundedness a countable list of representatives uses domains bounded in rank below $a$. Pull their domains together into a single product in $V_a$. Its image contains the seed sequence since $h$ fixes $\omega$ and the sequence belongs to $V_b$. The derived ultrafilter on this product is countably complete by elementarity. Thus a descending sequence would give one pointwise. Collapse to the transitive class $M$.

Below $i(a)$ in rank every element has a representative with values in $V_a$, by modifying it off a large set. Such an $f$ itself belongs to $V_a$, since $|V_\alpha|<a$ and $a$ is regular. Evaluation
$$
                    [f,u]\longmapsto h(f)(u)
$$
is therefore an isomorphism of $V_{i(a)}^M$ onto $V_\sigma$. Comparison and membership are exactly the finite tests, the rank of the output is bounded by the image of a bound below $a$, and identity representatives hit every seed. Transitivity makes this isomorphism the identity. This proves $i(a)=\sigma$, rank agreement, and $i|V_a=h$ by the constant representatives. In particular $[f,u]=i(f)(u)$ for arbitrary representatives, using the identity representatives for their arguments.

Finally, for $\gamma<a$, choose representatives $i(f_\xi)(u_\xi)$ for a $\gamma$-sequence in $M$. The list of seeds and the increasing list of $i(\xi)$ for $\xi<\gamma$ both belong to $V_\sigma$ by cofinality. Inside $M$ evaluate $i(\langle f_\xi:\xi<\gamma\rangle)$ at those indices and apply each function to its corresponding seed. This recovers the sequence. All assertions about the class ultrapower can equivalently be made with the set system of ultrafilters and its well-founded ultrapower. $\square$

## 3. Two quantifier consequences

Apply §2 to the maps from $\Phi(a,b)$ with the variables renamed. We get a proper class of critical points $a$ with **arbitrarily high first images** of 2-superstrong embeddings as in (3). No single embedding is required to serve different targets.

There is a second conclusion at each such $a$. Fix a set $x$. Stationarily many $r<a$ have a single $y\in V_a$ for which embeddings (3) with $i(y)=x$ have **arbitrarily high second images** $\sigma$ while $i(r)=a$ stays fixed.

Indeed, for any club $D\subseteq a$ and arbitrarily large ordinals $\theta$, use a sufficiently high $b$ and hit $(x,D,\theta)$ by (1). The preimage of $D$ is club in $r$ and is contained in $D$, so $r\in D$. Also $\theta<\sigma$ by (3). The pairs $(r,y)$ form a set, so one pair in this club test works unboundedly often. Formally, if all were bounded take the supremum of their least bounds. This proves stationarity. The proof here uses only the open-rank coverage of [R §6.1][R] in addition to the supply of pairs.

## 4. Factoring the predicate map

Return to (2). Set $B'=i(B_a)$ and $d'=i(s(a))$. There is a map $k:B'\to B_b$ with
$$
 k|V_\sigma=\mathrm{id},\quad k(\sigma)=b,\quad
 k(i(Z))=H(Z)\quad(Z\in B_a),                                         \tag{4}
$$
preserving all formulas from $(V_{d'}^M,\in,\sigma,B')$ to $(V_{s(b)},\in,b,B_b)$ on tuples from $B'$. This is a statement about two set structures, with the former computed in $M$.

To see this, represent an arbitrary $Z'\in B'$ as $i(f)(u)$ for $f:V_\alpha\to B_a$, $\alpha<a$, modifying off a large set. Take the tag $T_f\in B_a$ for this indexed family. In the target interpret $H(T_f)$ as the code of a function on $V_{h(\alpha)}$ by (2), and evaluate it at $u$. Use the resulting member of $B_b$ as $k(Z')$.

For a tuple of such representatives and a formula, take the subset of the product of the source domains where the decoded values satisfy the formula in $(V_{s(a)},\in,a,B_a)$. This subset belongs to $V_a$ by rank. Its image by $h$ is exactly the analogous truth set for the transported tags, by (2) applied to the defining equivalence for membership in that subset. On the ultrapower side the test is membership of the seed tuple in the same image, by Łoś applied to set satisfaction. Equality gives independence from representatives and the other tests give truth preservation. Identity and constant functions give (4), including the constant $a\in B_a$.

This factor fixes every bounded piece of $h\,''a$. It cannot have the entire cofinal set in its domain.

## 5. A full measure and its missing normality

Keep $a$ with the unbounded supply of $\Phi$ maps in §1. In particular $a$ is supercompact. For any $\zeta\ge a$ choose a $\Phi$ map $v$ with $b>\zeta$ and derive the measure on $\mathcal P_a(\zeta)$ from $v\,''\zeta$. The graph of this sequence belongs to the full target rank, which sees it has size $<b$, and all tests of the ultrafilter laws, completeness, fineness and normality fit below the inaccessible $b$ in the source.

Fix one instance of (1)–(4). Write
$$
 I=\{x\subseteq a:\operatorname{otp}(x)=r\},\qquad
 J=i(I),\qquad S=h\,''a.
$$
Here $I\in B_a$ by definable closure, and $J$ consists of exactly the **bounded** subsets of $\sigma$ of order type $a$ in $V$. Every such set belongs to $V_\sigma$, and $M$ regards $\sigma$ as regular above $a$. Meanwhile $S\notin J$ but $S\in k(J)$, since $k(J)$ consists of the subsets of $b$ of order type $a$.

Consider the family
$$
                 W_0=\{X\in B': X\subseteq J,\ S\in k(X)\}.
$$
It is closed under intersections of fewer than $a$ members, even for lists chosen externally. Any such list is in $M$ by (3), has a tagged code in $B'$ there, and its intersection is in $B'$ by definable closure. The factor $k$ fixes the index set and each index. Thus $S$ belongs to the transported intersection. In particular these intersections are nonempty. For every $\gamma<\sigma$,
$$
                  C_\gamma=\{X\in J:X\cap\gamma=S\cap\gamma\}\in W_0.  \tag{5}
$$
Use the parameter $S\cap\gamma\in V_\sigma$ in (4). The family $W_0$ decides all subsets of $J$ in $B'$ by relative complementation.

There exists an $a$-complete ultrafilter $W$ on **all** subsets of $J$ extending $W_0$. Take a fine $a$-complete measure on $\mathcal P_a(W_0)$, choose a point of $J$ in the intersection of each small family, and push the measure forward by this choice function. Fineness gives the extension. No extension can be externally $a^+$-complete, since the cylinders (5) along an $a$-term cofinal sequence have empty intersection.

For any such extension put
$$
                 U=\{A\subseteq I:i(A)\in W\}.
$$
This is a fine $r$-complete ultrafilter on $I$. The ultrafilter laws follow from the relative Boolean operations, and $i$ fixes every index below $r$ in a short intersection. For fineness at $\xi<a$ use $C_{h(\xi)+1}$. For $A\in B_a$, $A\subseteq I$, agreement with the old decision is exact by (4),
$$
                        A\in U\ \Longleftrightarrow\ S\in H(A).
$$

**Normality test.** For every selector $f:I\to a$, $f(x)\in x$, let
$$
       p_f:J\to a,\qquad p_f(X)=\operatorname{otp}(X\cap i(f)(X)).
$$
Thus $p_f\in M$ gives the index of the selected member of $X$. Then
$$
 U\text{ is normal}\quad\Longleftrightarrow\quad
 \forall f\ \exists\eta<a\quad\{X\in J:p_f(X)<\eta\}\in W .            \tag{6}
$$
In the forward direction, if $f$ is constantly $\xi$ on a $U$-large set, then on a $W$-large set $i(f)$ has value $h(\xi)$. Intersect with $C_{h(\xi)+1}$ to see that the index is $\xi$. In the reverse direction $a$-completeness gives a constant index $\xi$ on a $W$-large set. Intersecting with that same cylinder forces value $h(\xi)$, so $f$ is constantly $\xi$ modulo $U$. Selectors on measure-one domains can always be completed using the least member elsewhere.

When the graph of $f$ is in $B_a$, $H(f)$ evaluated at $S$ selects some $h(\xi)$. The corresponding fiber lies in $B_a$ by definable closure and is in $U$ by the old decision. Hence (6) already holds for every such selector. The outstanding condition is a simultaneous choice of $W$ working for all the remaining selectors. Only the particular partitions $p_f$ in $M$ are tested. Requiring all external partitions into $a$ parts would contradict (5).

A successful choice would give the usual huge ultrafilter. In the ultrapower by $U$, fineness and normality identify the identity seed with the pointwise image of $a$. Its order type is both $a$ and the image of $r$, and this seed recovers arbitrary $a$-sequences of representatives by evaluation. Conversely (6) characterizes normality for this projection construction only. There is no assertion that all huge measures arise this way.

The earlier forcing problem in [K §6][K] has therefore changed form. We can decide every subset in the final ZFC universe while retaining the old decisions. We do not know how to retain normality for every new selector.

[T]: ../columns-and-reflection/F-truth-above-the-image.md
[R]: ../columns-and-reflection/F-full-rank.md
[K]: ../columns-and-reflection/F-coverage-and-endpoint.md
[BL]: https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf#page=20
