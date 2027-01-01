> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-answer-set/seed.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# The seed ultrapower and external stationarity of the answers

Assume the hypotheses of [Coherence][C]. We can make its choices so that the answer set of [Answers][A] is **externally weakly stationary for every choice of the lower families at once**. When the lower families are chosen large for all normal fine measures, their answer has this stronger property too. There is also an exact reduction of generic capture to smaller instances. The reduction does not prove capture.

## 1. The embedding common to all generics

Fix the models and traces from the strengthened construction below. Write
$$
 X=N_a[g],\qquad Y=N_b[G],\qquad J=[b]^{\operatorname{otp}=a},
 \qquad D=W\cap Y,\qquad D^0=W\cap B_b.
$$
Here $W$ is the full measure of Coherence. Form the transitive ultrapower
$$
                     i:Y\longrightarrow Z=\operatorname{Ult}(Y,D)
$$
using the functions in $Y$. The measure is countably complete for external lists, so the ultrapower is well-founded. Łoś uses Choice in $Y$. We have
$$
 \operatorname{crit}(i)=a,\quad i(a)=b,\quad [\mathrm{id}]_D=i\,''b,
 \qquad
 i(N_a,B_a,g,X)=(N_b,B_b,G,Y).                                  \tag{1}
$$
In particular $Y\in Z$. Moreover, writing $H_{\kappa^+}$ for the sets of hereditary cardinality at most $\kappa$, we have
$$
             H_{b^+}^Z\prec H_{b^+},\qquad V_{b+1}^Z\prec V_{b+1},  \tag{2}
$$
where the successor on the left is computed internally. More generally, for $\lambda<(b^+)^Z$, truth in $V_\lambda^Z$ with parameters in $H_{b^+}^Z\cap V_\lambda^Z$ agrees with truth in $V_\lambda$ on the same parameters. This last assertion allows parameters of hereditary size at most $b$ in $Z$ even when the **quantifiers** range over higher ranks.

In particular
$$
               j=i|H_{a^+}:H_{a^+}\longrightarrow H_{b^+}
$$
is elementary, since $H_{a^+}$ is correct in $Y$. This $j$ has an elementary extension $V_{a^+}\to V_{b^+}$. For every $a^+\le\lambda<s(a)$ it also has an elementary extension $V_\lambda\to V_\beta$ for some $\beta<s(b)$. The extensions in this last assertion can depend on $\lambda$. We can take them in the form
$$
  J_\lambda=k_\lambda\circ(i|V_\lambda),\qquad
  k_\lambda:V_{i(\lambda)}^Z\longrightarrow V_\beta
$$
with $k_\lambda$ elementary and fixing $H_{b^+}^Z$ pointwise. At $\lambda=a^+$ we can require $\beta=b^+$. In particular $J_\lambda(f)(z)=i(f)(z)$ whenever $f\in V_\lambda$ is a function and both $z$ and the defined value $i(f)(z)$ lie in $H_{b^+}^Z$. The map $j$ itself is available as such a parameter $z$. Indeed $Z$ contains $i|b$ by increasing enumeration of the seed. Using in $Y$ a surjection $e:\tau\to H_{a^+}$ with $\tau<b$, $Z$ then recovers $j$ from the pairs $(e(\xi),i(e)(i(\xi)))$ for $\xi<\tau$. Here $e\in V_b\subseteq Z$ by (2) and the agreement of $V_b$ established below. The resulting graph has hereditary size at most $b$ in $Z$.

For **every** $N_b$-generic $G'$ and every witness $W_{G'}$ to admissibility of $D^0$ as in [Transfer][T], the corresponding ultrapower
$$
      i':Y'=N_b[G']\longrightarrow
                        Z'=\operatorname{Ult}(Y',W_{G'}\cap Y')
$$
has $i'|H_{a^+}=j$. Thus $i'(X)$ is the same chosen $Y$ in each case. We claim (2) for the chosen $Z$. Admissibility by itself is only a normality requirement on each $Y'$.

**Why the restriction is common.** Fineness and relative normality give $[\mathrm{id}]=i'\,''b$, hence $i'(a)=b$ by order type. Completeness fixes every ordinal below $a$. For $\xi<b$, the ordinal $\xi$ is represented by $t\mapsto\operatorname{otp}(t\cap\xi)$. For a binary relation $R$ on $a$,
$$
 (\xi,\eta)\in i'(R)\ \Longleftrightarrow\
 \{t\in J:(\operatorname{otp}(t\cap\xi),\operatorname{otp}(t\cap\eta))\in R\}
                                      \in D^0.                    \tag{3}
$$
The right side uses an old predicate by definable closure, since $R,\xi,\eta\in V_b$. The unary version handles domains and distinguished vertices. Code each element of $H_{a^+}$ by a pointed well-founded extensional relation on a subset of $a$. Each image code is the same in every ultrapower, and its collapse is absolute. This proves the common restriction, including the assertions in (1) about its values once verified for the chosen $i$.

## 2. Proof by transfer from one lower seed

In [Coherence §§2–3][C] choose the same deciding generic $g$ and put $X=N_a[g]$. Use an original covering $H_0$ whose open part $h_0:V_a\to V_b$ hits the **tuple** $(N_a,B_a,g,X)$. All its entries have hereditary size at most $a$ and are in $V_b$. Write $p=\operatorname{crit}(h_0)$ and
$$
       h_0(p)=a,\qquad h_0(N_0,B^0,g_0,X_0)=(N_a,B_a,g,X).
$$
Here $B^0$ is a preimage parameter. The hypotheses give specified families at $a,b$ and do not identify it with an independently prescribed family at $p$. The model $N_0$ is the uniform construction of [Lifting §2][L] from $p,B^0$ inside $V_{s(p)}$. Indeed $V_p\prec V_a$ by critical restriction, and $V_a\prec V_b$ by higher truth, so $s(p)\le a$ and $s(a)\le b$. The definition computing $N_a$ in the set rank $V_{s(a)}$ from $a,B_a$ is available in $V_{s(b)}$. Apply higher truth for $H_0$ to that assertion with the displayed preimages. This works even if $s(p)=a$. Also $X_0=N_0[g_0]$ by open-rank elementarity.

Lift $H_0$ to $l_0:X\to Y_0=N_b[G_0]$ as in Coherence. Put $S=h_0\,''a$, and take the seed trace $D_0$ on $I=[a]^{\operatorname{otp}=p}$ over $X$. Factor the lift as
$$
 i_0:X\to Z_0=\operatorname{Ult}(X,D_0),\qquad
 k:Z_0\to Y_0,\qquad k([f])=l_0(f)(S),\qquad k i_0=l_0 .
$$
The seed is $i_0\,''a$, so $i_0(p)=a$. The factor fixes $a$ since $l_0(p)=a$. For $\xi<a$, the representative $x\mapsto\operatorname{otp}(x\cap\xi)$ is sent by $k$ to $\operatorname{otp}(S\cap h_0(\xi))=\xi$. Hence $k$ fixes every member of $H_{a^+}^{Z_0}$. For instance a pointed relation on a subset of $a$ coding its transitive closure is unchanged and so is its collapse. In particular $k$ fixes all ordinals below $(a^+)^{Z_0}$.

The model $Y_0$ contains $V_b$, hence computes $H_{a^+},V_{a+1}$ and all $V_\lambda$ for $\lambda<a^+$ correctly. The corresponding ranks up through $V_{a+1}$ in $Z_0$ consist of elements of $H_{a^+}^{Z_0}$, since $a$ is inaccessible there. Elementarity of $k$ gives the two lower versions of (2) and the stated higher rank agreement for the small parameters. In fact $V_a^{Z_0}=V_a$, since $V_a^{Z_0}$ itself has hereditary size $a$ in $Z_0$ and its $k$-image is $V_a$.

For $z\in H_{p^+}$, $i_0(z)$ has hereditary size at most $a$ in $Z_0$, so
$$
                    i_0(z)=k(i_0(z))=h_0(z).
$$
This applies to the four preimages above. It proves the lower version of (1) and shows that $h_0|V_{p^+}$ is a rank extension of the lower restriction with target $V_{a^+}$. For $p^+\le\lambda<s(p)$, $h_0(\lambda)<s(a)$ by higher truth applied to the definition of $s(p)$ inside $V_{s(a)}$. Thus the individual graph $h_0|V_\lambda:V_\lambda\to V_{h_0(\lambda)}$ belongs to $V_{s(a)}$ and is elementary by set satisfaction and open-rank elementarity. It factors through $i_0|V_\lambda$ via the restriction of $k$ to $V_{i_0(\lambda)}^{Z_0}$. This restriction is also in $V_{s(a)}$, by the size of $Z_0$ and the bound on $h_0(\lambda)$. Its domain contains $H_{a^+}^{Z_0}$, which it fixes pointwise.

All these properties can be conjoined to the existence assertion in [Coherence §3][C]. Its lower parameters include $p,N_0,B^0,g_0,X_0$ and the standard $a,B_a$. The deciding generic, models, trace and ultrapower are quantified inside the assertion. All relevant ultrapowers have external size at most the corresponding endpoint, since their functions belong to the small source model. Truth comparisons use satisfaction for set structures. The extension assertion has the form “for every $\lambda<s(p)$ there exists a target rank and a graph”, with the graph quantified within $V_{s(a)}$. It needs no truth predicate for that ambient rank and no joint list cofinal in its height. Transferring the strengthened assertion along $H_0$ proves (1), (2) and the extension claims while retaining Coherence.

## 3. The answer is an evaluation at $a$

Let
$$
 \nu=\{E\subseteq a:a\in j(E)\}.
$$
This is the normal measure obtained by projecting $D^0$ to $\delta_t=t\cap a$ on its ordinal domain, with any default elsewhere. Indeed $[\mathrm{id}]\cap i(a)=a$ by (1). For a sequence $\vec C$ as in [Answers][A] and its answer $C$, we have
$$
                             C=j(\vec C)_a.                       \tag{4}
$$
The sequence belongs to $H_{a^+}$. For $u\in\mathcal P_a(b)$ we have $i(u)=i\,''u$. At $[\mathrm{id}]=i\,''b$ the increasing enumeration is $i|b$, and the inverse image of $i(u)$ is exactly $u$. Evaluating the test $A_u$ of Answers at this seed proves (4). The computation is valid also for arbitrary $\vec C$ of the indicated type, without stationarity assumptions.

Take an extension $K:V_{a^+}\to V_{b^+}$ of $j$. The assertion that $\vec C$ consists of weakly stationary choices at the inaccessible indices, with counterexamples under failure and full defaults under success, is absolute to $V_{a^+}$. All quantifiers in these tests range over sets of bounded finite rank above $a$, or over their elements. Apply $K$ and evaluate at $a$. The same absoluteness at $b$ gives the following conclusions **in the ambient universe**.

* Every such $C$ is weakly stationary on $\mathcal P_a(b)$.
* Under $\neg W(a,b)$ it reflects at no point of $J$. Under $W(a,b)$ it is the whole space.
* If each inaccessible index $\delta$ was assigned a member of every normal fine $\delta$-complete ultrafilter on $\mathcal P_\delta(a)$, then $C$ belongs to every normal fine $a$-complete ultrafilter on $\mathcal P_a(b)$.

The last requirement can always be included. At a failure index admitting such measures, use the equivalence of items 2 and 3 in [Reflection §1][R]. If there is no such measure the extra requirement is empty. All measure quantifiers here also fit in $V_{a^+}$ and $V_{b^+}$ respectively. In particular we do not infer external universal largeness merely from (2).

## 4. An exact descent for generic capture

For a transitive model $N_t$ as above let $\mathcal G_t$ be the ambient set of $N_t$-generics on $P_t$. For a sequence $\langle x_\delta:\delta<a\rangle$ in $H_{a^+}$ put $x^*=j(\vec x)_a$. Then
$$
 \begin{aligned}
  &\exists G'\in\mathcal G_b\quad x^*\in N_b[G']\\
  &\quad\Longleftrightarrow\
  \{\delta<a:\exists g'\in\mathcal G_a\quad x_\delta\in N_a[g']\}\in\nu .
 \end{aligned}                                                    \tag{5}
$$
In the forward direction the upper generic may be completely arbitrary. Whenever capture holds, one can take a witness of the special form $G'=j(\langle g_\delta:\delta<a\rangle)_a$ with each $g_\delta\in\mathcal G_a$.

Indeed let $E$ denote the lower index set. The defining test for $E$ is absolute to $V_{a^+}$ because $N_a,P_a$ and all individual generics, names and evaluations have hereditary size at most $a$. The analogous assertion holds at $b$. The extension $K$ above carries $N_a,P_a$ to $N_b,P_b$ by (1) and uniformity of the forcing definition. Hence the upper assertion says exactly $a\in j(E)$. If $E\in\nu$, choose witnessing generics on $E$ and use a fixed generic elsewhere. Their sequence has hereditary size at most $a$. Applying $K$ and evaluating at $a$ proves the assertion about witnesses. For the one fixed $Y$ the same proof yields $x^*\in Y$ iff $\{\delta:x_\delta\in X\}\in\nu$.

For (4), the right side of (5) retains the difficulty. For $\nu$-almost all $\delta$ there is an admissible trace at $(\delta,a)$ over $N_a$. Indeed the definition of admissibility in [Transfer §1][T] is absolute to $V_{a^+}$ at the lower pair and to $V_{b^+}$ at the upper pair, including its quantification over full measures. Apply $K$ to the set of successful indices and use $D^0$ at $a$. Under $\neg W(a,b)$, $\nu$-almost all of these indices fail $W(\delta,a)$ by the same computation. An externally weakly stationary counterexample $C_\delta$ at any such index is excluded from every $N_a[g']$ by Transfer §1. Thus the freedom to vary the upper generic in (5) corresponds to the freedom to vary all the lower generics separately, with the same obstruction concentrated on a measure-one set.

## 5. Choosing correct witnesses for every generic

The quantifier over generics can be strengthened. In addition to the displayed conclusions we may arrange that **for every** $N_b$-generic $G'$ there is **some** full witness $W_{G'}$ for which
$$
 H_{b^+}^{Z'}\prec H_{b^+},\qquad
 K=k'\circ(i'|V_{a^+}),\qquad
 k':V_{i'(a^+)}^{Z'}\longrightarrow V_{b^+}
$$
with $k'$ elementary and fixing $H_{b^+}^{Z'}$ pointwise. Here $K$ is the **same** rank map used in §3, chosen before $G'$. The statement about arbitrary witnesses in §1 still concerns just their common restriction.

Indeed at the lower pair, for any other $N_a$-generic lift the original $H_0$ over that generic as in [Transfer §1][T]. The open map remains $h_0$. The new seed factor has the proof of §2 unchanged and its restriction factors the very same $h_0|V_{p^+}$. Include the universal assertion with this fixed rank map in the original existence statement. All quantifiers are bounded by the same ambient ranks as before. This proves the strengthening and is compatible with [Rows §1](rows.md), whose lower calculation uses these very lifts.

Each such $Z'$ contains $G'$ itself. Indeed $i'|B_b$ belongs to $Z'$ by collapsing the pointwise image using a bijection in $Y'$ and the identity seed, as in [Tower §5](tower.md). Thus the sequence $\bigcup G'$ is recovered there by reading $i'(\bigcup G')$ at the entries of $i'\,''b$ and inverting $i'|B_b$ on the outputs. Since $N_b=i'(N_a)$, it follows that $Y'=N_b[G']$ belongs to $Z'$ as well. The answer $C$ and the entire generic model are therefore available together inside a correct seed ultrapower. This containment still leaves open whether $C\in Y'$.

[C]: ../normal-cut/coherence.md
[A]: ../normal-cut/answers.md
[T]: ../normal-cut/transfer.md
[L]: ../normality/lifting.md
[R]: ../selector-lists/reflection.md
