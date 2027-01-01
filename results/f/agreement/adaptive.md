> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement/adaptive.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# A single prediction meeting tests that depend on the predicted set

This strengthens [prediction §4](prediction.md). The map may vary, but the lower choices are fixed. We obtain agreement on a set meeting every old large set, even allowing the proposed tests to use bounded information about the eventual upper set. This does not give a point where agreement is weakly stationary.

## 1. Quantifiers

Use a predicting $r$ and the **refined** sequence $\vec C$ of [prediction §4](prediction.md). Assume the supercompact endpoint hypotheses there. All the maps $h$ in question use the same source $X$ of size $a$. Put $C(h)=h(\vec C)(r)$. At each $x\in E'$ let $q=q_x=x\cap r$, let $e_x:r\to x$ be the increasing enumeration, and write $\lambda_x=\sup x$. The set $E'$ is old large for every such map. In particular $q$ is supercompact up to $r$ and $C_q$ belongs to every normal fine $q$-complete measure on $\mathcal P_q(r)$. Each $C_q$ therefore meets any requirement to contain a given set of size $<q$ and to be closed under finitely many finitary functions on $r$, simultaneously.

A possible upper set is any $C(h)$. If $W(r,a)$ fails, these are precisely all the weakly stationary nonreflecting subsets of $\mathcal P_r(a)$ belonging to every normal fine $r$-complete measure. If it holds, the only possible upper set is $\mathcal P_r(a)$.

At each $x\in E'$ prescribe at most $r$ rules $D$ taking a possible upper set $B$ to a test $D(B):[r]^{<\omega}\to r$. We require only the following local dependence. For each $B$ and finite $t\subseteq r$ there exists $\beta<\lambda_x$ such that for all possible upper sets $B'$,
$$
  B'\cap\mathcal P_r(\beta)=B\cap\mathcal P_r(\beta)
             \quad\Longrightarrow\quad D(B')(t)=D(B)(t).           \tag{1}
$$
The bound can depend on the input $B$, argument $t$, rule and point. No bound common to the whole test is needed. In particular all fixed tests are allowed. The prescribed families can be external to $X$.

**Theorem.** One map $h$ works for the given prescription. With $C=C(h)$ there is $Z\subseteq E'$ meeting every $A\in X$ with $A\subseteq E'$ and $\bigcup A$ unbounded in $a$, such that at every $x\in Z$ the family
$$
                    G_x=\{y\in C_{q_x}: e_x\,''y\in C\}
$$
is cofinal under inclusion in $\mathcal P_{q_x}(r)$. Moreover for each prescribed $D$ at $x$, **the members of $G_x$ closed under $D(C)$ are still cofinal**.

In particular $Z$ meets every member of $U_0$ for the resulting map, by intersecting it with $E'$ and using fineness. The same holds for every other map in the fixed family. One can require $Z$ to belong to a full fine $r$-complete ultrafilter extending the resulting old seed. Indeed the old sets are closed under intersections of fewer than $r$ members even externally. Adjoining $Z$ therefore generates a proper $r$-complete filter, and $r$ is strongly compact by [the trace lemma][T].

## 2. Preserving answers while adding witnesses

If $W(r,a)$ holds, take $Z=E'$ and any map. Otherwise start with one possible upper set $B_0$. We will only add positives $z\in\mathcal P_r(a)$. Assign each new positive a distinct marker $m_z\in z$. At every stage, including limits, the enlarged set is still a possible upper set.

Indeed a family $P$ of added positives with these markers reflects nowhere. On a tested point $u$ of order type $r$, assign the singleton $\{m_z\}$ a value in $u\setminus z$ for each $z\in P$ with $z\subseteq u$. These assignments are consistent since the markers are distinct. Complete to a test on $u$. This excludes all of $P$ there. Combine it with a test excluding $B_0$ there, using the [marker coding of finite lists][L]. Thus $B_0\cup P$ reflects nowhere. It retains membership in every indicated measure by upward closure. The prediction theorem therefore applies at the end, and (1) is applicable throughout.

Enumerate the old families $A$ in the theorem in at most $a$ stages. At the start of any stage the earlier added positives have bounded union in $a$. There have been fewer than $a$ points and at most $r$ positives per point. Choose $x\in A$ with $\lambda_x$ greater than a bound for that union. Use this $x$ in $Z$. Since $x$ has regular order type $r$, there is a tail of $r$ many fresh ordinals available in $x$.

At this point enumerate all pairs of a prescribed rule and a set $v\in\mathcal P_q(r)$ in length $r$, adding a constant rule if necessary. This is possible by inaccessibility of $r$. At each step let $B$ be the current possible upper set. Choose a marker $e_x(\alpha)$ above the earlier bound and above all previously used markers here. For the current rule $D$ choose bounds $\beta_t$ as in (1) at $B$, and a function $b:[r]^{<\omega}\to r$ with $e_x(b(t))>\beta_t$. Choose
$$
         y\in C_q,\qquad v\cup\{\alpha\}\subseteq y,\qquad
                  y\text{ closed under both }D(B)\text{ and }b.
$$
Add $z=e_x\,''y$ with marker $e_x(\alpha)$, unless already present. For subsequent steps at this point require their markers to be above all of $z$, including when no addition was needed. This is possible throughout by regularity of $r$ and the size of each $y$. Keep the same requirement at changes of point by taking the new bound above all earlier chosen sets $z$, including those already present.

For every finite $t\subseteq y$, the new $z$ contains $e_x(b(t))>\beta_t$, so it is not an element of $\mathcal P_r(\beta_t)$. All future additions also have an element above $\beta_t$. Thus the final set $C$ agrees with $B$ on $\mathcal P_r(\beta_t)$ and $D(C)(t)=D(B)(t)\in y$. This is why coordinatewise dependence suffices even when the bounds for the whole test are unbounded. In the final set $y\in G_x$ and $v\subseteq y$. Prediction realizes $C$ by a single map. This proves the theorem.

## 3. Consequences and the gap

One may preassign **$a$ whole systems** of rules, each providing at most $r$ rules per point. At $x$ use all the systems indexed by $\xi\in x$. This still supplies at most $r$ rules there. Under the same full ultrafilter from §1, the conclusion then holds separately almost everywhere for every system by fineness. This includes all old lists of $r$ tests per point, as there are at most $a$ such lists. The ultrafilter is chosen after the systems.

There is a sharp limitation on trying to select a test witnessing nonreflection. If reflection fails, at each fixed $x\in E'$ no rule satisfying (1) can always select an exclusion test for the trace of $B$ on $x$ in enumeration coordinates. Run just the one-point construction above at that $x$. Even $r$ such rules can all be defeated simultaneously. This argument gives no regularity of arbitrary choices of exclusion tests.

For the default choice from [agreement][A], a single $x$ where $G_x$ meets **every** test would prove weak reflection and hence the requested inclusion. There are $2^r$ tests at a point. The result here allows $r$ per point, or a finer dependence of those $r$ on the eventual upper set as in (1). It does not allow us to prescribe a test chosen arbitrarily after seeing that set. Nor does having a single ultrafilter making many separate assertions true almost everywhere give a common point for all of them.

[A]: ../bounded-reflection/agreement.md
[L]: ../bounded-reflection/lift.md
[T]: ../selector-lists/reflection.md

## 4. Larger sets of allowed queries

We can replace the bounded initial segment in (1) by a more general support. Fix in advance for each $x$ a proper $r$-complete filter $\mathcal F_x$ on $r$ containing the tails, common to all its rules. For each $D,B,t$ allow a set $H_t\subseteq a$ bounded in $a$, with
$$
                 \{\alpha<r:e_x(\alpha)\notin H_t\}\in\mathcal F_x .
$$
Require that the answer $D(B)(t)$ be preserved by agreement on $\mathcal P_r(H_t)$. For the club filter this permits a support meeting $x$ cofinally, provided its positions in $r$ are nonstationary. It also allows any collection of fewer than $r$ arbitrary membership queries at each input, since their union has size $<r$.

In the construction choose $b(t)$ in the displayed set. The new $z$ then lies outside $\mathcal P_r(H_t)$ for each $t\subseteq y$ finite. Record these particular supports. Require each later marker at the same point to lie outside every support recorded there so far. At each step fewer than $r$ supports have been recorded, so $r$-completeness and the tail requirement allow this. On changing points increase the bound above the union of all previously recorded supports as well. They are bounded in $a$ and there are fewer than $a$ of them at any earlier stage. Thus the same preservation proof applies. A general selector need not have supports of this form.
