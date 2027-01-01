> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-square-counterexample/return-descent.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Controlling a whole prefix by one marked interval

28 December 2026 · Finite paper proofs · [Construction][R] · [Previous note][T] · [Local checks](interval-check.py)

## Summary and correction

The simultaneous exclusions in [§5 of the threshold note][T] cannot hold on arbitrarily long lists for $n\ge4$. Two letters on three indices suffice in the low case. The conditional implication there therefore does not advance the large-list problem. The exact loss lemma and counting argument in §§2–3 do not use those simultaneous exclusions.

Here is a different all-length reduction toward $E_*\Rightarrow F$. In the low case, one can follow a common-endpoint word by watching **one group at a time**. Its group index never increases. A first loss of interval control is possible only when the new middle equals the old start or repeats the active mark. A separate comparison can bound every continuation after a return. This gives explicit sufficient tests in §4, without any bound on the number of actions or any sparsity assumption on generated levels. In the high case the lower-cutoff prefixes have strictly decreasing starts.

These are necessary conditions on failure of a particular construction. I do not prove the implication or change either large-cardinal bound for F.

## 1. Notation

Use the finite left-distributive algebras of [the walk criterion][W], with $e*x=x$, $x*e=e$, and total preorder defined by $L_x^3 y=e$ for $L_x y=x*y$. Write $\delta x$ for the start of $x$, $\infty=\delta e$ and $x(\delta y)=\delta(x*y)$. Actions are extensive, fix the levels below their start and are strictly increasing up to saturation. A row $x:a\to b\to c$ has start $a$, middle $x(a)=b$ and endpoint $x(b)=c$. We use
$$
 (A*g)(A(y))=A(g(y)).
$$
In $F(n)$ there are $n$ ordinary marks and a row on each increasing triple, sending every level below its endpoint strictly below every later mark.

The input $E_*(k)$ has ordinary raw points $r_0<\cdots<r_{k-1}<B$ and rows
$$
 g_{ab}:r_a\to r_b\to B,\qquad T_a:r_a\to B\to d_a.
$$
All pairs $a<b$ are present and the $d_a$ are ordinary. In rightmost-first composition $T_0\cdots T_{k-1}(B)<\infty$. Put $D=\min d_a$. For every left-associated word $V$ in the pair rows, including the empty word, require
$$
 V(r_p)<B\quad\Longrightarrow\quad g_{ab}(V(r_p))<D
$$
for every raw point and pair. As in [§2 of the returns note][R], the same holds with $r_p$ replaced by any first image $g_{ti}(r_l)$ for $t<l<i$.

We usually identify an index with its raw level, including in subscripts on $g$. Take a sublist on which, for every $u<p<v<j$, either always $g_{uv}(p)<j$ (low) or always $g_{uv}(p)>j$ (high). Finite Ramsey gives either case from a sufficiently long input. Uniform equality is impossible by varying $j$. Keep the original transfers and input tests.

Select successive groups
$$
 q_b<t_b<l_b<b<j_b,\qquad z_b=g_{t_b b}(l_b).
$$
Here $b$ itself denotes a main raw mark. In particular $j_b$ precedes the next group. In the low case $b<z_b<j_b$. The letters of a common word use only main marks. For a nonempty prefix $A$ put $a=\delta A$, $M=A(a)$. Its rightmost generator gives $A(M)\ge B$ by transport, even when the prefix has more than one letter. We work with prefixes whose first two entries are below $B$. On appending $g=g_{uv}$,
$$
 W=A*g,\qquad \delta W=A(u),\qquad W(\delta W)=A(v).                 \tag{1}
$$
All transition tests below require $A(v)<B$.

## 2. Why the old exclusions cannot be used together

In the high case take $t<l<i<j<b<d$, $V=g_{ib}$ and $L=d$. Then $V(i)=b<L<V(j)$ and $g_{ti}(l)>b$, so $V(g_{ti}(l))\ge B$. This is the original report.

In the low case take $u<p<t<l<i<j<d$, put $G=g_{ui}$ and
$$
 V=G*g_{pi},\qquad L=B.
$$
The start of $V$ is $G(p)\in(i,G(t))$, its middle is $G(i)=B$, and $G(t)<j$. Thus $V(i)=i$ and $V(j)\ge V(G(t))\ge B$. If $V(g_{ti}(l))\ge B$ this is the original report. Otherwise it is the additional report, using $u$. The support is $\{u,p,i\}$, meets $[t,j]$ just at $i$, and already contains $u$. This proves the correction even on a sublist.

One might discard words that become roots when cut at $B$. For $n\ge5$ even this does not suffice. Take
$$
 u<p<q<t<l<i<j<d,\qquad V=G*g_{pq}.
$$
Now $i<G(p)<G(q)<G(t)<j$. The first two entries of $V$ are $G(p),G(q)$, both below $B$, and $V(G(q))=G(B)=\infty$. The same dichotomy applies. Both prefixes have two entries below $B$. These two examples show why one must distinguish a report from a failing continuation.

## 3. Two forms of interval control in the low case

A prefix $A$ is controlled at $b$ when $a$ is either a main mark below $b$ or a level in $[b,j_b)$, and one of the following holds.

| Form | Middle $M$ | Further test |
| --- | --- | --- |
| I | $M=b$ | $A(t_b)<j_b$ |
| II | $b<M<j_b$ | $A(b)<j_b$ |

The group is unique because it contains $M$ in $[b,j_b)$. Both forms send $j_b$ to at least $B$. Form I kills $b$ at cutoff $B$, and form II sees it. Both send every earlier group's probes and $t_b$ below $j_b$. A single $g_{ab}$ has form I by lowness.

**Interval lemma.** Suppose $A$ is controlled at $b$ and $A(v)<B$. Then $v\le b$. The only possible first losses of control are the following. The displayed tests are exactly the failures of the indicated form.

| New middle $v$ of the letter | Situation | Loss |
| --- | --- | --- |
| $v=a$ | I | $W(t_b)\ge j_b$ |
| $v=a$ | II | $W(b)\ge j_b$ |
| $v=b\ne a$ | II, $a>b$ | $W(t_b)\ge j_b$ |
| $v=b\ne a$ | II, $u<a<b$ | $W(b)\ge j_b$ |

Unless control is lost, the next group is $b$, except that it decreases to $v$ if $v<b$ and $v<a$. In particular **a change to a smaller group is always safe**, however many letters precede it.

**Proof.** We have $v<M<j_b$ since $A(M)\ge B$. If $v=b$ the old form must be II. We give the full transition calculation.

* For $v<b$ and $v<a$, we have $j_v<a$ by the condition on $a$. Thus $A$ fixes $u,v,t_v,g(t_v)$, the last by lowness. The new start and middle are $u,v$ and $W(t_v)=g(t_v)<j_v$.
* For $a<v<b$, $a$ is a main mark. The new middle $A(v)$ is strictly above $M$ and below $j_b$. The new start $A(u)$ is either $u<a$ or in $[M,j_b)$. Moreover $g(a)<j_v<t_b$ by fixation, the value at the start, or lowness. Consequently
$$
             W(b)\le W(M)=A(g(a))<j_b.                                \tag{2}
$$
  This gives form II, even when $A(u)$ is no longer a main mark.
* For $v=a$, the start is $u$ and the middle stays $M$. Only the extra test for the old form remains.
* For $v=b<a$, the new start and middle are $u,b$. This leaves the test at $t_b$.
* For $a<v=b$, the new middle $A(b)$ is strictly above $M$ and below $j_b$. If $u\ge a$, the new start is at least $M>b$, so $W$ fixes $b$. If $u<a$, the start is $u$ and the only test left is at $b$.

This proves the lemma. In the two rows of the table with $v=b\ne a$ there are further necessary comparisons. For $a>b$ the value in question is $W(t_b)=A(g(t_b))$. For $u<a<b$, a loss forces $A(g(a))\ge j_b$ by $W(M)=A(g(a))$. In both cases the input to $A$ in this comparison lies in $(b,j_b)$.

## 4. The return comparison and an all-length sufficient condition

Fix a target main mark $c$ and take the alphabet strictly below it. We use two choices
$$
                   (L,K)=(B,B)\quad\text{or}\quad(c,q_c).
$$
A controlled prefix in form II is required in addition to satisfy
$$
                              A(z_b)<K.                              \tag{3}
$$
There is no such requirement in form I. Call a prefix satisfying all applicable tests good. A good form II prefix has $M>z_b$, since $A(M)\ge B$. Test (3) is only used for a bound on continuations. In particular a failed test need not be a bad reading.

**First loss lemma.** Suppose $A$ is good and $W=A*g_{uv}$ with $A(v)<B$. Besides the transitions $v=a$ and $v=b$ of §3, the only possible first loss of goodness is
$$
 \begin{gathered}
 A\text{ has form I},\quad a<v<b,\quad W(z_b)\ge K,\\
 \boxed{\quad A(r)<z_b\qquad\text{for every sublist point }a<r<v.\quad}
 \end{gathered} \tag{4}
$$
Here $W$ still has form II. In the case $v=b$ with $a<b$ it is still necessary that $u<a$ for any loss. In particular there is no loss when $v=b$, $a<b$ and $u\ge a$.

**Proof.** The reset to $v<b$ has form I. When $a<v<b$ and $A$ has form II, (2) gives $W(z_b)\le W(M)<j_b<K$. When $A$ has form I, take any $a<r<v$ on the sublist. Then $g(r)<j_v<t_b$ and
$$
                       W(A(r))=A(g(r))<j_b.
$$
Thus $W(z_b)\ge K$ forces the strict comparison in (4). In the last case from §3 with $u\ge a$ the new start is at least $M>z_b$, so $W$ fixes $z_b$. This proves the assertion.

**One way to eliminate (4).** Consider the condition on increasing chains of main marks $a=b_0<\cdots<b_s=b$, $s\ge1$,
$$
             g_{b_{s-1}b_s}\cdots g_{b_0b_1}(j_a)\ge z_b .             \tag{5}
$$
This is composition on levels. It suffices to test chains with a main mark strictly between $a$ and $b$. It is a finite list of comparisons for fixed $n$, independent of the length of the common word.

In fact for any controlled history ending in form I with start $a$ and middle $b$, there is such a chain (possibly just one edge) with the left side at most $A(j_a)$. To see this, trace form I backwards. A single letter gives equality. Whenever a new form I comes from a prefix with start **above** the new middle $b$, the new value at $j_a$ is at least $g_{ab}(j_a)$ by fixation of $j_a$ and extensivity of that prefix. The only other way to obtain form I is to append $g_{a v}$ to a form I prefix $P$ with start $v$ and middle $b$. The new row agrees with $P g_{a v}$ below $v$. More precisely, the same induction gives the claimed lower bound as a function on **all sublist and ambient inputs $y$ with $a\le y\le j_a$**. The induction applies since $v\le g_{a v}(y)\le g_{a v}(j_a)<j_v$ by lowness. This proves the chain assertion. In (4) one may take $r=j_a$, so (5) excludes (4).

In particular, before any equal-start transition $v=a$, just the one-edge inequalities suffice. The longer chains are needed in this argument only through consecutive equal-start transitions of form I. I have not shown that (5) can always be arranged. In the opposite order of first images, (4) can be automatic. For instance the second example in §2 with $i=b$ and $G(q)\le z_b$ gives $V(z_b)\ge B$.

**Sufficient condition for F.** On a low list of $5n$ selected points as above, run the following test at each $c$ and each choice of $(L,K)$. Start with any one letter below $c$. From a good prefix $A$ try every $g_{uv}$ below $c$ with $A(v)<B$. Only the following checks can be required.

1. At $v=a$ or $v=b$ check the applicable interval test in §3 and (3) if the result has form II. Skip $v=b$, $a<b$, $u\ge a$.
2. At the interior transition in (4) check (3) only if all its strict comparisons hold. Skip this item completely if (5) holds.

Continue from each good result, using labels for multiplication. If all these checks pass then the construction gives $F(n)$. The search can stop expanding a label already expanded for that target and cutoff. Its start, middle, active group and form are determined by the label. This is a finite test even without any uniform size bound. A failed construction gives a first loss on a prefix of an actual comparison walk. An arbitrary failed check in this larger search need not give a failed construction.

### Proof of the sufficient condition

Here are the links to the construction, including the use of the two different cutoffs. For an index $h$ write $J_h=T_0\cdots T_{h-1}$, $m_h=J_h(B)$ and $\tau_h=J_h(r_h)$. The corresponding action on labels is denoted by $J_h\triangleright{}-$. Write $F^h_{uv}=J_h\triangleright g_{uv}$ and $R_s$ for cutting by a root at $s$. The output marks and their probes are $m_w,m_{j_w}$. As in [§3 of the returns note][R] use
$$
 Z_w=F^{j_w}_{t_w w},\qquad
 H_{uv w}=R_{m_{j_w}}\bigl(Z_w*(R_{m_{l_w}}F^{t_w}_{uv})\bigr).
$$
At $m_c$ a legal walk starts at a root at $m_c$ and goes from $U$ to $U*H_{uv w}$ when $U(m_v)$ is ordinary and $U(m_{j_w})=\infty$. It suffices that every row ending at $m_c$ send all ordinary probe readings below $m_c$ on such walks below $m_{j_c}$, by [the walk criterion][W].

Use [the initialization and shift identities in §§3 and 5][R]. The first endpoint is at least $m_c$ since a lower endpoint would have its following probe below the initial cut. A common state is
$$
              U=Q*(J_h\triangleright A)\ne e
$$
with $Q$ a root at $J_h(L)$. The first endpoint $m_c$ gives $(h,L)=(t_c,B)$, and a higher endpoint gives $(h,L)=(c,c)$, using $c$ as index and raw level respectively. Initially $A$ is a single letter. For $p<h$, $J_h(r_p)=m_p$. Thus an earlier probe survives precisely if $A(r_p)<L$, with reading $J_h(A(r_p))$.

Suppose the current prefix is good at $b$. All probes of groups earlier than $b$ survive, both probes of every later group below $c$ are killed, and the only possible surviving probe in group $b$ is $m_b$ in form II. The raw values of all these surviving probes are below $j_b<q_c$. Their transported readings pass by monotonicity and the test at $m_{q_c}$ in [R, (9)][R]. Probes at or above $m_c$ cannot contribute by extensivity.

For a legal next letter the middle satisfies $A(v)<L$, hence $v\le b$. The following cases cover its endpoint.

* If $w<b$, the following probe $m_{j_w}$ survives, so the step is illegal.
* If $w=b$ in form I, the state sees $m_{t_b}$ and kills $m_b$. The root $U*Z_b$ bounds every ordinary continuation by $U(m_{t_b})$, which passes since $A(t_b)<j_b$.
* If $w=b$ in form II, (3) and [R, (11)][R] give the permanent bound $J_h(A(z_b))$. At $L=B$ this passes by the extra first-image test from §1 and [R, (7)–(9)][R]. At $L=c$ it is below $m_{q_c}$.
* If $b<w<c$, then $A(q_w)\ge B$ because $q_w>j_b>M$. Thus $U$ kills $m_{q_w}<\tau_{t_w}$. All intervening shifts and cuts disappear, giving the common extension $A*g_{uv}$.
* If $w\ge c$, the same comparison $A(q_c)\ge B$ gives the lower-cutoff extension. At $L=B$ the state already kills $m_{q_c}<\tau_{t_c}$, so even the final shift in [R, §5][R] disappears and the common extension works.

The zero-step readings pass as well. Thus before any first loss, a walk either stays common or is bounded permanently. This proves the sufficient condition. In particular, along a failing walk every extension up to and including the first loss has endpoint group strictly above the preceding active group. No estimate on word length was used.

## 5. High lists at the lower cutoff

Let $R$ be the greatest selected sublist point, beyond all main marks. In the high case every nonempty common word $A$ on main marks has the following property.

* Its start is a main mark or is above $R$.
* If the start $a$ is a main mark, $A(a)$ is a main mark or is above $R$, and **every sublist point $p>a$ has $A(p)>R$**.

Here values above $R$ include infinity. This assertion does not require any survival condition.

For a single letter the statement follows from highness and monotonicity. Consider $W=A*g_{uv}$. If $u<a$, then $W$ starts at $u$, and its middle $A(v)$ has the stated form by induction. The first sublist point $p$ after $u$ lies below both $a$ and $v$ because there is a spare after every main mark. Hence $W(p)=A(g_{uv}(p))>R$. Monotonicity gives the rest. If $u=a$, the start is $A(a)$ and the middle $A(v)>R$, which suffices. If $u>a$, the start itself is above $R$.

Consequently all the target gap tests [R, (12)][R] hold on earlier groups at any target, since the starts and middles below $R$ are earlier main marks, the other raw inputs are earlier than the gap, and $z_w>R$ for every $w$. At $L=c$ the first common letter has both entries below $c$. Each common extension requires $A(v)<c$, hence $v\le a$. Its new start is $u<a$ and its middle is $v$ if $v<a$ or the old middle if $v=a$. Thus the starts strictly decrease, and the first two entries stay below $c$.

For any earlier endpoint $w$ of a legal step, $w<a$ is impossible since its following probe survives. At $w>a$ the state kills $m_{q_w}$ and the common extension works. At $w=a$ it sees $m_a$ and kills $m_{j_a}$, with $A(z_a)\ge z_a>R$. This is the only unresolved case. The steps at or above the target are covered by the same shift identities as before. Hence in a failing walk starting above the target, the first unresolved step returns to the **current start**, after at most as many common letters as there are earlier main marks. The length after that return remains unrestricted. At $L=B$ the inequality $A(p)>R$ need not kill $p$, and the decreasing-start conclusion does not follow.

## 6. Checks and remaining questions

Run `python3 interval-check.py` with assertions enabled. The script enumerates local cases in classical Laver tables, using cuts of pair rows and allowing arbitrary preceding two-entry rows in the cut. Probes vary independently subject to the inequalities used in each calculation. Counts include separate parameter choices giving the same product.

| Local calculation at size 65,536 | Cases |
| --- | ---: |
| Reset to an earlier group | 255,302 |
| Interior transition from I | 46,518 |
| Interior transition from II | 28,794 |
| Equal start, interval retained / lost | 1,478,670 / 1,249,641 |
| Same active mark, unequal start, retained / lost | 2,469,452 / 52,272 |
| High spare / lower-cutoff order checks | 6,504 / 564,658 |

Of the interior transitions from I, 37,963 lost the extra test at $K=B$ despite retaining the interval test. The script checks the strict first-image inequality for every eligible spare in those cases. These are local calculations. They do not give full $E_*$ arrays, address the general existence of a good selection, or formalize the proof in Lean.

The remaining low-case problem includes even a single equal-start transition. For example, with $u<a<b$, $A=g_{ab}$ and $W=A*g_{u a}$, the identity at $A(a)=b$ gives $W(b)=A(B)$, while the test asks whether $W(t_b)<j_b$ at an input just **below** $b$. For a repeat of the active mark in form II the analogous problem is to control $A$ on the small interval above $b$. A failure of the tests in this note is only a reason to stop this induction. A proof using the same construction could instead bound the particular continuations allowed after that failure.

[R]: ../returns/README.md
[W]: ../compatible-rows/README.md
[T]: thresholds.md
