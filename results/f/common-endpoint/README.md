> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-common-endpoint/README.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Testing the first two steps at one common endpoint

28 December 2026 · Finite paper proofs over PA · [Previous reduction][O] · [Walks][W] · [Local checks](column_check.py)

**Theorem.** For $l=1,2$ the universal principle $W_l$ is equivalent to the following assertion $E_l$. All the tests on products are at **one level** $B$. Apart from the rows ending at $B$, the input needs just one auxiliary row per lower mark, with one composability requirement.

Take arbitrarily many ordinary levels $r_0<\cdots<r_{k-1}<B$. Choose

$$
 g_{ij}:r_i\to r_j\to B \quad(i<j<k),\qquad
 T_i:r_i\to B\to d_i \quad(i<k).
$$

Require

$$
                 T_0 T_1\cdots T_{k-1}(B)<\infty,\qquad d=\min_i d_i.
                                                        \tag{1}
$$

Composition on levels is rightmost first. Form the list

$$
 r_p,\qquad g_{ij}(r_p),\qquad
                  (g_{ij}*g_{uv})(r_p)\quad(v<j).
                                                        \tag{2}
$$

Stop after the first two entries for $E_1$. Indices in the list range freely subject to the displayed conditions and the existence of the indicated rows. Let $A_l$ be the **greatest entry strictly below** $B$. The only remaining demand is

$$
                         \boxed{\quad g_{ij}(A_l)<d\quad(i<j<k).\quad}       \tag{3}
$$

In particular all starts and middles of the two letters in the last test lie below their common endpoint. There is no test on a product involving any auxiliary $T_i$. The auxiliary rows need not have a common last level.

At any fixed depth, [§7](#7-a-restriction-on-failures-at-every-fixed-depth) shows that a remaining failure after the common-endpoint tests must return to an earlier start or middle at the last surviving mark.

The equivalence has polynomial losses in the number of marks. For $k,n\ge1$ and $l=1,2$,

$$
 W_l(2k+1)\Rightarrow E_l(k),\qquad
 E_l(4n(1+2n^5+2n^8+2n^7))\Rightarrow W_l(n).
                                                        \tag{4}
$$

Both constructions stay in the same algebra. The second can change all marks. No Ramsey bound is needed. In particular, starting from $W_1$ one can rule out the previous note's case II **without** a bound on distinguishable restrictions. The extra issue in going from $W_1$ to $W_2$ is confined to the last entry of (2). I do not prove that implication or an upper bound on F from hugeness.

## 1. Conventions and the easy direction

Use a nonempty finite left-distributive algebra with $e*x=x$, $x*e=e$ and the total preorder $x\preceq y$ iff $L_x^3(y)=e$, where $L_x y=x*y$. Denote quotient levels by $\delta x$ and put $\infty=\delta e$. The only label there is $e$. The action is $x(\delta y)=\delta(x*y)$. The notation $x:a\to b\to c$ gives the first three trajectory entries $\delta x,x(a),x(b)$. Actions fix below their start, are extensive, and are strictly increasing until saturation.

For a composition $J$ of actions use $J\triangleright y$ for the corresponding composition of left translations on labels. This is an endomorphism, with

$$
 \delta(J\triangleright y)=J(\delta y),\qquad
                     (J\triangleright y)J=Jy
                                                        \tag{5}
$$

on levels. A root $P_c$ starts at $c$ and has square $e$. Its left translation $R_c$ is idempotent. If $\delta y<c$, the action of $R_c y$ agrees with $y$ until its outputs reach $c$, then is constantly infinity. If $\delta y\ge c$, the label $R_c y$ is $e$ instead. For any root $q$,

$$
      q*y=y\ne e\quad\Longrightarrow\quad
      y*q=e,\qquad q*(y*z)=y*z=y*(q*z).                  \tag{6}
$$

These facts, including existence of roots, are recalled in [the walk note §§1, 3][W]. When $q*y=y\ne e$, every ordinary output of $y$ is below $\delta q$ by (6), applied to roots at the input levels.

In $W_l$ there are pairs $c<s_c$ with $s_c$ before the next mark. Both members are probes. Choose a row $G:a\to b\to f$ per increasing triple of marks, with $R_{s_f}G=G$. At $c$, start at $P_c$ and allow steps

$$
                  U\longmapsto U*G\qquad
                  U(b)<\infty,\quad U(s_f)=\infty .
$$

Every row $X$ ending at $c$ must satisfy $X(U(p))<s_c$ for each probe $p$ whenever $U(p)<c$, through $l$ steps. Unbounded walks give F on taking universal closures, by [the walk note §4][W].

**Extraction.** In $W_l(2k+1)$ use the marks in the order

$$
              r_0<\cdots<r_{k-1}<B<d_{k-1}<\cdots<d_0 .
$$

Take the designated rows. Inducting backwards, $T_i\cdots T_{k-1}(B)<s_{d_i}$, since for $i<k-1$ the probe $s_{d_{i+1}}$ is below $d_i$ and the zero-step test applies. This proves (1).

At $B$ each $g_{ij}$ is legal, and after it $g_{uv}$ is legal for $v<j$. Indeed $g_{ij}(r_v)<B$ while $g_{ij}(r_j)=B$. Both starts survive the corresponding cuts. By (6) the state after two letters is $R_B(g_{ij}*g_{uv})$. Thus all retained entries in (2) are readings at $B$. The bound $s_B<d$ gives (3).

## 2. Making rows for all triples

Assume $E_l(k)$. For $0\le i\le k$ put

$$
      J_i=T_0\cdots T_{i-1},\qquad m_i=J_i(B)
$$

with $J_0$ the identity. For $i<k$ set

$$
      \tau_i=J_i(r_i),\qquad D_i=J_i\triangleright T_i .
$$

All $m_i$ are ordinary by (1) and extensivity. By (5),

$$
 \begin{gathered}
       J_i(r_p)=m_p\quad(p<i),\qquad
       m_{i-1}<\tau_i<m_i\quad(0<i<k),\\
       D_i:\tau_i\to m_i\to m_{i+1},\qquad
       D_i J_i=J_{i+1}.
 \end{gathered}                                                   \tag{7}
$$

For the first identity the factors with index above $p$ fix $r_p$, and $T_p$ sends it to $B$. For the last, (5) also gives the identity on labels $L_{D_i}\circ (J_i\triangleright -)=(J_{i+1}\triangleright -)$.

Write $a,b,f$ for indices of the new points, and take

$$
 F_{ab}^{f}=J_f\triangleright g_{ab}:m_a\to m_b\to m_f
                 \qquad(a<b<f<k).
$$

In particular the rows at successive endpoints satisfy

$$
                        F_{ab}^{f+1}=D_f*F_{ab}^{f}.                \tag{8}
$$

Here and below a superscript on $F$ indexes an endpoint, never a power.

**Test at one endpoint.** For fixed $h<k$, any of the listed terms in (2) with all lower indices $<h$, formed instead using $m_p$ and the corresponding $F^h$, has value $J_h(y)$ where $y$ is the original term. If this value is below $m_h$ then $y<B$. For every $x=F_{ij}^h$ we have

$$
 x(J_h(y))=J_h(g_{ij}(y))<J_h(d)\le J_h(d_h)=m_{h+1}.              \tag{9}
$$

This uses strict increase below an ordinary upper image and (3). The extra $m_k$ ensures the last comparison is available.

**Changing the second endpoint.** If $U(m_b)=\infty$ then $U*D_i=e$ for every $i>b$ by (7). Hence for $v<b$,

$$
            U*F_{uv}^{h}=U*F_{uv}^{h'}\qquad (h,h'>b).              \tag{10}
$$

Indeed each single increment in (8) disappears by left distributivity. This is an equality of labels. In a two-step test we will use the first letter's endpoint in place of the second letter's. The strict inequality in (10) leaves the case $h=b$ to be handled separately.

## 3. A choice of blocks with no accidental readings near the cut

Use $4nL$ points $m_i$ with $i<k$ in $n$ consecutive groups of $L=1+2n^5+2n^8+2n^7$ blocks of four. Choose one block from each group. In block $c$ write the four indices as

$$
                       q_c<t_c<i_c<j_c .
$$

For the rest of the proof abbreviate $m_{i_c}$ by $c$, and write $s_c=m_{j_c}$. Other lower-case mark names $a,b,f,u,v,w$ follow the same convention. To avoid mixing levels and indices, write $F_{ab}[h]$ for $F_{i_a i_b}^{h}$ when $a,b$ are these marks.

Choose the following new labels, depending only on the named blocks,

$$
 Z_f=F_{t_f,i_f}^{j_f}:m_{t_f}\to f\to s_f,\qquad
 g=F_{ab}[t_f],\qquad G=R_{s_f}(Z_f*g):a\to b\to f.              \tag{11}
$$

Similarly use $H$ for the new letter on $u<v<w$ and $X=R_{s_c}(Z_c*x)$ for a test row with $x=F_{a'b'}[t_c]$. These are clipped as required. We have

$$
 \begin{aligned}
       G(p)&=g(p) && (p<b),\\
       X(y)&<s_c && (y<m_{t_c},\ x(y)<c).
 \end{aligned}                                                     \tag{12}
$$

In the first line $g(p)<m_{t_f}$, so both input and output are fixed by $Z_f$. In the second, $Z_c$ fixes $y$ and $Z_c(x(y))<Z_c(c)=s_c$. In particular, by (9) every $y\le m_{q_c}$ passes the test for $X$. So does every retained reading at the common endpoint $m_{t_c}$ in (9), since $m_{t_c+1}\le c$.

Choose the blocks so that each of the following expressions avoids $[m_{q_c},c)$ whenever none of its own block names is $c$. The input $p$ can be either probe of any named input block.

1. $G(p)$.
2. $(G*H)(p)$.
3. $(F_{ab}[t_f]*F_{uv}[t_f])(p)$, when both labels are defined.

To prove existence, choose independently and uniformly in each group. Fix the group names for one expression, its probe choice and the distinct target group. Conditional on all choices except the target, the expression has a fixed value. At most one of the $L$ disjoint intervals for that group contains it. There are at most $2n^5,2n^8,2n^7$ respective choices, including the target. The union bound is strictly below one. Equivalently each condition excludes at most $L^{n-1}$ tuples out of $L^n$. To obtain $W_1$ alone just the first list is needed. Use all three even for $E_1$ when excluding the previous case II.

The third expression deliberately omits the second endpoint $w$. In particular the choice works when $w=c$ and $f>c$, the case in which the second expression cannot be used directly.

## 4. Verification of the two steps

At the target $c$ all probes below $c$ are below $m_{q_c}$, proving the zero-step test. For a legal first letter $G$ we have $b<c\le f$. Its state is $U=R_c G$. On ordinary readings below $c$ the value is $G(p)$ and $p<c$ by extensivity.

If $f>c$, the first expression in §3 places the reading below $m_{q_c}$. If $f=c$, a surviving input must be $p<b$. The first identity in (12) gives $g(p)$, a first image below $m_{t_c}$ covered by (9). This proves the assertion for $W_1$.

For the rest take a legal second letter $H:u\to v\to w$. We have

$$
                U(b)=\infty,\quad U(v)<\infty,\quad
                U(s_w)=\infty,\quad v<b .
$$

Every ordinary reading of this state agrees with $(G*H)(p)$, since $U*H=R_c(G*H)$ by (6) and $G(u)<c$. Also $p<c$ for a reading below $c$.

### The first endpoint is later than the target

Suppose $f>c$. If $w\ne c$, use the second expression of §3. Besides $f,w$, all the names in that expression are strictly below $c$. If $w=c$, then $m_{t_w}>b$, so $U*Z_w=e$. The outer clip on $H$ disappears since $U(s_w)=\infty$. Now (10) gives

$$
                   U*H=U*F_{uv}[t_w]=U*F_{uv}[t_f].
$$

Also $U=R_c g$, since the start of $Z_f$ is above $c$ and $s_f>c$. Therefore $U*H=R_c(g*F_{uv}[t_f])$ by (6). The product's start $g(u)=G(u)$ is below $c$ by legality and (12). Every surviving reading is the third expression of §3. It must be below $m_{q_c}$.

This part used only $E_1$. Hence even without the two-letter bound, the construction excludes all two-step failures with $f>c$.

### The first endpoint is the target

Suppose $f=c$. Now $U$ first kills inputs at $b$, so $w\ge b$. There are two cases.

*If $w=b$*, the label $U*Z_b$ is a root at $K=U(m_{t_b})=g(m_{t_b})<m_{t_c}$. Indeed its square is killed since $U(b)=\infty$. Distributivity and $U(s_b)=\infty$ give

$$
                       U*H=(U*Z_b)*(U*F_{uv}[t_b]).
$$

The root fixes this state by idempotence. Every ordinary reading lies below $K$ by (6), and $K$ passes by the first-image test (9) at $t_c$. The same bound applies to any further legal continuation. This case also needs only $E_1$.

*If $w>b$*, the outer clip and $Z_w$ again disappear. As in (10),

$$
                          U*H=U*F_{uv}[t_c].
$$

Put $q=P_c*Z_c$. This is a root at $m_{t_c}$ because $P_c(c)=\infty$. By (11), $U=q*(P_c*g)=q*g$, as $q*P_c=e$. Apply (6) to get

$$
              U*H=q*(F_{ab}[t_c]*F_{uv}[t_c]).                     \tag{13}
$$

The start $g(u)$ is below $m_{t_c}$ because $u<v<b$. Every surviving reading is now precisely a two-letter reading of (9) at $t_c$, with $i_v<i_b$ and input index $<t_c$. The $E_2$ test and (12) finish the proof of (4).

## 5. Consequences and remaining problem

**A condition at a single mark of an arbitrarily large one-step array suffices.** In the extraction of §1 it is enough to have a $W_1$ array with $k$ earlier and $k$ later marks around one $B$, and to pass the last test in (2)–(3) using just the rows from those earlier marks to $B$. A bound by the first later mark suffices. The resulting construction does not use any other two-step tests from the original array. Conversely $W_2$ gives these data. This removes the need to control how many different restrictions can be encoded as a later endpoint varies.

**Exact scalar form of the remaining problem.** Fix the input rows and transfers of $E_1$. For $k\ge2$ put

$$
 A_1=\max\bigl(\{r_{k-1}\}\cup\{g_{ij}(r_{j-1}):i<j<k\}\bigr),
 \qquad
 C=\min_{i<j<k}\max\{z<B:g_{ij}(z)<d\}.
$$

The formula for $A_1$ follows from $g_{ij}(r_j)=B$. The one-step test is $A_1\le C$. The two-step test on these same rows adds exactly

$$
       (g_{ij}*g_{uv})(r_p)\notin (C,B)
                         \qquad (v<j).                             \tag{14}
$$

Only $g_{ij}(r_u)<r_p<g_{ij}(r_v)$ can witness a violation. Lower inputs are fixed, equality on the left gives an accepted first image, and the upper endpoint maps to $g_{ij}(B)=\infty$. The next question is whether arbitrarily large $E_1$ systems can be reselected or rebuilt to avoid this single interval.

One can specialize further by homogenizing the positions of $g_{ij}(r_p)$ for $i<p<j$ relative to marks $r_z$ with $j<z$. Equality is excluded by varying $z$ on a sufficiently large homogeneous set. Low means below all such $r_z$ and high means above them. In the low case, on a subsequence with a spare after each point, a violation requires $u<v=i\le p<j$. In the high case it requires either $u<i\le v<j$ with $i\le p<j$, or $u=i<v<j$ with $p>j$. These are the comparisons of [§6 of the previous note][O], now all at the same terminal level. For clarity, here is the argument with (14).

Write $g=g_{ij}$ and $h=g_{uv}$. For $p<i$, $(g*h)(r_p)=g(h(r_p))$. In the low case, if $v\le i$ and $p<v$, then $h(r_p)$ is below a spare after $r_v$ and before $r_j$. Thus the result is bounded by an accepted first image. If $v<i$, the necessary upper inequality $r_p<g(r_v)$ already gives $p<v$. For $v>i$ in the low case, $g(r_v)$ is below the spare after $r_j$, so $p\le j$. But $(g*h)(r_j)=g(h(r_i))$ is bounded by the image under $g$ of the spare after $r_v$. This proves the low assertion.

In the high case $u>i$ makes $g(r_u)$ too large, and $u=i$ forces $p>j$. For $u<i$ and $p<i$ the necessary lower inequality gives $u<p$. Then $h(r_p)>r_j$ by the high comparison or $p\ge v$, making the output too large. Hence $p\ge i$, which forces $v\ge i$. Also $h(r_i)>r_j$, so $(g*h)(r_j)\ge B$ and $p<j$. In this optional thinning use first images and the cutoff $C$ of the larger homogeneous system, including its spares. The polynomial bound in (4) uses no such thinning.

## 6. How far the proof extends

There is a limited extension to arbitrary lengths. Define $E_*$ by replacing (2) by all left-associated products of the $g_{ij}$ evaluated at $r_p$, including the empty word, and again testing only readings below $B$. It follows from F, using the extraction in §1 and the full interval test. I have **not** proved the converse.

Assume $E_*$ and make the same construction. At $c$, all legal walks starting with $f=c$ and having every subsequent endpoint $w\ge c$ pass, with no length bound. In fact one may also allow a strict second step $b<w<c$ by (13), or a matched second step by its root bound.

To see this, keep the root $q$ of (13). After the first step the state is $q*V$ where $V$ is a word in the $F_{ab}[t_c]$. All ordinary readings of this state on earlier probes pass by (9) for arbitrary words. The same holds on $\tau_{t_c}=J_{t_c}(r_{t_c})$, since (2) in the original system allows this input as well. The transport proof of (9) only needs the input to be of the form $J_{t_c}(r_p)$.

For a further legal letter on $u<v<w$ with $w\ge c$, the middle $v$ is below $c$. The state $U=q*V$ kills $m_{t_c}$, so drops $Z_w$ and the outer clip. If $w=c$ the desired common endpoint is already present. If $w>c$, equation (8) drops all shifts with index $>t_c$. At the remaining shift $D_{t_c}$, either $U*D_{t_c}=e$ and we have the common endpoint, or $U*D_{t_c}$ is a root at $U(\tau_{t_c})$ since $U(m_{t_c})=\infty$. That root bounds the entire remaining run by an accepted value. In the common-endpoint case (6) gives the next state as $q*(V*F_{uv}[t_c])$, which continues the induction. All legal states are ordinary because the middle of the incoming row survives.

For a general later step with $w<c$, legality only says $U(s_w)=\infty$ and $U(v)<\infty$. It need not give $U(w)=\infty$ by the argument above. When $U(w)$ is ordinary, $U*Z_w$ has ordinary square and the root argument fails. Even when $U(m_{t_w})=\infty$, erasing the shift at index $t_w$ would require checking the earlier $\tau_{t_w}$. The next section handles the latter issue at fixed depth.

## 7. A restriction on failures at every fixed depth

There is a further result using the cube preorder. Fix a positive integer $h$ in advance and use $E_h$ with **all** left-associated products of at most $h$ core letters in the list, as in §6. This convention suffices for the argument below. At depth two this agrees with (2). If $v\ge j$, the second trajectory entry of $g_{ij}*g_{uv}$ is $g_{ij}(r_v)\ge B$ when its start is ordinary. Thus any output below $B$ on a core input is just that input. The same holds for the identity label.

**Theorem.** For each $n$, a sufficiently large $E_h$ system gives an array on $n$ pairs in which every failing legal walk of length at most $h$ at $c$ has the following properties.

1. Its first letter ends at $c$.
2. At some step, necessarily the third or later, the incoming letter ends at a mark $w<c$ that occurred as a **start or middle** of an earlier letter. For the state $U$ just before this step,

$$
                       U(w)<\infty=U(s_w).                        \tag{15}
$$

In particular $w$ must be the greatest surviving mark. Merely repeating an earlier endpoint does not suffice. In fact, proving the absence of (15) for these returns, or bounding all their continuations, would suffice at depth $h$. The selection has polynomial cost for fixed $h$.

### Choosing two kinds of spare points

Keep the construction (7)–(12), now with one extra endpoint index $K=k-1$ beyond all blocks. In each of $n$ groups allow $Q$ disjoint candidate blocks, each consisting in order of one $q_c$, $Q$ choices of $t_c$, one $i_c$ and one $j_c$. Thus $k=1+nQ(Q+3)$ suffices. Choose independently a block and an internal choice in each group. Write $c=m_{i_c}$, $s_c=m_{j_c}$ as before.

Impose the following requirements. In each, words on labels are left-associated. The estimates below also prove that all the choices can be made at once.

**A. Words not naming the target.** Fix $c$ and a nonempty word $V$ of length at most $h$ in final letters $G$ from (11) and additional labels $F_{uv}[K]$, with no block name $c$ anywhere in the word. Require

$$
 \begin{aligned}
        \delta V<c &\quad\Longrightarrow\quad V(\tau_{t_c})\ge c,\\
        V(p)&\notin [m_{q_c},c)
           \qquad(p\text{ a probe from any other block}).
 \end{aligned}                                                     \tag{16}
$$

Condition on the other groups and the internal choice number at $c$, varying only its block. The second requirement loses at most one choice per probe. For the first, at most one candidate has $\tau_{t_c}<\delta V<c$. On all other bad candidates, $z=\tau_{t_c}$ satisfies $\delta V\le z$ and $V(z)<c$. There cannot be three such candidates in order. Their points would satisfy

$$
               V(z_1)<c_1<z_2,\qquad V(z_2)<c_2<z_3,
               \qquad V(z_3)<c_3<\infty ,
$$

implying $V^3(z_1)<\infty$ by monotonicity, contrary to the cube preorder at $z_1\ge\delta V$. Hence the first requirement loses at most three choices. Here the superscript 3 denotes iteration of the action of the label $V$.

**B. Words with one common endpoint.** For $w<c$ consider any nonempty word $V$ of length at most $h$ in $F_{ab}[t_c]$ with $a<b<c$. Let $\lambda$ be the least level $z$ with $V(z)\ge m_{t_c}$. Require

$$
 \begin{aligned}
       \lambda &\notin (\tau_{t_w},m_{t_w}],\\
       \lambda &\notin (w,s_w] \qquad
                \text{if no pair of indices in }V\text{ names }w .
 \end{aligned}                                                     \tag{17}
$$

Even if some pair names $w$, the word and $\lambda$ are independent of the internal choice $t_w$. The intervals in the first line are disjoint as this choice varies, by (7). In the second line $\lambda$ is independent of the entire block at $w$, and the intervals are again disjoint. Each condition has probability of failure at most $1/Q$.

For example take

$$
 Q=1+\sum_{s=1}^{h}\bigl(n(3+2n)(n^3+n^2)^s+2n^2(n^2)^s\bigr).
$$

The first summand counts the losses in A over targets, words of length $s$ and probes. The second counts B over targets, earlier blocks and words. The union bound gives the required choice. This is finite counting as in §3.

### Applying the selection

**First endpoint $f>c$.** After each nonempty prefix the state has the form $U=R_c V\ne e$ as in A. Initially take $V=G$. At a subsequent letter, starts and middles are below $c$ by legality. If $w\ne c$, append the actual letter, using (6). If $w=c$, (16) gives $U(\tau_{t_c})=\infty$, since $\delta V<c$. Thus $U$ erases $Z_c$ and every $D_i$ for $i\ge t_c$. The clip disappears by legality, so

$$
                  U*H=U*F_{uv}[t_c]=U*F_{uv}[K].
$$

Append the last label by (6). It does not name $c$. In either case the new state is ordinary, so the uncut word starts below $c$. This proves the induction. A surviving reading is $V(p)$ with $p<c$, hence below $m_{q_c}$ by (16). It passes by (12).

**First endpoint $f=c$.** As in §6 maintain $U=q*V\ne e$ where $q=P_c*Z_c$ and $V$ is as in B. The initial state, ordinary readings and any next letter ending at or above $c$ are covered by the proof of §6, using only the word lengths reached so far. In particular a bound by a reading of the present prefix costs no additional letter. For a letter ending at $w<c$ the following cases exhaust the possibilities.

* If $U(w)<\infty$, then legality gives $U(s_w)=\infty$. Since $U$ is $V$ cut at $m_{t_c}$, this places $\lambda$ in $(w,s_w]$. By (17), $w$ occurs in an earlier pair of indices. This is (15).
* If $U(w)=\infty$ and $U(m_{t_w})<\infty$, then $U*Z_w$ is a root at $U(m_{t_w})$. It bounds all subsequent readings, as in §4. This value passes by (9) for the current word, since $m_{t_w}=J_{t_c}(r_{t_w})$.
* If $U(m_{t_w})=\infty$, then $\lambda\le m_{t_w}$. The first line of (17) gives $\lambda\le\tau_{t_w}$. Thus $U$ erases $Z_w$ and all $D_i$ for $i\ge t_w$. We obtain $U*H=U*F_{uv}[t_c]$ and extend the word by (6).

Until (15) occurs every prefix therefore either has a passing reading or has a root bound for the rest of the walk. In the first state after $f=c$, the first killed level is the middle $b$. No pair $w<s_w$ straddles that mark with $w<b\le s_w$, so (15) cannot occur at the second step. This proves the theorem.

For the first open depth, $h=3$, the conclusion is especially concrete. Write the first two letters as $a\to b\to c$ and $u\to v\to f$. A failure must have $v<b<f$, since the matched case is bounded forever. The third endpoint lies in $\{a,b,u,v\}$ and is the last surviving mark of the two-letter state. In the original system this last comparison is exactly
$$
 (g_{i_a i_b}*g_{i_u i_v})(r_{i_w})<B
       \ \le\ (g_{i_a i_b}*g_{i_u i_v})(r_{j_w}).
$$
Indeed both probes are images under $J_{t_c}$ and the state is (13). This gives a test directly on the original rows for which returns need attention.

The argument for the selection depends on $h$. The walk bound in a finished finite algebra can depend on that algebra, which itself depends on the size requested. Substituting that bound for $h$ in advance would be circular.

## 8. Checks

Run `python3 column_check.py` with assertions enabled. The local checks use classical Laver tables. They verify transport on all lower inputs of the enumerated pairs, erasure at the label level and the root bound on ordinary outputs.

| Table size | Single shifts | Transported pairs | Erasures | Root bounds |
| ---: | ---: | ---: | ---: | ---: |
| 128 | 46 | 20 | 180 | 64 |
| 256 | 96 | 240 | 792 | 288 |
| 512 | 199 | 3,492 | 3,866 | 1,322 |
| 1,024 | 405 | 34,032 | 16,092 | 5,628 |

There was no surviving two-shift instance with the prescribed common middle in these small searches. The general iteration, block selection and equivalence are paper arguments, without a Lean verification. The checks do not assume that an entire classical table has the cube preorder.

[O]: ../strict-overlap/README.md
[W]: ../compatible-rows/README.md
