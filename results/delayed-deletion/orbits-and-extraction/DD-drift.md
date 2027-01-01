> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-drift.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# When finite DD transports force a changing answer

27 December 2026

The two main results concern the quantifiers in [DD-simultaneous.md](DD-simultaneous.md).

* Even on a countable monoid solving **all ordinary DD squares**, with all cuts, a fixed left mask can transport **every finite right submonoid**, satisfying multiplication, first differences and both square laws on the entire order, yet have **no single projected answer** for one fixed short mask that works over all enlargements. One low entry must grow arbitrarily large. The example is in §3.
* Requiring the answers to serve as left masks for the inverse law as well changes the conclusion. An unbounded family of choices can then require a whole interval of order type at least $\omega^2$ inside one gap between two fixed values. In particular, if the greatest visible point is at most $\omega^2$, one can simultaneously stabilize the projections for all right masks hitting the first limit at the same input as the left mask. The more general criterion in §2 gives necessary lower bounds of $\omega^3$ and $\omega^\omega$ in two cases with infinitely many extensions.

The example deliberately separates the two hypotheses. It fails even one necessary inverse test with one of its own answers on the left. I have no counterexample to the simultaneous theorem's **full** hypothesis implying coherence. Nor does this establish DD from 2-hugeness.

## 1. Setup

There is a well-order with marker $s$. A mask lists visible points strictly increasingly and then takes value $s$ forever, including at $s$. Use $FG=F\circ G$, first move $\delta F$ (default $s$), cut $P_t$ fixing points below $t$ and saturating at and above $t$, and
$$
 F^-(u)=\min\{i:F(i)\ge u\},\qquad
 \Delta(B,C)=\min((\operatorname{ran}B\mathbin{\triangle}\operatorname{ran}C)\cup\{s\}).
$$
All proper masks cross, meaning a finite iterate takes the first move to the marker. Such masks move every point from their first move onward, except the marker. Every mask is extensive.

An ordinary DD answer satisfies $DA=AB$ and $\delta D=A(\delta B)$. DD asks for every natural $k$ for a finite family on a finite order answering all ordered pairs and containing a starter $h$ with $h(0)>0$ and $h^k(0)<s$.

Here $M$ is a monoid of masks with all cuts. The stronger property from the draft 2-huge argument is that for each proper $A$, each finite unital right submonoid $N$ and finite test set $X$, there is a unital homomorphism $T:N\to M$ with
$$
\begin{aligned}
 \Delta(T(B),T(C))&=A(\Delta(B,C)),\\
 T(B)(A(x))&=A(B(x)) && (x\in X),\\
 T(B)^-(A(x))&=A(B^-(x)) && (x\in X,\ A(x)<s).
\end{aligned}                                                    \tag{1}
$$
The images also have lower ordinal ranks than $A$. The positive argument below does not use the ranks. The negative construction gives (1) for **one designated left mask** and all right submonoids and tests. Its image ranks can also be taken smaller for that mask.

Finite requests can be combined. For finitely many generators, take one $F$ of least first move $a$ and choose $m$ with $F^m(a)=s$. Every word containing at least $m$ copies of $F$ equals $P_a$ by extensivity. All other words split into at most $m$ words on fewer generators separated by copies of $F$. Induction proves local finiteness. The same comparison with repetitions of a least-starting letter gives crossing for every proper product.

Use $w=\omega$, the first point after all finite positions, and fix $A$ starting below $w$. Take
$$
 q=A^-(w).
$$
This is finite by crossing. We study $A(w)<s$, so $A(n)$ is visible for all finite $n$. The easier finite-length case $A(q)=s$ is treated in the previous note. Clipping below $t$ means multiplying by $P_t$ on the left. Within one map (1),
$$
       P_wT(B)=P_wT(C)\quad\Longleftrightarrow\quad P_q B=P_q C. \tag{2}
$$
Indeed the first difference of two masks is the smaller value at their first differing input, with default $s$. Equation (2) follows by comparison with $w$. There are only finitely many possible $R=P_qB$. They belong to $M$.

The question is whether one can choose the projected lists once, so that for **every** finite enlargement of the right monoid and tests there exists a permissible map with those lists. When discussing a collection of $R$'s, include them in every request. This choice must work even if the enlarged monoid also includes right masks outside the collection.

## 2. An interval bound from using answers on the left

### A general constraint on gaps

Suppose $G(i)=j$ and $F(j+1)<s$. Then
$$
      \operatorname{otp}[F(i),F(i+1))
      \ \le\ \operatorname{otp}[F(j),F(j+1)).                    \tag{3}
$$
Here we need only one answer $H$ for $F,G$, with the forward test at $i$ and the inverse test at $j+1$. Since $G^-(j+1)=i+1$, they give
$$
                H(F(i))=F(j),\qquad H^-(F(j+1))=F(i+1).
$$
Thus $H$ embeds the first interval into the second. The points $i+1$ and $j+1$ are successors on the order carrying the inverse law. One cannot freely pass this proof to a thinned order whose inverse cuts have changed.

### A sufficient condition for coherence

Fix a nonidentity projection $R=P_qB\ne P_q$ of length $l$. Suppose it has at least one extension $B\in M$ with
$$
                      m=B(q-1)<w.                               \tag{4}
$$
We take $q>0$. Necessarily $l<q$ and $m\ge q$. The following conclusion only requires (1) at $A$ and the two tests of (3) whenever used.

**Theorem.** If
$$
                   A(m+1)<A(m)+\omega^2,                         \tag{5}
$$
then after including this one $B$ and finitely many fixed tests, the possible $P_wT(R)$ form a finite set over **all** further requests. When $A(q)=w$, put $h=B(l)$ so $q\le h\le m$. The following more generous sufficient condition works.
$$
                   A(m+1)<A(m)+A(h)\cdot\omega .                \tag{6}
$$
If $l=q-1$, the right side simplifies to $A(m)\cdot\omega$. These are ordinal operations in the order shown.

**Proof.** Include the forward tests at every finite position through $q$, and the inverse test at $m+1$. Put $F=T(B)$. The two key equalities are
$$
 F(A(q-1))=A(m),\qquad F^-(A(m+1))=A(q)\ge w.                    \tag{7}
$$
The second holds because $B^-(m+1)=q$. Thus a whole infinite tail of finite inputs is mapped inside $[A(m),A(m+1))$.

The first high input of $F$ is at most $A(l)<w$, since $B(l)\ge q$. If this first high input is zero, the low list is empty. Otherwise write it as $i+1$. So $i$ is drawn from a fixed finite set,
$$
 F(i)<w\le F(i+1),\qquad
           \gamma=\operatorname{otp}[F(i),F(i+1))\ge\omega .
$$
Consider the set of possible finite images of this **input**, in the whole monoid,
$$
                    U_i=\{j<w:(\exists G\in M)\ G(i)=j\}.
$$
If $U_i$ is infinite, it contains infinitely many $j\ge A(q-1)$. By (7), $F(j+1)<A(m+1)$. Apply (3) with this fixed $F$ and the respective $G$'s. There are now infinitely many disjoint successive intervals $[F(j),F(j+1))$ of type at least $\gamma$ inside $[A(m),A(m+1))$. Hence
$$
                 A(m+1)\ge A(m)+\gamma\cdot\omega
                           \ge A(m)+\omega^2.                   \tag{8}
$$
This rules out infinite $U_i$ under (5).

For (6) include the inverse test at $q$ as well. Since $A(q)=w$,
$$
              F^-(w)=F^-(A(q))=A(l).
$$
Thus $i+1=A(l)$ and $F(i+1)=A(h)$. Removing the finite prefix $F(i)$ from the infinite ordinal $A(h)$ leaves type $A(h)$. Now (8) contradicts (6).

In all the indicated cases the last low value $F(i)$ lies in the union of the finite $U_i$'s among a fixed finite list of indices. This bounds every low entry, independently of the request. By (2) the list is also the low list of $T(R)$. This proves finiteness. $\square$

**Simultaneous choice.** For every projection admitting (4) and (5), or (4) and (6) with $A(q)=w$, put one such extension and its tests into the base request. There are only finitely many projections. A fixed collection of their projected lists can be realized over every further finite request. Otherwise each of the finitely many candidate collections is excluded by some request, and the finite union of those requests excludes them all. The projected identity $P_q$ causes no problem, by (2) with $C=1$.

**Consequences.**

* If the greatest visible point is at most $\omega^2$, (5) is automatic, since $A(m+1)<A(w)$. In particular all right masks with $B(q)=w$ are covered. They have $B(q-1)<w$ by strict increase. For $q=0$ the projected identity is the only case.
* Fix $R$ and suppose there are infinitely many different $m$ as in (4). If projected entries can still escape after arbitrary finite enlargements, every one of these $m$ satisfies $A(m+1)\ge A(m)+\omega^2$. Summing over the disjoint intervals gives $A(w)\ge\omega^3$. This works even if $A(q)>w$.
* Now suppose $A(q)=w$. If the **first** new entry $h=B(l)$ can be arbitrarily large among extensions satisfying (4), escape requires $A(w)\ge\omega^\omega$. Indeed choose extensions with $h_{j+1}\ge m_j+1$. Then $A(h_{j+1})\ge A(m_j+1)\ge A(h_j)\cdot\omega$ by failure of (6), starting at $A(h_0)\ge\omega$. This includes the case $l=q-1$ with infinitely many $m$.
* These are tests on the original countable order. The large-cardinal selection has not furnished the required small intervals. There may also be projections with no extension satisfying (4).

The useful point of the proof is that **one fixed answer** $F$ sees every later candidate value $G(i)$. There is no limit of choices of $T$ and no assumption that $G$ and $F$ were selected in one round.

## 3. A changing entry forced by a full row of finite transports

Here is the counterexample when we assume (1) only for one fixed $A$. We still require every element to solve ordinary DD on both sides, with all inputs tested.

### The masks

Take $w=\omega$, $d=\omega^2$, $s=d+1$. Put $x=3$, $y=5$. The special left mask is
$$
 A(0)=x,\quad A(1)=y,\quad
 A(i)=\omega\cdot(i-1)\ (2\le i<w),\quad A(w)=d.
$$
It saturates thereafter. Thus $q=2$. Write $Z=A(x)$ and $V=A(y)$. Expressions such as $A(n)+r$ add the finite offset on the right. The monoid $M$ is generated by the following countable collection.

1. All cuts and, for finite $n\ge7$, the lists $B_n=(1,n,w)$ and $J_n=(0,n)$.
2. $A$ and the mask $E$ fixing below $x$, with
   $$
       E(x)=Z,\quad E(x+1)=Z+1,\quad E(y+r)=V+r\ (r<w),\quad E(w)=d.
   $$
3. For finite $7\le n\le t$, the masks $D_{n,t}$ fixing below $x$, with
   $$
     D_{n,t}(x)=y,\qquad D_{n,t}(x+1)=t,\qquad
     D_{n,t}(y+r)=A(n)+t r\ (r<w),\qquad D_{n,t}(w)=d.
                                                                    \tag{9}
   $$
4. Masks $K$ fixing below $y$ and then listing values strictly above $w$ at inputs in an initial segment of $[y,w)$. Include the following two kinds, with $n,t$ as in (9).
   * $K(y+r)=A(n)+tr$ for every finite $r$.
   * For $u\ge7$ finite, $K(y+r)=A(n)+r$ when $y+r<t$, with one last entry $K(t)=A(n)+t(u-y)$.
5. Masks $H$ fixing below $Z$ and then listing values at least $V$ at inputs in an initial segment of $[Z,V)$. Include the following two kinds.
   * For $u\ge7$ finite, $H(Z)=V$ and $H(Z+1)=V+(u-y)$, ending there.
   * For $u,t\ge7$ finite and $r<w$,
     $$
      H(Z+r)=V+(t-y)r,\qquad
      H(A(x+1)+r)=A(u)+t(t-y)r .
     $$

Every unspecified tail is saturated. The two infinite blocks in the last formula are consecutive and cover $[Z,V)$. Each list is strictly increasing until saturation. Every generator crosses directly, and the product argument in §1 applies. Notice that every low-starting generator sends $w$ to $d$ or $s$. This persists for every low-starting word, since one of its factors has this property and all factors are extensive.

### Transport of an arbitrary finite right monoid at $A$

Fix a finite unital submonoid $N\subset M$. Express its elements by finitely many generator words. Choose one integer $t\ge7$ at least as large as every $n$ of a letter $B_n$ or $J_n$ used in these words. Define positive integer weights on finite indices by
$$
 c_i=\begin{cases}
 t-y & i=1\text{ or }i=y,\\
 t(t-y) & i\ge7,\\
 1 & \text{otherwise}.
 \end{cases}
$$
Partition the positions from $x$ through $d$ into blocks $[A(i),A(i+1))$ for finite $i$, and the singleton $\{d\}$ indexed by $w$. The first block has length two. All other finite-index blocks have length $\omega$.

For a right mask $G$ define a block action $T_t(G)$ fixing below $x$ and fixing the marker. For an input $A(i)+r$ in a block, put $j=G(i)$. Use
$$
 T_t(G)(A(i)+r)=
 \begin{cases}
   A(j)+(c_j/c_i)r & j<w,\\
   d & j=w,\ r=0,\\
   s & j>w\text{ or }(j=w,\ r>0).
 \end{cases}                                                      \tag{10}
$$
At $i=w$ only $r=0$ is used and $j\ge w$.

Here are the details that ensure (10) works. On finite inputs the only strict arrows to finite values of generators, apart from the cuts which have none, are
$$
 0\to1,\quad 0\to x,\quad 1\to y,\quad 1\to n,\quad
 x\to y,\quad x+1\to u\qquad(n,u\ge7).
$$
The weight divides the target weight on every arrow, hence also along every word. The offset remains inside its target block. Positive offsets stay positive until saturation. Formula (10) gives a mask and respects multiplication, because the ratios multiply and the collapse at the singleton block is permanent for positive offsets. The identity acts identically. These assertions about the action formula hold independently of whether the result belongs to $M$.

For our chosen words, membership in $M$ follows from the generator table.

| Right generator | Its image under (10) |
|---|---|
| $P_v$ | $P_{A(v)}$ |
| $A$ | $E$ |
| $B_n$ | $D_{n,t}$ |
| $J_n$ | the first kind of $K$ with parameters $n,t$ |
| $D_{n,u}$ | the second kind of $H$ with parameters $u,t$ |
| $E$ | $P_Z$ |
| either $K$ | $P_V$ |
| either $H$ | identity |

In particular $T_t(B_n)$ belongs to $M$ for the chosen $n$ because $t\ge n$. The formula uses $G$ itself, so different word representations yield the same map on $N$. Its images fix below $x$ and have smaller rank than $A$ if identity has rank zero, $A$ rank two and all other proper elements rank one. This rank assignment is asserted for the designated row alone.

At each anchor $A(i)$ the forward square is immediate. For $i\le w$ the first input reaching $A(i)$ is precisely $A(G^-(i))$. Earlier blocks have outputs strictly below this target and the new block starts at or above it. This proves the entire inverse law. If $G,L$ first disagree at $i$ with smaller value $j$, their block actions agree before $A(i)$ and first disagree there with smaller value $A(j)$ when $j\le w$. Otherwise the two block actions agree everywhere. Thus the first-difference law holds too. This proves (1) with all inputs tested at once.

### The ordinary squares for all other left operands

We check generator pairs. For any $F,G$ the following rules are valid.

* If $F(\delta G)=s$ use identity. Indeed $FG=F$.
* If $\delta G<\delta F$ and $FG(\delta F)=s$, use $FG$. Its first move is $\delta G$ and $(FG)F=FG$, by agreement below $\delta F$ and saturation thereafter.
* A cut on the right gives $P_{F(\delta G)}$. A left cut $P_v$ uses $P_v G$ when $\delta G<v$, and identity otherwise.

For left $A$ use the preceding table, choosing $t$ large enough. For the remaining generator pairs, after the general rules, use the following exceptions to the default answer $P_{F(\delta G)}$.

| $F$ | $G$ | Answer |
|---|---|---|
| $B_n$ | $B_m$ | $J_n$ |
| $D_{n,t}$ | $D_{m,u}$ | second kind of $K$, with parameters $n,t,u$ |
| $E$ | $D_{m,u}$ | first kind of $H$, with parameter $u$ |

For the middle row, $F(x)=y$, $F(x+1)=t$, and the required new values there are $A(n)$ and $A(n)+t(u-y)$. From input $y$ of the old square onward the product saturates. The last row similarly prescribes $V$ and $V+(u-y)$ at $Z,Z+1$. In the first row $B_n B_m$ has just the value $n$ at zero.

For clarity, the default cut works whenever $FG(\delta G)=s$, since earlier inputs have $G(i)=i$. For $B_n$ the only right generators starting below 3 are $A,B_m,J_m$ and cuts. Only $B_m$ leaves the product visible at its first move. A left $J_n$ uses the product for earlier starters, and saturates at the first move for the other nontrivial cases. For left $D_{n,t}$ or $E$ every earlier non-cut starter sends $x$ strictly above $w$ or saturates, so the product rule applies. Of the starters at $x$ or later, only the $D_{m,u}$ require the table. For left $K$, every earlier non-cut starter sends $y$ above $w$ or saturates. Other $K$'s send $y$ above $w$ as well. For left $H$, all earlier non-cut starters saturate at $Z$, and another $H$ sends $Z$ to at least $V$. This exhausts the cases.

Multiply answers for right words, using $\delta(FG)=\min(\delta F,\delta G)$. For a left word transport through its letters starting at the innermost one. This proves all ordinary DD equations in $M$.

### Why no single low answer works

Fix $R=(1)=P_2B_n$ for all $n$. For any answer $F$ to $A,B_n$ tested at $0,1,2$, we require
$$
           \delta F=x,\quad F(x)=y,\quad F(y)=A(n),\quad F(w)=d.  \tag{11}
$$
In $M$ this forces $F=D_{n,t}$ for some $t\ge n$. To see this, read a word for $F$ in order of application. Before its first letter starting below $w$, all letters must fix $w$, since otherwise that low letter saturates. The low letter must send $w$ to $d$. Every subsequent proper letter would saturate $d$ by crossing, so there is none. The preceding letters fix all inputs through $w$ and the low letter saturates above $w$. Hence $F$ equals this one low letter. Of $A,E,D_{m,t}$ only the indicated $D_{n,t}$ meet (11).

By (2), whenever $R,B_n$ are present the projected reply to $R$ must agree with $D_{n,t}$ below $w$. In particular
$$
                         T(R)(4)=t\ge n,\qquad t<w .              \tag{12}
$$
Every finite request works, yet each proposed finite value at 4 is excluded by a single further right operand. In fact the choices (10) realize $T_t(R)=(0,1,2,5,t)$.

### The exact failure when the answer is used on the left

For $F=D_{n,t}$ take $G=F$, $i=4$ and $j=t$. Then
$$
       \operatorname{otp}[F(4),F(5))=A(n),\qquad
       \operatorname{otp}[F(t),F(t+1))=t .
$$
The first is infinite, the second finite. Thus no mask anywhere can answer $F,F$ with the forward test at 4 and inverse test at $t+1$. Ordinary squares still exist. This is also the pattern excluded in §2, since $A(n+1)=A(n)+\omega$.

There is a second failure at the earlier left mask $B_n$. An inverse answer to $B_n,B_m$ would have to fix zero, send 1 to $n$ and have inverse cut at $w$ equal to $n$ (use $B_m^-(2)=1$). It would start at 1 and send 2 below $w$. No such mask can occur in an ordinary complete family with this $A$ in which every low starter sends $w$ to $d$ or $s$. Indeed for such a mask $L$, an answer to $A,L$ would start at $A(1)=5$ and would send $w=A(2)$ to $A(L(2))<d$.

The construction isolates why a proof based only on one left mask, even using its full monoid of ordinary answers as further right operands, cannot settle coherence. It does not exhibit a failure of finite extraction. For instance the submonoid generated by $A,E,P_Z$ is finite and already solves its ordinary generator pairs using the preceding table and cut rules.

## 4. A weaker way to reuse answers for DD

Here is a separate positive result. It explains which part of simultaneous transport can be dropped for ordinary DD and why the example above presents a problem for the substitution argument too.

Assume (1) at $A$ with $A(w)=d$ the greatest visible point, so its visible domain has length $r=w+1$. Put $U=\{G\in M:\delta G\ge q\}$. Suppose the monoid clipped at $r$ is generated by the images of $U$ and finitely many additional masks $S\subseteq M$. Clipping is a homomorphism by extensivity, with identity $P_r$ on the clipped order.

Then one can choose answers $D_B$ for **all** $B\in M$ at once, satisfying the forward and inverse laws at every input, whose low projections form a unital homomorphism
$$
              P_q B\longmapsto P_w D_B
$$
and preserve the first differences below $q$ under $A$. This claim allows the chosen answers to disagree with multiplication above $w$. It also makes no rank claim about a product as an element of $M$. Each answer can be expressed as a finite product of answers of lower rank than $A$.

**Proof.** First, any one right mask $G$ requires only finitely many tests to force both equations everywhere. If $G$ starts low let $p=G^-(w)$, finite by crossing. Test through $p+1$ and at $w$. Beyond $p$ all forward products saturate. For the inverse equations, $G^-(i)$ is constant $p$ for $i\le w$ above the last low output of $G$. Include all finite tests through one beyond that last low output, or zero if there are none. Monotonicity and the test at $w$ give equality on the interval between. If $G$ fixes all lows, the first-move law makes the answer fix every $A(i)$ for $i<w$ and all smaller arguments. Only $w$ needs testing. Inputs strictly above $w$ give saturation and require no inverse tests.

Choose one map for the finite monoid generated by $S$, with enough tests for all of it. Choose answers separately for the other factors in $U$. Every such answer fixes the lows by the first-move equation. For each $B$ choose a word in $S\cup U$ representing it after clipping at $r$ and multiply the chosen answers in the same order. The forward squares compose, and the inverse squares compose by $(FG)^-=G^-F^-$. Intermediate inverse arguments never increase. The first-move law composes by taking minima. Clipping the right word at $r$ leaves the required results unchanged, including inverse cuts at arguments below $r$.

In the low projection delete the answers for $U$, which act as identity there. On the right one can likewise delete their original factors when clipping at $q$. What remains belongs to the one finite monoid for which the fixed map was chosen. Equation (2) therefore proves independence of the low result from the factorization, and multiplication and first differences follow on that projection. $\square$

### An obstruction to that method

Suppose also that all low starters send $w$ to $d$ or $s$, as in the example. For any $G$ starting below $q$, necessarily $G(q)\ge w$. Otherwise an answer to $A,G$ at $q$ starts low but takes a value below $d$ at $A(q)\ge w$. This contradicts the assumption. Only the ordinary forward square is used.

If $B(q)=w$ and $\delta B<q$, then every factorization of $P_r B$ has a factor with exactly that same clipped action. Read the factors in order of application to $q$. Before the first one with first move below $q$, the current point has to stay at $q$, since that factor sends anything larger strictly above $w$. The factor itself must send $q$ to $w$, and all subsequent factors must fix $w$. Thus the earlier factors fix through $q$, and the later ones fix through $w$. Above input $q$ the clipped product already saturates. This proves the claim.

Consequently infinitely many distinct restrictions through $q$ in this class preclude the finite generation hypothesis. The $B_n$ in §3 have exactly this property. They also show that using one fixed projected answer even for ordinary squares can fail if one requires all answers to stay inside the given monoid.

### A small extension available without any hypotheses on ranks

There is a useful free operation at a protected position. Suppose on an ordinary complete monoid every low starter sends $w$ to $d$ or $s$. Take a finite position $p$ such that $G(p)\ge p+2$ whenever $\delta G<p$. In particular $p=q$ above works. One can adjoin **all** masks fixing below $p$, taking $p,p+1$ to arbitrary $w\le z<z'\le d$, then saturating. Include all cuts, all single-entry continuations $J_{a,b}$ fixing below $a$ and sending $a$ to $b>a$ before saturating, and products.

To check this, a left $J_{a,b}$ uses the product, $P_b$, or identity as the right first move is before, at, or after $a$. A right $J_{a,b}$ against $F$ gives $J_{F(a),F(b)}$ when those values are distinct, interpreting a marker second value as a cut, and gives identity when both saturate. The new $J$'s preserve the condition at $p$ since an earlier one saturates there.

For a new two-entry mask $K$ on the left and an earlier right move use the product. At equal first move use $J_{z,z'}$ if the right mask sends $p$ to $p+1$, and $P_z$ otherwise. At first move $p+1$ use $P_{z'}$, and later use identity. For $K$ on the right, a high-starting $F$ fixes $p,p+1$ and just changes the outputs to $F(z),F(z')$, possibly truncating the list. A low-starting $F$ has $F(z')=s$, so only a single-entry continuation, cut or identity is needed at $F(p)$. The word rules finish the verification. This operation is for ordinary DD. No inverse law is asserted for these added masks.

## 5. Scope and checks

The finite calculations are in [`check-DD-drift.py`](check-DD-drift.py). Run with ordinary Python 3 and assertions enabled. At $t=10$ it checks 35,344 ordered generator pairs at 127 sampled ordinal positions, including the left-$A$ formula. It closes a finite set of projections on the right, checking 1,444 products and first-difference comparisons on the 38 resulting lists with sampled offsets. It separately checks 379,832 instances of the interval argument at finite width seven. The symbolic samples encode $\omega j+k$ by a pair of integer coordinates. No finite sample establishes an ordinal identity. The proofs above handle the unbounded parameters.

For the 2-huge question the next distinction is between projections that have an extension as in (4) and projections that have none. The second kind cannot use the infinite interval in (7). A particularly concrete remaining case has $q=3$ and right lists $(2,n)$ with $n$ unbounded and $A(0)+1<A(1)$. Here $A(2)<w$ and a square tested at 2 forces saturation by $A(2)$, so large candidate values at a skipped position may already be beyond the length of the very answer one would like to use on the left. The other open case is when (4) holds but the copied gaps really are large enough for (8). A resolution for one row would still leave the choice of a finite family closed under using its answers as new operands. The comparison of DD with LT remains open here.
