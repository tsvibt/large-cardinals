> **Provenance.** Imported 2026-12-31. Source: branch cardinals/woodin-multiple-reaches, commit ec225533b749, path jobs/2026-12-26-woodin-multiple-reaches/earlier/woodin-intervals.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Searching one word between two answers from another

Woodin cardinals · Research draft · 26 December 2026 · [Previous selector algebra](woodin-binary-words.md) · [Project question](../../../program/questions-by-cardinal/README.md#woodin)

**Main result.** On infinite words, two operations that search open intervals for a 1, together with comparison, reading a bit and constants 0 and 1, suffice in the product principle (1) to characterize Woodinness. They replace both unrestricted child operations from the previous note. They also let us dispense with the separate coverage condition and the choice of target width. With just one direction I obtain a fixed normal measure and a family of ultrapowers that locally capture arbitrary families of subsets of the critical point when the schedule grows sufficiently quickly. This implies $\mu$-measurability at the chosen cutoff. I do not know the exact strength of the one-direction principle.

**Finite outcome.** I tested two interpretations of repeated searches. In the first, searches alternate between the same two words. Requiring both endpoints to be earlier answers gives an exact maximum of $k+2$ visible positions through depth $k$ on binary words. Allowing the outer boundaries again raises it to about $k^3/12$. In the second, terms descend the tree of even and odd children as in the infinite algebra. In the periodic version, even arbitrary nesting with a first-1 selector has a finite compression bound. The sharpest difference appears when a challenger names extra arbitrary selectors and the responder can choose their images freely. **With one search direction every fixed simultaneous list can be handled at suitable finite widths. With both directions even one challenge defeats every enlargement** (§9). **I have no arithmetic reversal to a large-cardinal theory.**

All equivalences and combinatorial calculations below are proposed proofs for review. The cited sources give background and related results. The accompanying finite tests do not verify the infinitary arguments.

## 1. A principle with a fixed target

Let $\delta$ be strongly inaccessible. For an infinite cardinal $m$, let $X_m=2^m$, a set of binary words with positions starting at 0. Put $x_i(\xi)=x(2\cdot\xi+i)$ for $i=0,1$, using ordinal multiplication with 2 on the left. These are the even and odd entries in each successive block of length $\omega$. Write $u\bowtie v$ for their inverse interleaving.

A selector $p:X_m\to m$ picks one position. On the algebra of all selectors include constants $0,1$ and the operations

$$
\begin{aligned}
 C(p,q)(x)&=\mathbf{1}_{p(x)<q(x)},\\
 R(p)(x)&=x(p(x)),\\
 J_i(p,q)(x)&=\min\{\xi:p(x_i)<\xi<q(x_i),\ x_{1-i}(\xi)=1\},
 \qquad i=0,1.
\end{aligned}
$$

Use $\min\varnothing=0$ in the last line. Since a hit is strictly above the lower endpoint, 0 unambiguously means failure. The returned position belongs to the searched child. Write $\mathcal J_m$ for this algebra.

Write $I_\tau$ for the infinite cardinals below $\tau$. A schedule is a nondecreasing function $s:I_\delta\to I_\delta$ with $s(\alpha)\ge\alpha$. Use ordinary coordinatewise products. For $\xi<\kappa$, $c_\xi$ on row $\alpha$ is the constant selector $\xi$ if $\xi<s(\alpha)$, and 0 otherwise. A bar denotes a constant on the target.

**Interval principle $J(\delta)$.** For each schedule there are an uncountable cardinal $\kappa<\delta$ with $s[I_\kappa]\subseteq\kappa$ and a homomorphism

$$
H:\prod_{\alpha\in I_\kappa}\mathcal J_{s(\alpha)}
\longrightarrow\mathcal J_\delta,\qquad
H(c_\xi)=\bar\xi\quad(\xi<\kappa).
\tag{1}
$$

No extra condition is imposed on the range. There is no primitive operation $p\mapsto (x\mapsto p(x_i))$.

**Theorem.** Over ZFC, $J(\delta)$ is equivalent to $\delta$ being Woodin. For sufficiency of Woodinness we use its predicate characterization. For the reverse implication we prove an explicit representation theorem for every map in (1).

## 2. Why Woodinness supplies the map

Choose $\kappa$ strong below $\delta$ for the predicate coding the graph of $s$. Take $j:V\to M$ with critical point $\kappa$, agreement on that predicate and strength through a rank above $s(\kappa)+\omega$, and $j(\kappa)$ above that rank. Then $j(s)(\kappa)=s(\kappa)$. All $s(\alpha)$ for infinite cardinals $\alpha<\kappa$ are below $\kappa$. Otherwise one of those entries would move to at least $j(\kappa)$, contradicting graph agreement since $s(\alpha)\le s(\kappa)$.

Put $\lambda=s(\kappa)$ and set

$$
H(p)(y)=j(p)(\kappa)(y\upharpoonright\lambda).
$$

All words of length $\lambda$ belong to $M$. Taking children commutes with restriction to $\lambda$. The endpoints on the target always lie below $\lambda$, so the interval searches inspect only the restriction. This verifies (1), including the old constants.

## 3. Reconstructing an embedding

The argument through §3.2 and the finite-tail lemma in §3.4 need only $C,0,1,J_0$ and the old constants. We keep the index 0 to mean that the left child supplies both endpoints.

### 3.1 The ultrafilter at each word

On the set $D=\{(\alpha,x):\alpha\in I_\kappa,\ x\in X_{s(\alpha)}\}$ each product selector $p$ gives $p(\alpha,x)<s(\alpha)$. For $y\in X_\delta$ put

$$
h_y(p)=H(p)(y),\qquad
U_y=\{A\subseteq D:h_y(\mathbf{1}_A)=1\}.
$$

The characteristic selectors are available because the algebra contains all selectors. On bits, negation is $C(b,1)$, conjunction is $C(\neg b,c)$ and $b=C(0,b)$. Thus $U_y$ is an ultrafilter and

$$
h_y(p)<h_y(q)\iff\{p<q\}\in U_y,\qquad
h_y(p)=h_y(q)\iff\{p=q\}\in U_y.
\tag{2}
$$

For every $0<\xi<\kappa$, the set of rows with $s(\alpha)>\xi$ is large by the condition on $c_\xi$. This excludes successor $\kappa$, where the last row would bound all widths. Monotonicity now excludes any bounded set of rows from the projected ultrafilter. For $0<\beta<\kappa$ and $g:D\to\beta$, change $g$ to 0 on the small set of rows where $s(\alpha)\le\beta$. Compare this selector with $c_\beta$ and then with the constant for its answer. Some fiber of $g$ is large. This proves $\kappa$-completeness, and the row projection proves that $\kappa$ is measurable.

Write $j_y:V\to M_y$ for the transitive ultrapower by $U_y$. Let $a_y=[(\alpha,x)\mapsto\alpha]_{U_y}$ and $\mu_y=j_y(s\upharpoonright I_\kappa)(a_y)$. We have $\kappa\le a_y<j_y(\kappa)$ by the unbounded row projection. Completeness fixes every ordinal below $\kappa$, so the critical point is $\kappa$. By (2) there is an order embedding

$$
e_y:\mu_y\to\delta,\qquad e_y([p]_{U_y})=h_y(p).
\tag{3}
$$

Every ordinal below $\mu_y$ has a selector representative, changing values off a large set. The embeddings $e_y$ fix the ordinals below $\kappa$.

### 3.2 Two consequences of an open interval

**A. The answers form an initial segment collectively.** If any answer is $\eta$ and $0<\xi<\eta$, use the word giving that answer as left child and put a single 1 at $\xi$ in the right child. The selector $J_0(0,p)$ answers $\xi$ there. Also, for the selector $p+1$ defined pointwise in the product,

$$
h_y(p+1)=h_y(p)+1.
\tag{4}
$$

Indeed $J_0(p,p+1)$ is identically 0. Evaluate its image on the interleaving of $y$ with the all-ones word. The two answers are strictly ordered by (2) and there can be no position between them. Thus the union of the answer ranges is an infinite limit ordinal $\lambda$, with $\kappa\le\lambda\le\delta$. We will only need what the maps see on this initial segment. Addition of any fixed finite number is also preserved.

**B. A sibling with frequent 1s transmits the entire selector.** Say a word $v$ has frequent 1s if for each $\xi<\delta$ some $\xi+n$ with $0<n<\omega$ carries a 1. Let $z_i=y$ and let its other child be such a $v$. Put $\pi_i(\alpha,x)=(\alpha,x_i)$. If $J_i$ is available, then

$$
h_z(p\circ\pi_i)=h_y(p)\quad\text{for every }p.
\tag{5}
$$

To prove it take $n>0$ finite with $v(h_y(p)+n)=1$. Apply $J_i$ to the pointwise selectors $p+n-1$ and $p+n+1$, meaning $p+(n-1)$ and $p+(n+1)$. By (4) the target answer is exactly $h_y(p)+n$. On the source the result is either 0 or $(p\circ\pi_i)+n$. By (2) the second alternative holds almost everywhere at $z$. Apply (4) again and cancel the finite tail. The proof chooses $n$ separately for each $p,y,v$. It never postulates successor as an algebra operation.

In particular $(\pi_i)_*U_z=U_y$. There is an elementary transition $k:M_y\to M_z$ sending $[f]$ to $[f\circ\pi_i]$, with

$$
k j_y=j_z,\qquad e_z k\upharpoonright\mu_y=e_y.
$$

### 3.3 Both directions allow common upper bounds

Use a child edge only when its sibling has frequent 1s. Call a path allowed if all its edges have this property. Equations (5) compose along allowed paths. Any $y$ occurs by an allowed edge in $\widehat y=y\bowtie\mathbf{1}$, which itself has frequent 1s. Any two words can therefore be reached by allowed paths from $\widehat y\bowtie\widehat v$.

For a countable list $y_0',y_1',\ldots$ put $\widehat {y_n'}$ on path $1^n0$ of a single word, filling unspecified positions with 1. These paths are prefix-free. Each tail along $1^n$ has frequent 1s because its left child does, so all required paths, including the final steps to $y_n'$, are allowed. This is the point where having both search directions matters.

### 3.4 Checking that different paths agree

**Finite tails already follow from one direction.** For two ordered answers at the same word, adjacency implies the row values are adjacent almost everywhere. Otherwise the successor of the smaller selector would give a strictly intermediate answer by (2) and (4).

Suppose $h_y(p)=\theta$ is a successor above 2, with predecessor $\rho$. Form $z=y\bowtie v$ with 1s exactly at $1,\rho,\theta+1$ in $v$. This time $v$ need not have frequent 1s. Still $(\pi_0)_*U_z=U_y$. For any bit selector $b$, the result of $J_0(0,b+1)$ is positive on the target at $z$ exactly if $h_y(b)=1$. On source rows it tests both the bit in the left child and the right word's bit at 1. The latter is 1 almost everywhere by the same test with $b=1$. This proves the pushforward assertion.

The proof of (5) with $n=1$ works for this particular $p$ because $v(\theta+1)=1$. Thus $h_z(p\circ\pi_0)=\theta$, while $J_0(1,p)$ answers $\rho$ there. Adjacency and pushforward show that $p$ was a successor almost everywhere at $y$. For answers 1 or 2 use the old constants. Conversely a successor almost everywhere has a predecessor selector and (4) applies. Zero is preserved and reflected. Hence an answer and almost all corresponding row values have the same finite tail after a zero or limit base, by iterating the predecessor argument finitely often. Since $2\cdot\rho=\rho$ at zero and at limits, this proves

$$
h_y(d_i\circ p)=d_i(h_y(p)),\qquad d_i(\xi)=2\cdot\xi+i.
$$

For a path $t$ let $x_t$ be the corresponding child and $d_t$ the composite position map back into the parent. By Read and the preceding identity,

$$
h_z\big((\alpha,x)\mapsto x_t(p(\alpha,x))\big)=z_t(h_z(p)).
\tag{6}
$$

If $z_t=z_u$, the row maps $\pi_t,\pi_u$ agree $U_z$-almost everywhere. Otherwise use a selector picking their first bit of disagreement wherever there is one. Equations (2) and (6) give a contradiction. Thus any two allowed paths to the same word induce the same transition, including paths back to the source word. Equality of pushforward measures by itself would have been insufficient.

### 3.5 The limit and its contents

Take the direct limit of the $M_y$ along allowed paths, with maps directed from child to parent. It is well-founded. A countable descending chain of representatives and comparison stages would have a common upper word by §3.3. It is set-like as well. For a fixed representative choose one common stage with each other stage. The predecessors seen there are covered by a set of members of its image, and there are set many stages. One may take least-rank representatives. Collapse to get $j:V\to M$. This formulation uses the usual set-coded ultrapowers and directed systems for embeddings of $V$.

The row coordinate gives a single infinite cardinal $a$ of $M$ with $\kappa\le a<j(\kappa)$ and $\operatorname{crit}(j)=\kappa$. Equations (2) and (5) identify $j(s\upharpoonright I_\kappa)(a)$ in order with precisely the union of the answer ranges, hence with $\lambda$. At stage $y$ the word coordinate $(\alpha,x)\mapsto x$ represents $y\upharpoonright\lambda$ in the limit. To check at a position represented at $v$, go to a common upper word $z$, with allowed paths $t,u$ to $y,v$. Apply (6) at path $t$ to the representative pulled back along $u$. All binary words on $\lambda$ therefore belong to $M$. We obtain

$$
\mathcal P(\lambda)\subseteq M,\qquad
H(p)(y)=j(p)(a)(y\upharpoonright\lambda).
\tag{7}
$$

In particular $\lambda$ is a cardinal in $V$, since $M$ regards it as one and an internal bijection between $\lambda\times\lambda$ and $\lambda$ codes every external binary relation on it. Formula (7) shows that $H$ actually commutes with both unrestricted child operations, even at edges we never used.

### 3.6 Recovering Woodinness

Given $f:\delta\to\delta$ take

$$
s(\alpha)=\sup_{\xi\le\alpha}
 \max\{\alpha,\ |V_{f(\xi)}|,\ |f(\xi)|^+\}.
$$

Inaccessibility keeps this schedule below $\delta$. Since the cutoff $\kappa$ is measurable, infinite cardinals are cofinal below it and $f[\kappa]\subseteq\kappa$. By elementarity of the definition on the restricted domain and $a\ge\kappa$,

$$
M\models |V_{j(f)(\kappa)}|\le j(s\upharpoonright I_\kappa)(a)=\lambda.
$$

Fix an internal injection of this internal rank into $\lambda$. Induct through the rank. At each successor level all external subsets of the preceding, already correct level are coded by subsets of $\lambda$, so (7) puts them in $M$. Limits take unions. This proves $V_{j(f)(\kappa)}\subseteq M$, as required by the function characterization of Woodinness.

## 4. What one direction already forces

Keep just $J_0$ alongside $C,0,1$. Read may also be kept. Assume the schedule satisfies $s(\alpha)>2^\alpha$ throughout. Sections 3.1–3.2 apply.

**Claim.** At the cutoff $\kappa$ there is a fixed normal measure $W$ on $\kappa$ such that for every $\mathcal B\subseteq\mathcal P(\kappa)$ there is an ultrapower $j_z:V\to M_z$ of critical point $\kappa$ with

$$
\mathcal B\in M_z,\qquad
\{A\subseteq\kappa:\kappa\in j_z(A)\}=W.
\tag{8}
$$

The ultrapower is by a $\kappa$-complete ultrafilter on a set of size $\kappa$. It need not be a normal ultrapower.

**Proof.** The selector constantly $\alpha$ on row $\alpha$ has answer at least $\kappa$ at every word, by comparison with every old position and the unbounded row filter. By §3.2 some $y$ has $\kappa$ in its answer range. Fix this $y$. Then $e_y(\kappa)=\kappa$. Let $W$ be the normal measure derived from $j_y$ at $\kappa$.

For any $v$ with frequent 1s, let $z=y\bowtie v$. The transition $k:M_y\to M_z$ fixes $\kappa$, since $e_z(k(\kappa))=e_y(\kappa)=\kappa$ and both maps on ordinals are increasing. Thus $j_z$ derives the same $W$. Both models contain every subset of $\kappa$ by intersecting its image with $\kappa$. Also $k$ fixes each such subset.

In $M_y$ choose an injection $g:\mathcal P(\kappa)\to\mu_y$ into block heads of the form $\omega\cdot\beta$. This is possible because $\mu_y>(2^{a_y})^{M_y}$ and $a_y\ge\kappa$. To encode $\mathcal B$, set

$$
v(e_y(g(A))+1)=\mathbf{1}_{A\in\mathcal B}\quad(A\subseteq\kappa)
$$

and fill all other bits with 1. Distinct prescribed positions are separated by at least $\omega$, so $v$ has frequent 1s. Let $b=[(\alpha,x)\mapsto x_1]_{U_z}$. For a selector $p$ representing $g(A)$ at $y$, the test $J_0(p,p+2)$ succeeds at $z$ exactly when the prescribed bit is 1. On the source it succeeds exactly when the right child's bit at $(p\circ\pi_0)+1$ is 1. Using (2)–(5) and $k(A)=A$,

$$
\mathcal B=\{A\subseteq\kappa:b(k(g)(A)+1)=1\}\in M_z .
$$

Finally $|D|=\kappa$ by strong limitness and the cofinal widths. This proves (8).

**Two consequences.**

1. Take $\mathcal B=W$. The normal measure derived from $j_z$ lies in its own target, so $\kappa$ is $\mu$-measurable. If the one-direction principle holds for all schedules on $\delta$, such cardinals are stationary below $\delta$. For any club, choose the schedule also above the next club member at each row. Closure then puts the measurable cutoff in that club.
2. The two-sorted structure with sorts $\mathcal P(\kappa)$ and $\mathcal P(\mathcal P(\kappa))^{M_y}$ and membership between them is elementary in the corresponding full structure of $V$. To see this, consider all words with $\kappa$ in their range. At any such word, every desired external second-sort witness can be included by the extension just proved. The transition fixes the first sort pointwise, fixes every old second-sort member by extensionality, and is elementary on the internal two-sorted structures. Induction on formulas now works simultaneously at all these words. For an existential assertion true externally, include its witness in one extension, use induction there, then pull back the existential assertion by elementarity. The other direction uses the internal witness immediately.

This distinguishes one-direction searches from simply retaining the even-child operator in the previous note. The present proof uses a family of extensions of one chosen word. There is no argument here that extensions coding unrelated families can all be brought to a common stage.

## 5. Two finite versions

The infinite proof uses arbitrary probes on a full cube. The following two ways to keep the searches finite have different meanings.

* **Repeated searches on the same two words** (§§6–7). A search result in the left word becomes a permissible endpoint for the right word and vice versa. This permits repeated returns to the same input.
* **Actual selector composition** (§8). Evaluating an endpoint on a child calls its own subterms on grandchildren. With finite periodic blocks these paths eventually stop changing the word.

The first experiment measures how much an arbitrarily branching family of searches can see. The second asks whether all equations between the generated selectors transfer to a larger cube. The difference is important even at block size two.

## 6. When both endpoints have to be actual answers

Take columns $L,R$ of bits on $1,\ldots,n$, $n\ge1$. At depth 1 mark on each side the first occurrence of each bit present on that side. Through depth $t+1$ keep all marks, and in each column mark the first occurrence of either requested bit strictly between **any two** earlier marks on the other side. A failed search makes no mark. Marking both requested bits means running both tests separately. The visible positions are the union of the two sets of marks.

For example at depth 2 on $L=0010$, $R=0001$, left positions 1 and 3 and right positions 1 and 4 have already been marked. Searching strictly between the two right marks finds left position 2. All four positions are visible.

The natural finite transfer question asks for how many positions we must keep to reproduce **all** searches, including failures, all comparisons of the answers, and the bits of both columns at those answers. At any fixed depth one may delete all invisible positions, or any subset thereof. Induct on search depth. Old endpoints survive, a first hit survives, and removing other positions cannot create an earlier hit. Conversely the distinct visible positions must stay distinct under any such reproduction.

**The exact maximum through depth $k\ge1$ is $\min(n,k+2)$.** In particular the least universal compression size is $k+2$.

**Proof.** No new mark can lie above the largest original mark. Truncate there, call the new length $m$, and swap sides if necessary so that $m$ is an original right mark. For $m>1$ the right column is constant up to $m-1$, with its other bit at $m$. The case $m=1$ is immediate.

Through each depth $t$ the right marks are a prefix $[1,r_t]$ below $m$ together with $m$. The left marks are a prefix $[1,l_t]$ and at most one further point. We can choose $r_t,l_t\le t$, allowing the extra left point to be adjacent to its prefix. This is true initially. From the right prefix and $m$, searching on the left reaches the prefix through $\min(m-1,r_t+1)$, and at most the next change of bit after that prefix. Indeed the first position after each lower endpoint is available when below $m$, and among hits beyond the prefix only the first occurrence of the other bit can occur. The two original first hits are already accounted for, except possibly the original hit at $m$, which can occur only if the whole earlier column is constant. Earlier searches remain available since the sets are increasing. Conversely every new right hit below $m$ is the immediate successor of a left mark that has a larger left mark strictly beyond that successor. The possible such successors, with position 1, form a prefix through at most $l_t+1$. The extra left point is the largest left mark, so it cannot be the lower endpoint. This proves the invariant. The union is contained in $[1,t]$ plus at most two points.

For sharpness at $n=k+2$, take $L=0^k10$, $R=0^{k+1}1$. The original late marks are $k+1,k+2$. Both prefixes grow through $k$. Appending positions preserves the successful searches. For $3\le n<k+2$ use the example at depth $n-2$, and for $n\le2$ use distinct initial bits when necessary. $\square$

## 7. When outer endpoints remain available

Now allow 0 and $n+1$ as endpoints on either side forever. They do not count as visible. Allow $p$ possible letters on the left and $q$ on the right, $p,q\ge1$. Actual interior endpoints may still be used. A right endpoint can reject a candidate but cannot change which position would be the first hit after the left endpoint. Thus the accessible positions are exactly those reached by sequences of at most $k$ instructions, starting on either side, alternating sides, and going to the next requested letter. This also handles adaptive searches and all intermediate comparisons, since all instruction sequences are considered together.

This is a constrained version of a forward ranker on words. The constraint on the next instruction matters. Below is an exact bound rather than merely the number of instruction sequences.

### 7.1 Answer

Set $T(i,j,h)=0$ for $h\le0$. For $i,j\ge1$ and $h>0$ put

$$
T(i,j,h)=1+\sum_{s=1}^j T(s,i,h-1)
=\sum_{r=0}^{h-1}
\binom{i-1+\lfloor r/2\rfloor}{\lfloor r/2\rfloor}
\binom{j-1+\lceil r/2\rceil}{\lceil r/2\rceil}.
\tag{9}
$$

The closed form follows by the hockey-stick identity. Define $T(i,0,h)=1$ when $h>0$.

**Theorem.** The maximum number of visible positions on arbitrarily long words is

$$
M_{p,q}(k)=p+q-1+
\sum_{i=1}^p\sum_{j=1}^q
\max\{T(i,j,k-1),T(j,i,k-1)\}.
\tag{10}
$$

At length $n$ the answer is $\min(n,M_{p,q}(k))$. For fixed alphabet sizes its order of growth is $k^{p+q-1}$. For binary columns it is $k^3/12+O(k^2)$.

| Depth | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Actual endpoints after the first step, binary | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| Outer endpoints always allowed, binary | 3 | 7 | 14 | 23 | 36 | 52 | 73 | 98 | 129 | 165 |

At depth two the pairs $00,00,10,00,01,00,10$ reach all seven positions. The first hits are 1, 3 and 5. Searching after 1 finds 2, searching on the right after 3 finds 4, and searching on the left after 5 finds both 6 and 7 in separate tests.

### 7.2 Scanning a pair of words

Maintain one integer height for each letter of each side. Initially all heights equal $k$. If the next pair has heights $a,b$ for its left and right letters, the position is visible iff $\max(a,b)>0$. To update, set those two entries to zero. Then raise all left entries to at least $b-1$ and all right entries to at least $a-1$, using the original $a,b$.

To see this, a letter's positive height $h$ means the cheapest alternating search ending at its next occurrence would take $k+1-h$ steps. The predecessor can be the start until that letter first occurs. Thereafter it must be an opposite-side hit at or since the last occurrence of that letter. Reading the occurrence uses up the old possibilities for its letter. A fresh hit makes all opposite letters available at one step greater cost. This proves the update, with heights clipped at zero. An invisible position leaves all entries unchanged.

### 7.3 Upper bound by a decreasing integer

Sort the two height lists in nondecreasing order $X_1,\ldots,X_p$ and $Y_1,\ldots,Y_q$. Write $b_0$ for the number of positive entries across both sides, less 1 if every entry is positive. Use

$$
P=b_0+\sum_{t=1}^p\sum_{s=1}^q
 \max\{T(s,t,X_t-1),T(t,s,Y_s-1)\}.
\tag{11}
$$

This starts at (10). We prove each visible position decreases it by at least one.

By symmetry let $a\ge b$. If $a=1$, all selected positive entries disappear, the sum cannot increase and $b_0$ drops by at least one. Suppose $a\ge2$. Let $i$ be the **first** index at height $a$ on the left. If $b<a$, let $j$ be the number of right entries strictly below $a$. If $b=a$, let $j$ be the first right index of height $a$. These indices are positive. After updating and sorting, only the first $i$ left entries and first $j$ right entries can change. The latter now all equal $a-1$. The former are the sorted list

$$
b' ,\ \max(b',X_1),\ldots,\max(b',X_{i-1}),
\qquad b'=\max(0,b-1).
$$

Outside the resulting rectangle the summands cannot increase. Indeed a height at least $a$ dominates every height at most $a-1$ in (11) in either orientation, by $T(u,v,h)\ge 1+T(v,u,h-1)$ for $h>0$.

Inside the rectangle fix a column $s\le j$. After the step, taking the right term throughout this column would cost $\sum_{t=1}^i T(t,s,a-2)$. The old entry at $(i,s)$ alone is at least $1$ plus this whole sum by (9). We have saved one per column. The only possible excess over the new right term comes from a new left height exactly $a-1$. Put $h=a-2$. The excess at $t$ is at most

$$
D_{ts}=\max(0,T(s,t,h)-T(t,s,h)).
$$

Here $D_{1s}=0$ by the binomial formula. For $t\ge2$ and $h>0$,

$$
T(s,t,h)-T(s,t-1,h)=T(t,s,h-1)\le T(t,s,h)-1.
$$

So a positive excess is at most $T(s,t-1,h)-1$. For $h=0$ all excesses vanish.

* If $b<a$, every excess at $t\ge2$ requires the old $X_{t-1}=a-1$. Pay it from the old entry $(t-1,s)$. If $b\ge2$, in the column where the selected right height was $b$, each of the first $i-1$ entries saves at least one after this payment. An entry with no excess to pay was already at least one there.
* If $b=a$, the old entry $(t,j)$ for each $t<i$ is at least $1+\sum_{s=1}^j T(s,t,h)$. These entries pay all excesses one row further down, saving another $i-1$ in total.

Thus the sum saves at least $j$ if $b\le1$, and $i+j-1$ if $b\ge2$. When $b=0$ the left loses a positive entry and at most $j$ new right entries become positive. When $b=1$ at most $j-1$ do, and loss of the all-positive correction can cost one. When $b\ge2$ at most $i+j-2$ entries were zero and all are now positive. In each case $b_0$ increases by strictly less than the saving. This proves the descent.

### 7.4 Construction attaining the bound

Use the same first pair $k$ times. Its two heights fall together to zero, leaving one blank slot on each side. Number slots from 1 on each side. Process the remaining initial letters in order of increasing slot number across the sides, breaking ties arbitrarily.

When a letter of height $h$ is used against an opposite blank, it becomes blank. Suppose there are now $i$ available slots on its side including that letter, and $j$ blanks on the opposite side just before the step. The latter are now of height $h-1$ if $h>1$. Process those $j$ fresh letters in order, recursively, against blanks. At the $s$-th such letter the parameters are $(s,i,h-1)$. Higher or equal pending heights are unaffected by these smaller updates. A call returns all its available slots blank and uses exactly $T(i,j,h)$ positions, proving (9) operationally.

Each initial letter after the first pair contributes 1 plus an entry for each already processed opposite letter. Each pair of slot numbers $(t,s)$ thus contributes once, with the first pair contributing $k-1=T(1,1,k-1)$ beyond its initial 1. When $t\ge s$ the value contributed by the later left slot is $T(s,t,k-1)$, which is the larger of the two terms in (10). In (9) the even summands agree on swapping the parameters and the odd summands favor the larger second parameter. The other case is symmetric. This proves equality. Prefixes give shorter lengths and arbitrary padding gives longer ones since all successful forward searches remain valid.

## 8. Composing the actual operations on finite words

Let $B=2^d$ with $d\ge1$. A word of $n$ blocks has positions $0,\ldots,nB-1$, written $(b,t)$ in lexicographic order. Its children use

$$
x_i(b,t)=x(b,(2t+i)\bmod B).
$$

The operations $C,R,J_i$ and the constants $0,1$ are as in §1. Include one more distinguished selector $F$, the first 1 anywhere, with default 0. Form all terms using these generators and operations, with **no bound** on nesting. For $1\le a<c$ ask whether sending every term on $a$ blocks to the same term on $c$ blocks defines a homomorphism. Equivalently, does every equality of terms on $a$ blocks hold on $c$ blocks?

### 8.1 A uniform bound

**Theorem.** Every $a\ge4B(d+1)$ works for all $c>a$. At $B=2$ the exact threshold is three blocks.

After $d$ descents the word is constant within each block. At such a word both children are itself and the only possible term values are $0,1,F$. No 1 lies strictly between any two of these, so every interval search returns 0. For a higher node $w$, recursively collect a set $S(w)$ consisting of $0,1,F(w)$ and the outcomes of every $J_i$ search with endpoints in $S(w_i)$ and the other child as the word searched. This contains every term value by induction. In each direction each lower endpoint gives at most one nonzero result and a maximal endpoint gives none. Writing $s_i=|S(w_i)|$ gives

$$
|S(w)|\le 3+(s_0-1)+(s_1-1)=1+s_0+s_1.
$$

Thus the bound at height $h$ above the leaves is $4\cdot 2^h-1$. Summing over the entire tree gives fewer than $4B(d+1)$ positions, counted with repetitions.

Keep every block containing a collected position anywhere in this tree, and freely add original blocks until there are $a$. Block 0 survives. The same increasing inclusion of positions is used at every node, commutes with taking children and fixes positions 0 and 1. First hits survive. Each successful interval search retains its first hit, while a failed search still fails after deletion. Comparisons and reads are preserved. Induction on terms therefore carries any counterexample to equality on $c$ blocks to one on $a$ blocks.

At $B=2$ each child is constant within blocks. If both columns have a positive first hit block, keep those two blocks and block 0. Indeed the only positive upper endpoint above 1 from a child is its first hit at the start of a block. The only smaller choices are 0 and 1. When one column starts with a hit in block 0, that column supplies no upper endpoint above 1. Besides block 0 and the other column's first hit block, one can now need the first later hit block of the column that started at zero, for a search with lower endpoint 1. Missing columns cause no extra requirements. These cases give at most three blocks.

For the lower bound $C(1,J_1(0,F))$ is identically zero on at most two blocks, since the upper endpoint is at most 2. On the three blocks $(00,10,01)$ it is 1. The right child's first hit is at 4 and the search on the left succeeds at 2. The same example and three-block bound apply if both old child operations $p\mapsto(x\mapsto p(x_i))$ are included.

For general $B$, also including both old child operations makes it enough to add the two child sets to $S(w)$. The recurrence is then bounded by $1+2(s_0+s_1)$, giving $(10\cdot4^h-1)/3$ at height $h$. Now the root contains every collected position from every node, so $4B^2$ blocks suffice for this richer signature.

### 8.2 What changes with a last hit

Add the selector $G$ for the last 1, again with default 0. Now **no** $a<c$ works. On the all-ones word of length $L=cB$ both children are itself. Use $t_0=0$ and $t_{r+1}=J_0(t_r,G)$. Then

$$
t_0<t_1<\cdots<t_{L-2}<G
$$

holds there, including the case $L=2$ with just $t_0<G$. A conjunction of consecutive comparisons is expressible by $C$ on bits. This term cannot equal 1 anywhere on fewer than $L$ positions. Its equality to 0 fails to transfer. The same observation applies if one adds the last position as a constant. Naming a far endpoint gives an ordinary counter on a constant word.

### 8.3 What the two no-go results cover

The preceding tests concern the subalgebra generated by specified searches. For full finite algebras without $F,G$ or coverage, taking the initial $a$ blocks,

$$
H(p)(y)=p(y\upharpoonright aB),
$$

preserves $0,1,C,R,J_0,J_1$ and both old child operations. In a product one may simply select an adequate row first. The map need not send the first-hit selector to the first-hit selector. Conversely, copying the infinite cutoff condition literally to a finite cutoff $r\ge2$ with all row widths strictly below $r$ would make the required old position $c_{r-1}$ identically zero in the source. This explains why the choice of which selectors and which anchors must move matters.

## 9. An exact separation for an extra list of arbitrary selectors

Here the responder chooses the images of the extra selectors freely. This changes the question in §8.2, where a named last-hit selector had to go to the corresponding last-hit selector.

**Game.** Fix $B=2^d\ge2$, $a<c$, and $q\ge1$. Start with $F$ going to $F$. The challenger names $q$ arbitrary selectors on $a$ blocks, all at once. The responder chooses $q$ selectors on $c$ blocks. The responder wins if every equation of terms in the named selectors on the source still holds on the target. Equivalently this correspondence must define a homomorphism on the generated subalgebra. There are no unrestricted child operations. Include $C,R,0,1$ and the specified interval operations. There is no limit on term depth.

| Interval operations | Result |
|---|---|
| Both $J_0,J_1$ | The challenger wins for every $a<c$, already with $q=1$. |
| Just $J_0$ | For every $B,q$ there is a positive gap $p$ such that for all sufficiently large $a$ the responder wins with $c=a+p$. At $B=2$ one can take $p=1$. |

### 9.1 Two directions defeat any enlargement

Name just the constant selector $P=N-1$ where $N=aB$. The responder can send this to **any function** $Q$ whatever. The following implication holds on the source, and is an equation since positivity and Boolean operations are expressible by $C$.

$$
J_1(0,F)>0\quad\Longrightarrow\quad J_0(0,P)>0 .
\tag{12}
$$

Indeed a successful left search means that the first right 1 is strictly above 1. It is strictly below $N-1$ because within every block a child's second half repeats its first. Thus that right 1 is found in the reverse direction.

Take the target parent whose even bits are all 1 and whose odd bits are 1 exactly in the final block. Its left child is $\mathbf{1}$ and the first right hit is at $(c-1)B\ge N$. The antecedent holds, so (12) forces

$$
Q(\mathbf{1})>(c-1)B\ge N.
$$

Now evaluate at the all-ones word itself. Put $t_0=0$, $t_{r+1}=J_0(t_r,P)$. With $Q$ substituted, $t_r(\mathbf{1})=r$ through $r=N-1$. The Boolean term expressing

$$
t_0<t_1<\cdots<t_{N-1}<P
$$

is therefore 1 on this target word. It is identically 0 on the source because it would require $N+1$ distinct positions. This contradicts transfer. There is no requirement that the responder's image of $P$ be constant. The proof does not use Read.

In fact even **one Boolean test in the reverse direction**, namely the success of $J_1(0,F)$ as an additional prescribed bit selector, suffices for this obstruction with $J_0$. All the iterated searches go in the same direction. The reverse test is used only to force the upper endpoint high on a particular input.

### 9.2 A direct construction for two-bit blocks in one direction

Write $s=q+3$. Take $a\ge(s+1)^2$ and $c=a+1$. A left child is diagonal, meaning constant within every block. All parents sharing one left child $y$ form a component, including $y$ itself.

If $y$ has a 1 in the first $a$ blocks, use truncation to the first $a$ blocks on this component. Every parent then has its first hit in the retained part. Truncation respects $F$, the left child and both endpoints of every search, so all replies are obtained by evaluating the source selectors on truncated words.

Otherwise the leading $a$ blocks of $y$ are zero. Delete one of them to get the source diagonal $x$. At $x$, every term value belongs to the set $S$ of $0,1,F(x)$ and the $q$ announced values. Indeed the only possible 1s are in the last two positions. Only the first of these can be strictly below an upper endpoint, and it is already $F(x)$. In particular $|S|\le s$.

Among the first $a-1$ blocks of $x$ there is a run of at least $s$ blocks containing no member of $S$, by the bound on $a$. Inserting an extra zero block in this run, including at either boundary, gives the same map on $S$ for at least $s+1$ possible insertion blocks. Use that common map to transfer all the announced values at $x$ to $y$. It preserves all diagonal evaluations since the extra block has no 1.

For a parent $w$ with left child $y$, protect its first hit and every first hit in its right child strictly between two transferred values of $S$. There are at most $1+(|S|-1)\le s$ protected positions, since a fixed lower endpoint contributes at most one hit and the largest contributes none. Delete any one of the $s+1$ available blocks avoiding these positions. The resulting source parent has left child $x$. Transport its announced answers by the inclusion of surviving positions. This preserves $F$, every possible $J_0$ result from the child, and every read and comparison at the parent. The answer on the diagonal is consistent with the previously fixed reply there.

Different parents may need different deletions. They agree on all the positions used at their common child. This is why the construction can respond to an arbitrary list in one batch.

### 9.3 All block sizes in one direction

The following proof gives a primitive recursive bound on a pair of widths for every $B,q$. It uses the finite game for monadic second-order logic on linear orders. Here is the needed elementary fact.

**Finite orders lemma.** For every $r$ there are $1\le n<m$ such that a responder can match $r$ successive moves between the orders of $n$ and $m$ blocks. At each move the challenger chooses a point or an arbitrary subset on either side and the responder chooses one of the same kind on the other. All orders and equalities between chosen points and all incidences with chosen subsets must agree. Indeed, with at most $r$ labels the number of atomic records is bounded by $K=2^{10(r+1)^2}$, including label kinds. Recursively record the present type and the sets of preceding types of one-point and one-subset extensions. Bounds $N_0=K$, $N_{j+1}=N_j2^{2N_j}$ suffice for tuples with at most $r-j$ labels. Equal types allow matching moves by construction. Among the first $N_r+1$ nonempty orders two have equal type. An extra unused move lets one test an arbitrary unmarked block for a violation of a prescribed relation involving the previously marked data.

Put

$$
D=(d+1)(q+3),\qquad r=(d+1)(B+D)+1.
$$

Take $n<m$ from the lemma for $r$ and $p=m-n$. For **any** $a\ge m$ let $c=a+p$. Split the source into $n$ initial blocks and a tail, and the target into $m$ initial blocks and a tail of the very same length. Tail positions correspond by their offsets in the tails. In the initial segments we will match selected block indices, leaving offsets within a block unchanged.

The left-child map iterated $d$ times repeats column 0 throughout each block. It partitions the target words into components with one diagonal word at the root, each other word having a unique route to the root. The fixed words are precisely diagonal, since iterating to depth $d$ repeats column 0. If this column has a 1 among the first $m$ blocks, use simple truncation at $a$ throughout its component. Every word in the component has a 1 there, so the reply respects $F$ and all operations used.

In any remaining component the diagonal word is zero throughout the initial segment. Match words from that root outward, using a fresh continuation of the same finite-orders strategy for each branch. At each new target word $w$ proceed as follows.

1. Specify its $B$ bit columns on the initial segment by $B$ subset moves from target to source. Copy the entire tail literally. This gives a source word $v$. At the root it is diagonal with zero initial segment. Elsewhere its left child is precisely the source word already assigned to $w_0$. A violation of any of these column identities could be witnessed by one more point move.
2. Form the set of all source term values at $v$ using the given $q$ selectors. For each distinct value in the initial segment mark its block by a source-to-target point move. There are at most $D$ such values, as shown below. This gives an order-preserving correspondence on those values and on all tail values. Set the replies at $w$ to the corresponding positions of the announced selectors at $v$.
3. Continue separately at all words whose left child is $w$, omitting the self-loop at the root. A route has at most $d+1$ words, so there is always one spare move.

To check the count, at the diagonal root all interval searches are in the same word and cannot hit in the zero initial segment. There are at most $q+3$ initial values. At a later word every new positive interval hit in the initial segment needs a lower endpoint in the child's initial segment. Each such endpoint yields at most one positive hit regardless of the upper endpoint. Hence each level adds at most $q+3$, proving the bound $D$. The tail may supply arbitrarily many term values. Those match directly.

Finally, induct on terms. Positions 0 and 1 are fixed, since the first block is marked and any earlier block could be detected by the spare move. Bits of each word and its right child agree at matched positions. Order and equality hold also between positions marked at different levels on the same route. First hits, including interval hits, are preserved. A change to an earlier hit or a new hit in an empty interval could be witnessed in the initial segment by one more block with a specified offset, and in the identical tails directly. Successes in the source have their result marked or in the tail. This also proves the first-hit claim when position 0 is a possible hit as well as the default. Thus every target evaluation matches one source evaluation, as needed for all equations.

The same argument works with only $J_1$, using the last column for the repeated right child. By exchanging the roles of the two searches in §9.1 one also gets the corresponding single reverse test. The distinction here concerns maps on generated subalgebras. The upper proof allows every fixed **simultaneous** list. Its choice of the marked positions can depend on that list, so it leaves the adaptive game open.

## 10. Assessment and next test

The finite result I would keep is §9. In the two-direction game a single reverse test can force an endpoint on a different input. The long chain is then produced on the constant word. That last step is a finite counting contradiction. In the infinite proof the additional direction supplies a very different capability, the ability to compare answers chosen at independently specified words, at a common word, with coherence under several paths. The one-direction proof gives substantial capture at separate extensions of a fixed word. It does not give a common extension of two such extensions.

**Next finite question.** Keep only $J_0$ and $F$ with $B=2$. The challenger names $P$ and receives a reply $P'$. They may now choose $Q$ after seeing $P'$, with $P'$ irrevocable. Are there arbitrarily large $a$ admitting any $c>a$ for which the responder always wins? The benchmark is already explicit. If $P,Q$ are named together, §9.2 gives $a\ge36,\ c=a+1$. Once $P'$ is fixed, the deletion used at a parent may depend on the bits of its right child, whereas the next reply at the common left child has to work for every one of those parents. A proof of failure must rule out arbitrary responses, not just the particular deletions in §9.2. The earlier finite-type proof for arbitrary rounds without interval searches cannot be applied verbatim because a single parameter now generates chains of unbounded length on diagonal words.

**Next infinite question.** Can the one-direction maps of §4 be chosen or compared so that two extensions coding different families admit further elementary maps into a common model, commuting on the original stage and preserving the answer order? The common normal measure in (8) is a necessary piece of that comparison. A pairwise comparison alone would still leave the coherence and well-foundedness issues in §3.

Neither question assumes that this particular finite game should have large-cardinal strength. A first test for future candidates is whether they can retain compatibility of independent choices while excluding the elementary obstruction (12).

### Computation

Run `python3 check-woodin-intervals.py` with assertions enabled. The script uses the Python standard library. It tests finite examples only.

| Check | Scope |
|---|---|
| Integer potential and independent longest-path recursion | 246,960 transitions between sorted states with at most four letters per side and heights at most five. The longest paths matched (10) at all 80 initial states tested. |
| Literal interval searches | All 87,376 pairs of a nonempty binary two-column word of length at most seven and a depth from 1 through 4. Also 120 constructions with the recursive witness. |
| Periodic composition | 500 seeded compressions for $B=2,4,8,16,32$. All 21,760 words at $B=2$ on four through seven blocks compressed to three. |
| Two directions and one challenge | Both source identities on 223,076 words for $B=2,4,8$ through 16 positions and every possible value of $Q(\mathbf{1})$ in 3,384 target cases. |
| One direction and a simultaneous list | 1,800 seeded parent examples for the flexible deletion in §9.2, with list lengths from 1 to 20. The general finite-orders proof is mathematical. |

### Background and provenance

* [D. A. Martin, *Determinacy of Infinitely Long Games*, §§6.2–6.3, especially Theorem 6.3.1](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=351). The function and predicate characterizations of Woodinness used here.
* [J. Bagaria and P. Lücke, *Patterns of structural reflection in the large-cardinal hierarchy*, Theorem 1.28 and §7](https://arxiv.org/pdf/2210.07120). Product reflection for families of structures and Woodinness.
* [T. M. Wilson, *The large cardinal strength of Weak Vopěnka's Principle*, Lemma 2.6 and §3](https://arxiv.org/pdf/1907.00284). An earlier reconstruction of elementary embeddings from homomorphisms.
* [G. Goldberg, *The Ultrapower Axiom*, Definition 5.3.1](https://math.berkeley.edu/~goldberg/Papers/UABook.pdf#page=127). The definition of $\mu$-measurability used in §4.
* [M. E. Habič and R. Honzík, *Capturing sets of ordinals by normal ultrapowers*](https://arxiv.org/abs/1902.10638). Their local capturing property requires ultrapowers by normal measures. In (8) the normal measure derived from the different embeddings stays fixed, but the ultrafilters used to form the ultrapowers may be nonnormal. The calibration of their property does not automatically apply here.
* [P. Weis and N. Immerman, *Structure Theorem and Strict Alternation Hierarchy for FO² on Words*, §3](https://people.cs.umass.edu/~immerman/pub/FO2_on_words_full.pdf#page=2), and [L. Fleischer and M. Kufleitner, *Testing Simon's congruence*](https://arxiv.org/abs/1804.10459). The relevant background to §7 is the next-letter instruction and the shortest such instruction sequence reaching a given position. In (10) the sides alternate and either side can start.

These references support the background concepts. The selector signatures, their proposed implications, the extremal formulas and the game arguments are deductions in this draft. I have not established priority. Points most worth checking are the comparison of paths in §3.4, the fixed measure and the external coding in §4, the rectangle estimate in §7.3, and the use of different continuations at a shared child in §9.3.
