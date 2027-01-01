> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/extender-completions.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Completing the copying table and reading its histories

Strong cardinals · Research note · 26 December 2026

[Program](../../program/questions-by-cardinal/README.md#strong) · [Earlier copying calculation](extender-copying.md) · [Earlier word traces](strong-word-traces.md)

**The open depth-three case has a positive answer.** There is a 36-element completion with two generators and critical levels of width two. Width two is optimal. A 51-element completion also carries coherent restrictions to shorter extenders. The construction works at depth three for arbitrarily many generators by an elementary finite argument.

**The shared extender supplies a different invariant.** One predicate, “is a cardinal,” witnesses the first disagreement of any two histories, uniformly over every old relation. An initial segment fine enough to distinguish $2$ and $21$ already sees infinitely many histories. A sparse finite set of probes works instead. It records exactly the visited nodes of a finite tree and admits an elementary multiplication.

**The decisive distinction is between concatenating histories and copying codes.** The single bit for a visit to $21$ forces infinitely many states as soon as every defined copy must be respected. No distributive law or identity is needed for this obstruction. Section 8 classifies all the single-node tests. Section 9 shows that requiring total extenders permits finite tracking of $21$ until one imposes left distributivity. Then the missing products are forced back.

These results rule out two shortcuts to the intended large-cardinal calibration. All-depth completion already implies the classical Laver period assertion by the one-letter case. At depth three the construction below needs no large cardinal. The passage from the actual embeddings to the finite word table includes a discretionary cutoff.

## 1. The problem

Let $P(h,d)$ have the nonempty words of length at most $d$ on $1,\ldots,h$, and $e$. The distinguished element obeys $e*z=z$ and $z*e=e$. For words $x=ua$ and $y=vb$ with final letters $a,b$, scan $v$ for $u$ in order. Skip a smaller letter, match an equal one, and leave the product blank on meeting a larger one.

* If all of $u$ matches, insert $a$ into $y$ just after the last match, at the front for empty $u$. Replace an overlength result by $e$.
* If $v$ runs out first, return $y$ when $b$ is strictly smaller than the next required letter. Otherwise leave the cell blank.

For example $21*1=1$, while $21*2$ is blank. At depth three $21*211=e$. The symbols are words, so $1^s$ means $s$ copies of the letter $1$.

A completion is a finite total algebra in which the labels are distinct, all specified cells hold, $e$ has the above laws on the whole algebra, and
$$
p*(q*z)=(p*q)*(p*z).
$$
Extra elements are allowed. Write $L_p(z)=p*z$. The comparison on critical levels is
$$
p\preceq q\quad\Longleftrightarrow\quad L_p^m(q)=e\text{ for some }m\ge1.
$$
This is transitive. If $L_p^m(q)=e$, apply the endomorphism $L_p^m$ to $L_q^k(z)=e$ to get $L_p^m(z)=e$. In our witnesses every element satisfies $L_p^3(p)=e$, giving reflexivity. Identify elements comparable both ways when computing width.

For the motivating interpretation take nested extenders $E_i$ from a single strongness embedding, as in §5. The word $ua$ names $j_u(E_a)$ in the target $M_u$. The earlier copying calculation gives the scan without the depth bound by applying this code to a second code when the latter belongs to $M_u$. It also explains how a suitable finite Mitchell chain of measures gives the same scan. We seek additional structure specific to shared restrictions.

### A width lower bound at every depth

For $i<j$ and $2\le t<s\le d$, the two words
$$
U=i^s,\qquad V=j^t
$$
are incomparable. The scan gives $V*i=i$, hence $V*U=U$ by distributivity. In the other direction the endomorphism $f=L_i^{d-s+1}$ sends $U$ to $e$ and $V$ to a proper word. If $L_U^m(V)=e$, applying $f$ gives $f(V)=e$, a contradiction.

Thus $1^d,2^{d-1},\ldots$ down to exponent two, stopping when letters run out, give an antichain of size $\min(h,d-1)$ for $d\ge2$. Already $111$ and $22$ force width two.

## 2. A construction for all $P(h,3)$

Use a finite left-distributive algebra with the two laws for $e$. Let $[w]$ denote the right-nested product on assigned values $g_i$, so $[iw]=g_i*[w]$ for nonempty $w$, and $[i]=g_i$.

**Reduction.** To respect the partial table, temporarily allowing identifications, it suffices that every word of length $d+1$ evaluates to $e$ and
$$
[iw]*g_k=g_k\qquad(k<i,\quad 1\le |w|<d).
$$
Indeed a single letter on the left prepends itself. For a longer left word starting with $i$, a common initial $i$ on two nonsingleton words strips off by distributivity, then is restored by $L_{g_i}$. A smaller initial letter on the right is fixed by the displayed condition and therefore passes through by distributivity. On a singleton right input this is the whole required answer. The other cases are blank. This induction also respects overflow since $L_p(e)=e$.

### Two finite factors

The first factor $S$ uses hexadecimal labels with $0=e$. Each string is one row, in order from $0$ to $\mathrm F$, with the columns in that same order.

```
0123456789ABCDEF
0023456799097209
0035703577075307
0045904599095409
0050505055050505
0167906789097618
0070707077070707
0090909099090909
0010101011010101
0000000000000000
0123456789097218
00A0A0A0AA0A0A0A
00BA90BA9909AB09
0A357035C70753AC
00D3456799097D09
00E0E0E0EE0E0E0E
```

The second factor $A$ is the 14-element subalgebra of the classical $A_5$ generated by $29,3,31$, in decimal with last element coded $0$. To reproduce $A_n$ with $m=2^n$, set $T[0,j]=j$, $T[i,0]=0$, and, for $i=m-1$ down to $1$, put $T[i,1]=(i+1)\bmod m$ and $T[i,j+1]=T[T[i,j],T[i,1]]$ for $1\le j<m-1$. The subalgebra is
$$
\{0,3,12,15,16,19,20,23,24,27,28,29,30,31\}.
$$

Here is one way to construct $S$. Start with the ten-element subalgebra $Q$ of $A_3^2$ generated by $(1,5),(7,3)$, numbering its elements in increasing lexicographic order with $0$ coding the last Laver element in each component. Suppose $B$ contains $Q$ with a retraction $\pi:B\to Q$ and each row except the distinguished identity row factors through $\pi$. Adjoin one point $t$ over $p\in Q$ using a homomorphism $f:Q\to B$ with $\pi f=L_p^Q$ and $f(e)=e$. Extend $\pi(t)=p$ and set
$$
t*b=f(\pi b),\qquad s*t=s*p\ (s\in B\setminus\{e\}),\qquad e*t=t.
$$
The first rule includes $b=t$. The retraction remains a homomorphism. Each proper old row is its restriction to $Q$ composed with the extended $\pi$, and the new row is $f\pi$. Thus every row is an endomorphism. Starting with $Q$, adjoin $\mathrm A,\ldots,\mathrm F$ over $0,9,7,2,1,8$ respectively. The first ten entries of each new row give its $f$. The checker verifies these six maps and separately checks all $16^3$ instances of distributivity. This approach is related to [Van Name's discussion of extensions and subdirect products](https://mathoverflow.net/questions/411868/motivation-for-lavers-use-of-large-cardinals-to-show-finite-combinatorial-prope/411915).

### Why two factors suffice per pair of letters

For each $i<j$ take a copy of $S\times A$. Encode letters $i,j$ and all others by the three columns below.

| Factor | $i$ | $j$ | Other |
|---|---|---|---|
| $S$ | $\mathrm D$ | $\mathrm F$ | $9$ |
| $A$ | $29$ | $3$ | $31$ |

In order $i,j,\text{other}$ on each axis, the values $[ab]$ and $[abc]$ have the following matrices. The triple is independent of $c$ in both factors.
$$
\begin{aligned}
S_2&=\begin{pmatrix}3&\mathrm C&7\\\mathrm E&\mathrm E&\mathrm E\\0&0&0\end{pmatrix},&
S_3&=\begin{pmatrix}5&\mathrm A&0\\0&0&0\\0&0&0\end{pmatrix},\\
A_2&=\begin{pmatrix}30&30&30\\20&12&28\\0&0&0\end{pmatrix},&
A_3'&=\begin{pmatrix}0&0&0\\24&16&0\\0&0&0\end{pmatrix}.
\end{aligned}
$$
In both factors any generator sends every triple value to zero. The pair and triple values starting with $i$ fix the other-letter value. Those starting with $j$ fix both the $i$ and other-letter values. Starting with any other letter gives zero in both pair and triple matrices, which acts identically. This proves the reduction's hypotheses whatever the order of the remaining letters.

Take the product over all pairs. In a coordinate containing the first letter, proper outputs of lengths one and two are distinguished by $S$, and those two sets of values are disjoint from the triple values. Different first letters at lengths one or two are separated in their common coordinate. For triples, take a coordinate containing the first two letters of one triple, adjoining any different index if they coincide. The four possible ordered prefixes give the four distinct nonzero pairs $(5,0),(\mathrm A,0),(0,24),(0,16)$. No other prefix gives any of these values in that coordinate. This distinguishes all triple prefixes and separates every triple from $e$.

It remains to remember the final letter. Replace a nonidentity product value $p$ by tagged values $(p,a)$ and put
$$
(p,a)*(q,b)=
\begin{cases}
(p*q,b)&p*q\ne e,\\
e&p*q=e.
\end{cases}
$$
Extend the laws for $e$ and give $g_i$ tag $i$. Both sides of distributivity have the same projection. If it is proper both inherit the rightmost tag. Every proper scan output keeps the final letter of its right input. This proves the construction, with at most
$$
1+h\big(224^{\binom h2}-1\big)
$$
elements for $h\ge2$. For $h=1$ restrict the two-letter example. This is a uniform elementary construction formalizable in PA.

## 3. Remembering shorter restrictions

A natural extra operation is $R_k(vi)=v\min(i,k)$, truncating the final extender to a shorter one while retaining its copying history. Require on the entire algebra
$$
R_k(e)=e,\qquad R_kR_l=R_{\min(k,l)},\qquad R_h=\operatorname{id},\qquad
R_k(p*q)=p*R_k(q).
$$

**These requirements do not change existence at any depth.** Given a completion, take tuples
$$
(f(g_1),\ldots,f(g_i)),\qquad 1\le i\le h,
$$
where $f$ ranges over finite compositions of left translations, including the identity. Replace any all-$e$ tuple by $e$. A single entry $f(g_i)=e$ implies $f(g_j)=e$ for every $j$, by applying $f$ to $L_{g_i}^d(g_j)=e$. Thus a proper tuple has only proper entries.

Multiply $p*q$ by applying $L_{\mathrm{last}(p)}$ to every entry of $q$, collapsing all-$e$ outputs, with the usual conventions for $e$. Last entry is a homomorphism when $e$ projects to $e$. Distributivity now holds entry by entry. Restricting to the first $\min(k,i)$ entries defines $R_k$. Use $G_i=(g_1,\ldots,g_i)$ as generators. A word $vi$ evaluates to the tuple of values of $v1,\ldots,vi$. Lowering the last letter of a right input preserves every defined cell and lowers the last output letter correspondingly, including the all-$e$ overflow convention. Hence all specified products hold. The last entries distinguish the original labels. The generated subalgebra is closed under $R_k$ by the displayed identities.

For the two-letter example one may apply this construction directly to the untagged product, since tuple length records the missing final letter. The proof needs only proper word values, separation up to the final letter, and the specified cells before adding tuples.

| Generated example | Size | Critical classes | Width | Distributivity triples checked |
|---|---:|---:|---:|---:|
| Final letter tag | 36 | 8 | 2 | 46,656 |
| Tuples with $R_1,R_2$ | 51 | 8 | 2 | 132,651 |

Both sizes include all 15 prescribed elements. No claim of minimal size is made. For the CSV of size 51 the nonidentity part of $R_1$ is below. Unlisted entries are fixed and $R_2$ is the identity.

```
2→1  12→11  112→111  22→21  212→211  122→121  222→221
t17→t7  t19→t9  t21→1  t22→t11  t25→t13  t26→t12  t27→t14
t28→11  t30→1  t31→1  t32→t23  t33→1  t34→21  t35→t38  t36→1
t37→t13  t39→t11  t40→t11  t42→t11  t43→t11  t44→t41  t45→t11
t46→t38  t47→t13  t48→t13  t49→t13  t50→t13
```

## 4. A stronger restriction law is impossible

The two small examples have equal row kernels for each pair of original siblings $v1,v2$. For all inputs $a,b$ one has $[v1]*a=[v1]*b$ exactly when $[v2]*a=[v2]*b$. This includes the same inputs going to $e$.

Extending even that last requirement to all $p$ and $R_k(p)$ is impossible for $h,d\ge2$. Put $x=1$, $y=2$, $C=y*x$, $t=C*y$ and $z=1^{d-1}$. The product defining $t$ was blank. Then
$$
R_1(t)=C*x=x,\qquad C*z=z,\qquad
t*z=C*(y*z)=e,\qquad x*z=1^d\ne e.
$$
The middle equality uses distributivity and overflow on inserting $1$ just after $2$. Thus the two rows of $t$ and $R_1(t)$ disagree about vanishing. This tests a proposed total extension of the laws. The actual partial copying operation leaves $C*y$ unavailable.

## 5. Exact first disagreements from one strong cardinal

Now return to the actual embeddings, before any cutoff. Here is a way to measure the common part of two histories that is independent of which old relation we choose.

Use the canonical factors of one $J:V\to M$ with critical point $\kappa$ from the earlier calculation. Take $\theta_1$ the least beth fixed point of cofinality $\kappa^+$ above $\kappa^+$ and $\theta_{i+1}$ the next such point above $\theta_i^+$. Choose $J(\kappa)$ and the rank contained in $M$ well above $\theta_h^+$. Collapse the hull of the values $J(g)(s)$ with $g$ on $V_\kappa$ and $s\in V_{\theta_i}$, obtaining $j_i:V\to M_i$. Code the associated derived extenders by $E_i$. Define
$$
j_{uv}=j_u\circ j_v,\quad j_{\varnothing}=\operatorname{id},\quad
c_w=j_w(\kappa),\quad \delta_i=(\theta_i^+)^{M_i}.
$$
These finite iterates are interpreted with their extender parameters. For a set $X$, $j_{uv}(X)$ means $j_u(j_v(X))$.

Here are the needed factor facts, including the reason for our particular choice of ranks.

* The collapse fixes the seeds, giving $V_{\theta_i}\subseteq M_i$. The model is closed under $\kappa$-sequences from $V$. A sequence of $\kappa$ seeds is another allowable seed by cofinality, and one uses the image of a sequence of functions restricted to $\kappa$. See [Hamkins, *Gap forcing*, Lemma 9](https://arxiv.org/pdf/math/9808011).
* In $M_i$ the recursion defining the first $i$ fixed points, using parameter $\kappa$, finishes below the inaccessible $c_i$. Its $i$-th answer cannot be below $\theta_i$ by rank agreement. The collapse map back to $M$ sends that answer to $\theta_i$, so it equals $\theta_i$. Hence $\theta_i<\delta_i<c_i$. For $0<\alpha<\theta_i^+$ there are at most $\theta_i$ representatives below $j_i(\alpha)$, since $|V_{\theta_i}|=\theta_i$ and $\theta_i^\kappa=\theta_i$. Thus $j_i(\alpha)<\theta_i^+$, in particular $c_i<\theta_i^+$.
* Inclusion of hulls gives $k_{ij}j_i=j_j$ for $i<j$. The map $k_{ij}$ fixes $V_{\theta_i}$ and $\theta_i$ by the same recursion. It sends $\delta_i$ to the true $\theta_i^+$. Its first moved ordinal must be a cardinal of the source, so $\operatorname{crit}(k_{ij})=\delta_i$.

Let
$$
B=\{\alpha<\kappa:\alpha\text{ is a cardinal}\}.
$$
For distinct finite histories $w,w'$ let $u$ be their maximal common prefix. Include the empty history. Put
$$
\Delta(w,w')=
\begin{cases}
c_u&\text{one history ends at }u,\\
j_u(\delta_i)&\text{the next letters are }i<j\text{ in either order}.
\end{cases}
$$

**First disagreement theorem.** For every positive finite arity $r$ and every $R\subseteq\kappa^r$,
$$
j_w(R)\cap\Delta(w,w')^r
=
j_{w'}(R)\cap\Delta(w,w')^r.
$$
Moreover $\Delta(w,w')$ is the least member of $j_w(B)\mathbin{\triangle}j_{w'}(B)$.

**Proof.** Remove the common prefix first. Any tail $v$ satisfies $j_v(R)\cap\kappa^r=R$. After applying $j_i$, this says $j_{iv}(R)$ agrees with $j_i(R)$ below $c_i$. At a fork $i<j$, the factor $k_{ij}$ gives agreement of $j_i(R)$ and $j_j(R)$ below $\delta_i$. At $\delta_i$ itself, $M_i$ sees a cardinal and $M_j$ sees an ordinal strictly between $\theta_i$ and its true successor. The two tails cannot change these answers. At an end versus a continuation, $B$ excludes $\kappa$ and every nonempty continuation sees $\kappa$ as a cardinal below its new bound. Finally apply $j_u$ to the agreement and disagreement equations. This transports agreement on the entire initial segment, including coordinates outside the pointwise image of $j_u$. $\square$

In particular $\Delta(pw,pw')=j_p(\Delta(w,w'))$. In a pair of distinct normal measures on $\kappa$ some old subset of $\kappa$ already distinguishes their ultrapowers at $\kappa$, by the defining seed test. The long common segment here comes from the shared extender.

### Why a length cutoff loses this information

For $i<j$ and positive $m,n$,
$$
\Delta(i,j)=\delta_i=\Delta(i^m,j^n).
$$
Any identification rule depending only on the first disagreement that separates the two letters must separate the two powers as well. Thus sending all sufficiently long words to a common identity loses even this equality of first disagreements. Equivalently, prefixing both pairs $(1,2)$ and $(1^d,2^d)$ by $1$ separates the former as $11,12$ for $d\ge2$ while sending both members of the latter to $e$. A well-defined action on exact disagreement values, with equality distinguished, cannot have this behavior.

## 6. Exactly which initial segments are finite?

For an ordinal $\alpha$ identify histories if their images of $B$ coincide below $\alpha$. By §5 this is exactly agreement below $\alpha$ for every ground relation. The equivalence is stable under prefixing because ordinal images never decrease.

Write $\lambda=\sup_{n<\omega}c_{1^n}$, where $c_{1^0}=\kappa$.

**Cutoff theorem.** The quotient is finite exactly when $\alpha<\lambda$. In that case its size is
$$
1+|\{n\ge0:c_{1^n}<\alpha\}|
+\mathbf{1}_{h\ge2}\,|\{n\ge0:j_{1^n}(\delta_1)<\alpha\}|.
$$

Indeed the $c_{1^n}$ strictly increase by elementarity and each is below $\theta_1^+$ by the counting argument. If $\alpha\ge\lambda$, all powers of $1$ are pairwise distinguished. For $\alpha<\lambda$, the only possible visible splits are along the initial run of ones. A prefix containing a letter $i\ge2$ already has $c_u\ge c_i>\theta_1^+$, and a fork with both letters at least two has disagreement at least $\delta_2$. Along the remaining branch,
$$
c_{1^n}<j_{1^n}(\delta_1)<c_{1^{n+1}}.
$$
The first split selects stopping versus continuing. The second, if available, selects next letter $1$ versus any larger letter. Each visible split adds exactly one class, proving the formula. In particular **any cut distinguishing $2$ from $21$ has infinitely many classes**, without assuming any special overflow behavior.

## 7. Sparse observations recover the visited tree

There is a positive finite alternative. For a word $w$, form $r(w)$ by reading its letters left to right, popping strictly smaller letters from the end and appending the new letter. The result is weakly decreasing. Let $S(w)$ be the set of $r(v)$ for all prefixes $v$ of $w$, including the root. For each nonempty decreasing list $s=ti$ put
$$
D_s=j_t(\delta_i).
$$
Thus $D_i=\delta_i$, and $D_{ks}=j_k(D_s)$ for a decreasing concatenation. A fork at $i$ after a decreasing prefix $t$ ending at or above $i$ has precisely this location. We keep the analogous probes for the largest letter too.

**Probe theorem.** For every $w$ and nonempty decreasing $s$,
$$
\boxed{\quad D_s\in j_w(B)\quad\Longleftrightarrow\quad s\in S(w).\quad}
$$
For example, $21132$ lights up exactly $D_2,D_{21},D_{211},D_3,D_{32}$. This holds even though only $32$ survives on the final stack.

### Fixed points needed for the proof

If $s$ begins with $i$ then $\theta_i<D_s<\theta_i^+$. This is clear for a singleton. For a longer list use $D_{it}=j_i(D_t)>c_i$ and the representative count. Also
$$
j_a(D_s)=D_s\qquad(a<i).
$$
We supply the closure argument because mere membership in the interval would not imply the fixed-point assertion.

For an ordinal $\beta$, let $Q(\rho,\beta)$ say that all extender systems coded in $V_\rho$ with well-founded ordinal ultrapower at $\beta$ give order type $\beta$ there. One can use systems of ultrafilters on finite powers of a base with their projections, with both supports and base included in the code. The order is on the corresponding supported functions into $\beta$ modulo the comparisons. In a derived extender its type is the ordinal image.

For a singleton, work directly in $M_i$ and consider the codes from $V_\kappa$ and $E_a$ for $a<i$. They have base of size at most $\kappa$ and at most $\theta_i$ supports. Internally $\theta_i$ is a strong limit of cofinality $\kappa^+$, so $\theta_i^\kappa=\theta_i$. Constants are cofinal at the regular $\delta_i$, and the segment below each constant has size at most $\theta_i$ by counting representatives. Hence the order type is $\delta_i$. Closure of $M_i$ under $\kappa$-sequences ensures that the functions and comparisons are the same externally, proving both $Q(\kappa,\delta_i)$ and the required fixed points.

For a longer list $it$, inductively $Q(\kappa,D_t)$ holds. By elementarity $M_i$ satisfies $Q(c_i,D_{it})$. Every code from $V_\kappa$ and each $E_a$ for $a<i$ belongs to $(V_{c_i})^{M_i}$, and has base of size at most $\kappa$. External and internal orders for these codes agree by the same closure. This proves $Q(\kappa,D_{it})$ and the fixed-point assertion by induction.

### Reading the probe

Match the decreasing list $s$ against the successive letters of $w$. While the next required letter is $i$, a smaller $a$ can be stripped from $w$ without changing membership, by the fixed-point assertion. A larger $a$ ends the test negatively. Indeed $D_s$ is a noncardinal in the true interval $(\theta_i,\theta_i^+)$, hence also in $M_a$, and $D_s<c_a$ makes the remaining tail irrelevant. If $a=i$ and $s$ has length at least two, strip the common letter by elementarity. For the last required $i$, $\delta_i\in j_i(B)$ and the remaining tail cannot change that fact. Running out of input early gives a negative answer since $D_s>\kappa$ for a nonempty remaining list.

This is exactly the test for a visit to $s$. Before a match the extra letters on the stack below the required value are all popped by the match. A larger letter overshoots the desired list permanently, since visited lists strictly increase lexicographically with prefixes first. This proves the theorem.

### The finite quotient and its multiplication

Keep just the bits for $1\le |s|\le m$, and include the root for free. There are $\binom{h+m}{m}-1$ probes. Their positive set with the root is $S_m(w)$, a prefix-closed subtree of the decreasing lists of depth at most $m$. Every such subtree occurs by reading the final letters of its nonroot nodes in lexicographic order.

These bit patterns form a quotient **monoid**. To multiply $X=S_m(u)$ by $Y=S_m(v)$ let $a=\max_{\rm lex} X$. Then
$$
S_m(uv)=X\ \cup\ \{r(at):t\in Y\setminus\{\varnothing\},\ |r(at)|\le m\}.
$$
For a nonempty decreasing $t$, appending it to a list retains just the initial entries at least its first letter, then appends all of $t$. Thus a suffix visit longer than $m$ can never become visible. The maximum of $X$ is the truncation of $r(u)$ to its first $m$ entries. If this loses entries, a suffix either pops the hidden entries with the same result as starting at $a$, or leaves the result too long to see from either starting point. This proves the formula and its independence of representatives.

The extra gap cuts of the earlier word traces are recoverable by observing one layer deeper. A visit hidden directly after a depth-$m$ leaf and before its next board position occurs exactly when some child of that leaf is visited. A marked next position already forces a cut. Thus the new predicate on a slightly larger board recovers the earlier marks and cuts. The old unary limitation concerned the original coordinates, so changing positions matters.

## 8. Which single probes survive copying?

Here we can give a complete answer for an intentionally weak question. Use all nonempty words with the unbounded partial copy rule $*$ of §1, with no overflow. Say that a bit $b(w)$ can be tracked if there is a finite set $A$, a map $q$ into $A$, a binary operation $\circ$ on $A$, and a readout $f:A\to\{0,1\}$ such that
$$
b(w)=f(q(w)),\qquad q(x*y)=q(x)\circ q(y)\quad\text{whenever }x*y\text{ is defined}.
$$
No laws are imposed on $\circ$. It can assign arbitrary values to unused input pairs. A negative result therefore also excludes every finite left-distributive realization of this kind.

For a nonempty decreasing list $s$ take $b_s(w)=\mathbf 1[D_s\in j_w(B)]$. This observable is available from the code $F_{ua}=j_u(E_a)$ in its home model. There the cardinals below the base height form $j_u(B)$, and applying the coded embedding to this set gives $j_{ua}(B)$. By §7 the bit simply reads whether the list was visited.

**Classification.** Exactly the tests $s=1^k$ and $s=2^k$ can be tracked, for $k\ge1$ and letters in the alphabet. The same positive cases allow concatenation to be tracked simultaneously.

### A two-letter proof of the obstruction

Take $x_n=1^n2$ for $n\ge1$. For $n<m$ both products below are defined and the required answers are
$$
\begin{array}{c|c|c}
 &\text{product}& b_{21}\\ \hline
x_n*x_n & 1^n22 & 0\\
x_n*x_m & 1^n2\,1^{m-n}2 & 1
\end{array}
$$
The inserted $2$ is followed by a $1$ exactly in the second row. Hence $q(x_n)\ne q(x_m)$ for every $n<m$. This proof is insensitive to any new elements or choices at blank cells. At finite depth $d$ it already distinguishes $x_0,\ldots,x_{d-2}$ using products of length at most $d$.

### All other negative cases

If $s$ has a descent, write $s=pji^k$ where $j>i$ and the final constant run has length $k$. Put $x_n=p i^{kn}j$. For $n<m$,
$$
x_n*x_n=p i^{kn}jj,\qquad x_n*x_m=p i^{kn}j i^{k(m-n)}j.
$$
In both histories the first displayed $j$ after the run of $i$'s pops that run and retains $p$. Only the second history visits $pji^k$. Again the states of all $x_n$ must be distinct.

If $s=a^k$ for $a\ge3$, put $p=a^{k-1}$, $x_n=p2^na$ and $z_n=p2^n1$. For $n<m$ we have
$$
x_n*z_n=p2^na1,\qquad x_m*z_n=z_n.
$$
The longer row has an unmatched $2$ and the final $1$ is smaller. Only the first answer visits $s$. This time a common **column** separates the rows.

### Finite positive cases

For $s=1^k$ keep the first $k$ letters of $w$ and one bit indicating whether $|w|>k$. Visiting $1^k$ means starting with $k$ ones. For a left word longer than $k$, insertion cannot affect the retained prefix and cannot turn a short right word into a long one. For a left word of length at most $k$ use the scan on the known prefix of the right word. If the right word is long, only insertions within the first $k$ places matter. If it is short it is known completely. These rules determine the state on every defined cell. Concatenation is immediate.

For $s=2^k$ scan a string $v$ for $2$'s, ignoring $1$'s. Stop upon reaching $k$ twos or encountering any letter larger than $2$, whichever occurs first. Record $T(v)=(b,H)$ where $b$ is the count and $H$ says a larger letter stopped the scan. If the string ends first, $H$ is false. In particular $b=k$ always has $H$ false. A history visits $2^k$ exactly when its count reaches $k$.

For a nonempty word $vb$ keep $T(v)$ and the final letter $b$ separately. This permits concatenation, since one may continue a scan that has yet to stop. To compute a copy $(ua)*(vb)$ write $T(u)=(t,G)$ and $T(v)=(l,H)$. Keep the final $b$ throughout.

* If $G$ holds or $t=k$, the inserted letter could only arrive after the scan has stopped. Retain $T(v)$.
* If $l<t$, retain $T(v)$. A defined product here can only leave the word unchanged.
* In the remaining case a defined product inserts $a$ just after exactly $t$ twos have been passed and before any larger letter. A match cannot skip any two while requiring just ones and twos. If the pattern ran out of input with a required $2$ still pending it would have seen fewer than $t$ twos. A pending $1$ cannot give a defined unchanged result.
* For $a=1$ keep $T(v)$. For $a>2$ use $(t,\mathrm{true})$. For $a=2$ increment $l$ up to $k$, keeping $H$ only if the new count is still below $k$.

This is a finite update rule. Together with the two separation arguments it proves the classification. It makes no assertion about adding global distributivity to these positive cases.

## 9. What changes when we require total extenders?

One can narrow the copy domain for a reason intrinsic to the embeddings. The earlier copying calculation gives the following test. For $x=ua$ and $y=vb$, the code for $y$ is usable as a total extender in the home model of $x$ exactly in these cases.

* $u=v$, in which case the answer is $vab$.
* $u=vit$ for a letter $i>b$ and a possibly empty tail $t$, in which case the answer is $vb$.

Totality here means deciding all subsets of the relevant finite powers of the base in that model. The code can be present as a set in other cases. In particular the off-diagonal product $x_n*x_m$ for $n<m$ in the two-letter example of §8 uses a code that fails totality.

**Second classification.** Require one finite encoding to support both concatenation and the specified copies on this smaller domain. An individual probe $s$ can be tracked exactly when its largest letter is at most two. Thus on a two-letter alphabet every finite collection of probes can be tracked simultaneously by taking products of finite encodings. Again we impose no extra distributive law on the completion of the finite operations.

**Positive proof.** Use the automaton from §7 for matching $s$. Its states are the number of matched letters, plus a failure state. Success and failure are absorbing. Put failure last in the ordering. Each input letter never decreases the current state. If $s$ starts at or below $2$, reading any $i\ge2$ strictly advances every nonterminal state, either by matching or failing.

Let $T_v$ denote the transformation of **all** states induced by the word $v$. Encode $vb$ by $(T_v,b)$. This determines the probe by running the complete word from state zero. It also determines concatenation by composing the transformations in reading order, keeping the final letter separate.

For a copy, if $T_u=T_v$ output $(T_{va},b)$. Otherwise return $(T_v,b)$. On the equal-history case this is correct. In the proper-extension case $u=vit$ with $i>b$, equality of the two transformations is possible only if every state in the range of $T_v$ is terminal. Indeed $i\ge2$ strictly advances all other states, and the tail can never undo this. In that case $T_{va}=T_v$ anyway, so the two answers agree. This proves sufficiency.

**Negative proof.** Suppose $s=ar$ with $a\ge3$. Use $x_n=2^na$, $z_n=2^n1$. For $n<m$ both $x_n*z_n=2^na1$ and $x_m*z_n=2^n1$ are allowed even on the totality domain. Append $r$ to both outputs, omitting this step for empty $r$. The first result visits $s$. After the $a$, the extra $1$ is skipped or matches the first of a final run of ones. The second result has too few copies of $a$ to visit $s$. A finite encoding supporting concatenation and these copies must therefore separate all $x_n$. This proves necessity.

For $s=21$ the automaton has just four states. Its first step waits through $1$'s for a $2$, its second tests the very next letter for $1$, and it then stays in success or failure. The information needed for this test under total copies is finite. The unrestricted copies in §8 allow the position of the first $2$ to be compared with an arbitrarily long run of $1$'s, forcing infinitely many states.

### Distributivity forces the missing products back

**For every decreasing list with a descent, no finite left-distributive table tracks its bit even on the totality domain.** This uses neither concatenation nor the overflow rule. In particular it separates the two kinds of finite representation for the bit $21$ on two letters.

Write $[w]=q(w)$ in a left-distributive algebra. Assume only the equal-history copy equations
$$
[ua]*[ub]=[uab]
$$
for all histories $u$ and letters $a,b$. These are genuine total copies. Then for every nonempty suffix $w$,
$$
\boxed{\quad [ua]*[uw]=[uaw].\quad}
$$
Induct on the length of $w$. The one-letter case is the hypothesis. For $w=vcb$ with $c,b$ letters, expose the last step on the right and apply distributivity.
$$
\begin{aligned}
[ua]*[uvcb]
&=[ua]*([uvc]*[uvb])\\
&=([ua]*[uvc])*([ua]*[uvb])\\
&=[uavc]*[uavb]=[uavcb].
\end{aligned}
$$
The last equality is another equal-history copy. In particular for $x_n=1^n2$ and $m\ge n$ this forces
$$
[x_n]*[x_m]=[1^n2\,1^{m-n}2].
$$
The two different probe answers in §8 now imply the contradiction there, and the very same induction covers $x_n=p i^{kn}j$ for every mixed decreasing $s$. The finite version only uses equal-history equations on words of length at most the longest displayed output.

This isolates the difficulty. A row is an endomorphism, so knowing its values on the siblings determines its action on every further word built inside that history. The algebra can force a copy equation even where the second code is unavailable as a full extender. Such a forced equation is a statement about images of labels in the algebra, without any claim that the underlying extender became total.

## 10. Consequences for the program

1. **A correction about the proposed intermediate principle.** Allowing partially ordered critical levels resolves the first mixed obstruction. Asking for completions at every depth, even for a fixed nonempty alphabet, still implies unbounded first-row periods of the classical Laver tables (LT). Restrict to the one-letter words. Their generated subalgebra contains $e$, hence is a classical table by [Drápal's theorem](https://doi.org/10.1016/S0022-4049(96)00071-0). As shown in §6A of the earlier copying calculation, the number of proper terms in the right-nested tower in $A_n$ is $1+D(p(n))$, with $D$ the same count and $2^{p(n)}$ the first-row period. Bounded periods would bound the depths. See also [Dougherty and Jech, §3](https://arxiv.org/pdf/math/9209202). Thus partial comparison alone cannot give a strictly weaker all-depth principle by this route.
2. **The common factor is visible with a single predicate.** The long interval of agreement before $\delta_i$ is absent for a pair of distinct normal measures. The particular pattern of bits left by the chosen probes nevertheless has a direct elementary description. The probe theorem does not give a large-cardinal lower bound.
3. **The two operations have different finite behavior on the same data.** A depth-two board retaining $21$ works for histories under concatenation. Even its single $21$ bit fails for unbounded copying. A finite principle combining both operations would have to limit which copies can be demanded or let the test position move. Merely enriching a finite algebra with a static bit for every history encounters §8 before one asks about distributivity.
4. **The distinction between availability and totality has a finite consequence.** For two letters every finite board of these observations survives total copies together with concatenation. For three letters this already fails for the singleton probe $3$. Left distributivity rules out finite tracking of $21$ even with only the equal-history copies. A way forward would have to vary the observations with the available domain or use a partial distributive law. Simply dropping the nontotal copies while retaining global distributivity cannot suffice.

### Verification and scope

Run `python check-extender-completions.py` with Python 3.10 or later, assertions enabled, and no external packages. Add `--csv DIR` to reproduce both multiplication tables. Rows are left inputs. The checker reconstructs the factors and the generated subalgebras, checks every distributive triple of the two witnesses, measures width, verifies the original sibling kernels and the restriction maps, and checks the scan in the pair coordinates on eight letters. Eight suffice to cover every relative order of the at most six letters in two words together with the two distinguished indices.

It also tests the finite tree multiplication on words through length four for $(h,m)=(2,4),(3,3),(4,2)$, realizes all rooted subtrees at those parameters, checks both finite tracking rules on words through length four on four letters for $k\le4$, tests the negative examples through list length five, and checks the total-copy variants on small words. The general arguments and the statements about infinite embeddings are mathematical proofs for review. No software verification of set theory or proof of an arithmetic reversal is claimed.

For related work on finite distributive systems and ordering by iterated left translations see [Van Name, *Generalizations of Laver Tables*](https://arxiv.org/abs/1812.02761). No priority claim is intended for the constructions or the classification.
