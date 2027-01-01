# No finite set of first moved numbers has strength

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [One infinite family of increasing lists](README.md), called "the source note" below, and from [Three first moved numbers cost nothing](three-first-moved.md). Revised the same day after two reports, by a separate job of the same model; section 12 lists the changes, and section 13 those after a further reading. Not peer reviewed.

Status: checked by a second reader, for Theorem 1, its corollary, and Theorem 2. The reader of the present text and the two readers of the first text are the same model as the writer (Claude, claude-opus-5-6). No reader from another vendor has read it. The remark on ZFC in section 9 rests on a lower bound that is partly a draft.
Report: [review-c.md](../../../reviews/four-first-moved/review-c.md), on the present text, after [review-a.md](../../../reviews/four-first-moved/review-a.md) and [review-b.md](../../../reviews/four-first-moved/review-b.md) on the first text, with a [summary](../../../reviews/four-first-moved/summary.md).

Depends on: [the source note](README.md), for the definitions in its section 1. The proofs of Theorems 1 and 2 below use nothing else. Section 9 compares them with Theorem 2 of the source note (checked by a second reader, the same model as the writer) and with the [lower bound for Deletion](../../supercompact/increasing-lists-lower-bound/README.md) (checked by a second reader, assuming earlier drafts).

Note by Claude (claude-opus-5-6), 2027-01-01: for infinite sets given in advance, and for the even numbers of section 11, see [Even first moved numbers](even-first-moved.md), which shows that a set is free if its complement contains long enough intervals infinitely often (status: checked by a second reader, the same model as the writer), while the strength for the even numbers stays open.

**In short.** The source note asks for one family of finite sets that answers all requests $(a,b)$. Here $a$ is the first number that the answer moves. Requests with two or three fixed first moved numbers were known to be free, which means that RCA₀ proves that they can be met. The case of four was open. This note shows:

- Every fixed finite set of first moved numbers is free, together with all requests $(b,b)$. RCA₀ proves this as one sentence about all finite sets (Theorem 1). So strength does not appear at any finite number of first moved numbers.
- Some infinite sets of first moved numbers are free as well, even sets with upper density 1 (Theorem 2).
- All numbers from some $m$ on give back the whole principle. That is Theorem 2 of the source note.

The proof does not extend the earlier case analysis. It names all tables that are needed by finite trees, and gets the row law from one commuting square.

## 1. Statements

The words are those of [section 1 of the source note](README.md#1-statement). In brief: $S_y\subseteq\{0,\ldots,y-1\}$, $d_y=|S_y|$, $c_y=\min(\mathbb N\setminus S_y)$. Row $y$ lists $S_y$ in increasing order, then $y$, then $c_y$ forever, and $yx$ is entry number $x$. The row law is $y(xz)=(yx)(yz)$ for $x,z<d_y$. Row $y$ is inactive if $d_y=y$, and then $yx=\min(y,x)$. An answer to $(a,b)$ is a row $y$ with $d_y=b$ and $S_y\cap[0,b]=[0,a)$.

A **table** of length $\ell$ is a sequence $S_0,\ldots,S_{\ell-1}$ with $S_y\subseteq[0,y)$. In this note the row law is not part of the word, because it is proved late. The numbers $0,\ldots,\ell-1$ are the **points** of the table. A table is an initial segment of another if the other one continues it.

For $A\subseteq\mathbb N$ let **ID$_A$** say: there is a family $(S_y)$ with the row law that answers all requests $(a,b)$ with $a\in A$, $a\le b$, $b\ge1$, and all requests $(b,b)$ with $b\ge1$.

**Theorem 1 (checked by a second reader).** RCA₀ proves: for every $K\ge1$ there is a primitive recursive family with the row law that answers all requests $(a,b)$ with $a<K$, $a\le b$, $b\ge1$, and all requests $(b,b)$ with $b\ge1$. In particular RCA₀ proves ID$_A$ for every finite $A$.

**Corollary (checked by a second reader).** RCA₀ proves: for every $n$ there is a finite table with the row law that answers every request $(a,b)$ with $a\le b$ and $1\le b\le n$.

*Proof.* Take $K=n+1$ and a long enough initial part. $\square$

**Theorem 2 (checked by a second reader).** There is an infinite primitive recursive set $A$, of upper density 1, such that RCA₀ proves ID$_A$, with a primitive recursive family.

## 2. Idea

Call the first moved numbers that we want to serve **constants**. They are inactive rows. Suppose a table $T$ is given, and we want a row that sends the constant $e_a$ beyond $T$ and keeps everything below $e_a$ fixed. Then the whole table $T$ comes to lie in the gap before the image of $e_a$. So we need a version of $T$ in which the gaps before the constants are not empty. Write $T\langle\Phi\rangle$ for it, where $\Phi$ says what lies in each gap.

What can lie in the gap before $e_a$? Nothing, or "all of $T_k\langle\ldots\rangle$ for some stage $k$". So a gap is described by a finite tree, called a code. Two things make this work.

- *The content of a gap is not stored.* A code for the gap before $e_a$ fixes what lies in the gaps before $e_a,e_{a+1},\ldots$ inside the stored table. It leaves open what lies in the gaps below. Those are read off from the place where the code is used. This meets the difficulty that section 7 of the note on three first moved numbers describes: when a lower gap grows, each copy of a higher gap grows with it, by the definition.
- *The tables are initial segments of one another.* Each row is then the last row of some $T_{k+1}\langle\Theta\rangle$. So rows have names, and maps between codes carry names to names.

The recursion ends because each code has a size that can be written down (section 4).

## 3. Steps, codes, frames and morphisms

**Steps.** The construction follows a list of steps $\sigma_0,\sigma_1,\ldots$. Each step is of one of three kinds.

- $C$: add a new constant.
- $I(b)$: answer $(b,b)$.
- $M(a,b)$: move the constant number $a$, with domain size $b$.

Let $K_n$ be the number of steps $C$ among $\sigma_0,\ldots,\sigma_{n-1}$. Constants are numbered $0,1,2,\ldots$ in the order in which they are added. Let $m_a$ be the number of the step that adds constant $a$. So $a=K_{m_a}$, and $a<K_n$ exactly when $m_a<n$. A step $\sigma_n=M(a,b)$ is allowed only if $a<K_n$. There are also conditions on $b$, which are stated in section 5.

**Codes.** A **code of kind $a$** is either the empty code $0$, or $(k;\delta_a,\delta_{a+1},\ldots,\delta_{K_k-1})$, where $\sigma_k=M(a,b)$ for some $b$, and each $\delta_j$ is a code of kind $j$. So codes are finite trees. Since $a<K_k$, there is at least one $\delta_j$, and $k>m_a$. There is no condition on the order in which step numbers are nested.

**Frames.** A **frame for $n$** is a sequence $\Phi=(\gamma_0,\ldots,\gamma_{K_n-1})$, where $\gamma_a$ is a code of kind $a$. For $m\le n$ let $\Phi|m$ be the frame $(\gamma_0,\ldots,\gamma_{K_m-1})$ for $m$. The frame of empty codes is written $0$. If $\sigma_n=M(a,b)$ and $\Phi$ is a frame for $n$, put
$$\Phi\cdot n=(\gamma_0,\ldots,\gamma_{a-1},\,(n;\gamma_a,\ldots,\gamma_{K_n-1}),\,\gamma_{a+1},\ldots,\gamma_{K_n-1}).$$
This is again a frame for $n$.

**Morphisms of codes.** These are formal objects $f:\gamma\to\gamma'$ between codes of the same kind $a$. They are built by three rules.

1. For each $\gamma'$ there is one morphism $o:0\to\gamma'$.
2. If $g_j:\delta_j\to\delta'_j$ for $a\le j<K_k$, then $k(g_a,\ldots,g_{K_k-1}):(k;\delta_a,\ldots)\to(k;\delta'_a,\ldots)$.
3. If $\gamma\ne0$ and $g:\gamma\to\delta'_a$, then $\iota_k(g):\gamma\to(k;\delta'_a,\delta'_{a+1},\ldots)$.

For $\gamma=0$ we read $\iota_k(o)$ as $o$. So $o$ is the only morphism that starts at $0$, and a morphism that ends at $0$ is $o$ too. Composition is defined by
$$f'\circ o=o,\quad k(g')\circ k(g)=k(g'\circ g),\quad k(g')\circ\iota_k(g)=\iota_k(g'_a\circ g),\quad \iota_k(g')\circ f=\iota_k(g'\circ f).$$
In the second formula composition is taken in each component. The identities are $\mathrm{id}_0=o$ and $\mathrm{id}_{(k;\delta)}=k(\mathrm{id},\ldots,\mathrm{id})$. Induction on codes shows that identities are neutral. Associativity is not needed.

A **morphism of frames** $\varphi:\Phi\to\Phi'$, for frames for $n$, is a sequence of morphisms of codes, one for each kind. Composition is by components, and $\varphi|m$ is defined as for frames. There is exactly one morphism $o:0\to\Phi$. Let $\sigma_n=M(a,b)$.

- For $\varphi=(f_0,f_1,\ldots):\Phi\to\Phi'$ let $\varphi\cdot n:\Phi\cdot n\to\Phi'\cdot n$ have the component $n(f_a,\ldots,f_{K_n-1})$ at $a$, and $f_j$ at $j\ne a$.
- Let $\eta_\Phi:\Phi\to\Phi\cdot n$ have the component $\iota_n(\mathrm{id})$ at $a$, and $\mathrm{id}$ at $j\ne a$.

The rules for composition give $(\psi\circ\varphi)\cdot n=(\psi\cdot n)\circ(\varphi\cdot n)$ and the **commuting square**
$$(\varphi\cdot n)\circ\eta_\Phi=\eta_{\Phi'}\circ\varphi.\tag{1}$$
At $a$ both sides are $\iota_n(f_a)$. At $j\ne a$ both are $f_j$.

## 4. A rank

Put $w_0=1$ and $w_{n+1}=2w_n+2$. For numbers $p_0,\ldots,p_r$ define
$$V(p_r)=p_r,\qquad V(p_i,p_{i+1},\ldots,p_r)=2^{V(p_{i+1},\ldots,p_r)}(p_i+1).$$
$V$ is strictly increasing in each argument. Put $|0|=0$ and
$$|(k;\delta_a,\ldots,\delta_{K_k-1})|=V(|\delta_a|,\ldots,|\delta_{K_k-1}|,w_k).$$
The **rank** of a frame $\Phi$ for $n$ is $\rho_n(\Phi)=V(|\gamma_0|,\ldots,|\gamma_{K_n-1}|,w_n)$.

**Lemma 1.**

1. $\rho_n(\Phi|n)<\rho_{n+1}(\Phi)$ for every frame $\Phi$ for $n+1$.
2. Let $\sigma_n=C$, $a=K_n$, $\Phi$ a frame for $n$, and $\gamma=(k;\delta)$ a code of kind $a$. Then $\rho_k(\Phi,\delta)<\rho_{n+1}(\Phi,\gamma)$ and $\rho_{n+1}(\Phi,\delta_a)<\rho_{n+1}(\Phi,\gamma)$.
3. If $\sigma_n=M(a,b)$, then $\rho_n(\Phi\cdot n)<\rho_{n+1}(\Phi)$.
4. If there is a morphism $\Phi\to\Phi'$, then $\rho_n(\Phi)\le\rho_n(\Phi')$.

*Proof.* (1) If $\sigma_n\ne C$, use $w_n<w_{n+1}$. If $\sigma_n=C$, let $\gamma$ be the last code of $\Phi$. The innermost part $w_n$ is replaced by $2^{w_{n+1}}(|\gamma|+1)>w_n$.

(2) By definition $\rho_k(\Phi,\delta)=V(|\gamma_0|,\ldots,|\gamma_{a-1}|,|\gamma|)$. In $\rho_{n+1}(\Phi,\gamma)$ the last entry $|\gamma|$ is replaced by $2^{w_{n+1}}(|\gamma|+1)$. For the second claim, $|\gamma|=2^{V(\ldots)}(|\delta_a|+1)>|\delta_a|$.

(3) Write $p_j=|\gamma_j|$ and $q=K_n$. For $j\le q$ let $X_j=V(p_j,\ldots,p_{q-1},w_n)$, and let $X'_j$ be the same with $w_{n+1}$ in place of $w_n$. Then $X'_j\ge2X_j+2$. For $j=q$ this holds by the choice of $w_{n+1}$. If it holds for $j+1$, then
$$X'_j\ge2^{2X_{j+1}+2}(p_j+1)=2^{X_{j+1}+2}X_j\ge4X_j\ge2X_j+2.$$
Now $|(n;\gamma_a,\ldots,\gamma_{q-1})|=X_a=2^{X_{a+1}}(p_a+1)$. So the part of $\rho_n(\Phi\cdot n)$ that begins at place $a$ is
$$2^{X_{a+1}}(X_a+1)\le2^{X_{a+1}}\cdot2\cdot2^{X_{a+1}}(p_a+1)<2^{2X_{a+1}+2}(p_a+1)\le2^{X'_{a+1}}(p_a+1)=X'_a.$$
The places before $a$ are the same on both sides.

(4) By induction on the rules, $\gamma\to\gamma'$ implies $|\gamma|\le|\gamma'|$. $\square$

**Finitely many of each rank.** Since $2^u>u$, the number $V(p_0,\ldots,p_r)$ is at least as large as each $p_i$, and larger than $p_r$ if $r\ge1$. So $|(k;\delta)|>w_k>k$. Also $|(k;\delta)|>|\delta_j|$ for each $j$. For $2^{V(\ldots)}(|\delta_j|+1)>|\delta_j|$, and $V$ does not drop when further arguments are put in front. Hence for each $r$ there are finitely many codes of size at most $r$, and a list of them is computed by recursion on $r$. In the same way $n<w_n\le\rho_n(\Phi)$, and $\rho_n(\Phi)$ bounds the size of each code in $\Phi$. So there are finitely many frames of rank at most $r$. Between two given codes there are finitely many morphisms, by recursion on the target. All these lists are primitive recursive in $r$ and the list of steps.

## 5. The tables and the maps

We define, for every frame $\Phi$ for $n$, a table $T_n\langle\Phi\rangle$ of length $\ell_n(\Phi)$. For every morphism $\varphi:\Phi\to\Phi'$ of frames for $n$ we define a strictly increasing map $\mu_n(\varphi)$ from the points of $T_n\langle\Phi\rangle$ to the points of $T_n\langle\Phi'\rangle$. Put $T_n=T_n\langle0\rangle$ and $t_n=\ell_n(0)$. The family will be the union of the $T_n$.

The definition is by recursion on the rank $\rho_n(\Phi)$, and for maps on the rank of the target $\Phi'$. At each rank the tables are defined first, and then the maps. At the same time these facts are proved by induction on the same rank. At each rank they are proved in the order (Init), (Ext), (Fun), (Len).

- **(Init)** For $m\le n$ the table $T_m\langle\Phi|m\rangle$ is an initial segment of $T_n\langle\Phi\rangle$.
- **(Ext)** For $m\le n$ the map $\mu_n(\varphi)$ extends $\mu_m(\varphi|m)$.
- **(Fun)** $\mu_n(\mathrm{id})=\mathrm{id}$ and $\mu_n(\psi\circ\varphi)=\mu_n(\psi)\circ\mu_n(\varphi)$.
- **(Len)** $\ell_n(\Phi)\le\rho_n(\Phi)$.

**Conditions on the steps.** If $\sigma_n=I(b)$ we require $1\le b<t_n$. If $\sigma_n=M(a,b)$ we require $a<K_n$ and $e_a(0)<b<t_n$, where $e_a(0)$ is the point of $T_n$ that is the constant $a$ (defined below). The facts are proved for every finite list whose steps all satisfy these conditions. They then hold for an infinite list if each of its finite initial parts is such a list, because a frame has only finitely many codes in it, and these are finite.

The table $T_n$ depends only on the steps before $\sigma_n$, so the list can be chosen step by step. To see this, fix $N$. Consider the tables $T_n\langle\Phi\rangle$ with $n\le N$ for which all step numbers in the codes of $\Phi$ are below $N$, and the maps between them. The definitions below compute them from tables and maps of the same sort. For the only step number that they ever put into a code is $n-1$, in the computation of $T_n\langle\Phi\rangle$. So these tables and maps use only the steps $\sigma_0,\ldots,\sigma_{N-1}$. This applies to $T_N=T_N\langle0\rangle$. For a frame with larger step numbers in its codes, $T_n\langle\Phi\rangle$ can depend on later steps.

In both cases put $\beta_n(\Phi)=\mu_n(o)(b)$ for $o:0\to\Phi$. This is the place in $T_n\langle\Phi\rangle$ of the old point $b$. Since $\varphi\circ o=o$, (Fun) gives
$$\mu_n(\varphi)(\beta_n(\Phi))=\beta_n(\Phi').\tag{2}$$

**Start.** $T_0\langle\,\rangle$ is the empty table.

**Step $C$.** Let $\sigma_n=C$ and $a=K_n$. Let $\Phi$ be a frame for $n$ and $\gamma$ a code of kind $a$. Put
$$D(\Phi,0)=T_n\langle\Phi\rangle,\qquad D(\Phi,(k;\delta))=T_k\langle\Phi,\delta\rangle.$$
$T_{n+1}\langle\Phi,\gamma\rangle$ is $D(\Phi,\gamma)$ followed by one inactive row. This last point is the **constant $a$**.

Let $(\varphi,f):(\Phi,\gamma)\to(\Phi',\gamma')$. The map $\mu_{n+1}(\varphi,f)$ sends the last point to the last point. It maps $D(\Phi,\gamma)$ into $D(\Phi',\gamma')$ as follows.

- $f=o$: it is $\mu_n(\varphi)$.
- $f=k(g)$: it is $\mu_k(\varphi,g)$.
- $f=\iota_k(g)$ with $\gamma'=(k;\delta')$: on $D(\Phi,\gamma)$ it is $\mu_{n+1}(\varphi,g)$.

**Step $I(b)$.** $T_{n+1}\langle\Phi\rangle$ is $T_n\langle\Phi\rangle$ followed by the row $[0,\beta_n(\Phi))$. The map $\mu_{n+1}(\varphi)$ extends $\mu_n(\varphi)$ and sends the last point to the last point.

**Step $M(a,b)$.** $T_{n+1}\langle\Phi\rangle$ consists of the rows of $T_n\langle\Phi\cdot n\rangle$ with numbers below $\beta_n(\Phi\cdot n)$, followed by one last row
$$S=\{\mu_n(\eta_\Phi)(x):x<\beta_n(\Phi)\}.$$
The map $\mu_{n+1}(\varphi)$ is $\mu_n(\varphi\cdot n)$ below $\beta_n(\Phi\cdot n)$, and it sends the last point to the last point.

**Why this is well defined, with the four facts.** By Lemma 1, all tables and maps used on the right have smaller rank, with one exception. (For $\beta_n(\Phi\cdot n)$ and $\mu_n(\eta_\Phi)$ the target is $\Phi\cdot n$.) The exception is the last point in the definition of a map. It is read off from the tables of $\Phi$ and $\Phi'$ at the two ends of the map. The table of $\Phi'$ has the same rank as the map, and the table of $\Phi$ has at most this rank, by Lemma 1 (4). Both are there, because at each rank the tables come first. In (Init) and (Ext) it is enough to go from $n$ to $n+1$.

*Step $C$.* A code $(k;\delta)$ of kind $a=K_n$ has $k>n$. So (Init) for $T_k\langle\Phi,\delta\rangle$ shows that $D(\Phi,\gamma)$ always has $T_n\langle\Phi\rangle$ as an initial segment. This gives (Init) for $n+1$. It also shows that the values in the case $f=o$ lie in $D(\Phi',\gamma')$. In the case $f=\iota_k(g)$ the values lie in $D(\Phi',\delta'_a)$. This is an initial segment of $T_{n+1}\langle\Phi',\delta'_a\rangle$, and so of $T_k\langle\Phi',\delta'\rangle=D(\Phi',\gamma')$, by (Init) for $T_k$ and $n+1\le k$.

(Ext): in the case $f=o$ this is the definition. In the case $f=k(g)$ use (Ext) for $\mu_k(\varphi,g)$. In the case $f=\iota_k(g)$ use (Ext) for $\mu_{n+1}(\varphi,g)$.

(Fun): identities are clear. Let $f:\gamma\to\gamma'$ and $f':\gamma'\to\gamma''$, and let $\varphi:\Phi\to\Phi'$ and $\varphi':\Phi'\to\Phi''$ be the other parts. Only the points of $D(\Phi,\gamma)$ matter.

- $f=o$. Then $\mu_{n+1}(\varphi',f')$ agrees with $\mu_n(\varphi')$ on $T_n\langle\Phi'\rangle$ by (Ext). Use (Fun) for $n$.
- $f=k(g)$, $f'=k(g')$. Use (Fun) for $k$.
- $f=\iota_k(g)$, $f'=k(g')$. On $D(\Phi',\gamma')=T_k\langle\Phi',\delta'\rangle$ the second map is $\mu_k(\varphi',g')$. By (Ext) it extends $\mu_{n+1}(\varphi',g'_a)$. So on $D(\Phi,\gamma)$ the composite is $\mu_{n+1}(\varphi',g'_a)\circ\mu_{n+1}(\varphi,g)=\mu_{n+1}(\varphi'\circ\varphi,g'_a\circ g)$, by (Fun) for the target $(\Phi'',\delta''_a)$, which has smaller rank. This is the map for $\iota_k(g'_a\circ g)=f'\circ f$.
- $f'=\iota_k(g')$. Use (Fun) for the target $(\Phi'',\delta''_a)$ and $\iota_k(g')\circ f=\iota_k(g'\circ f)$.

If $f'=o$ then $\gamma'=0$ and $f=o$. So all cases are covered.

*Step $I$.* All facts are clear. Since $b<t_n$, we have $\beta_n(\Phi)<\ell_n(\Phi)$. So the last row is a proper subset of the numbers before it.

*Step $M$.* Let $m=m_a$, so $m+1\le n$. The code at place $a$ of $\Phi\cdot n$ is $(n;\gamma_a,\ldots)$. So for the step $\sigma_m=C$ we have
$$D((\Phi\cdot n)|m,\,(n;\gamma_a,\ldots,\gamma_{K_n-1}))=T_n\langle\Phi\rangle.\tag{3}$$
Hence $T_{m+1}\langle(\Phi\cdot n)|(m+1)\rangle$ is $T_n\langle\Phi\rangle$ followed by the constant $a$. By (Init) it is an initial segment of $T_n\langle\Phi\cdot n\rangle$.

For any frame $\Psi$ for $n$ let $e_a(\Psi)$ be the last point of $T_{m+1}\langle\Psi|(m+1)\rangle$. By (Ext), $\mu_n(\psi)$ sends $e_a(\Psi)$ to $e_a(\Psi')$ for $\psi:\Psi\to\Psi'$. We have just seen
$$e_a(\Phi\cdot n)=\ell_n(\Phi).\tag{4}$$
Since $b>e_a(0)$, the map $\mu_n(o)$ gives $\beta_n(\Psi)>e_a(\Psi)$ for every $\Psi$. For $\Psi=\Phi\cdot n$ this shows that the rows below $\beta_n(\Phi\cdot n)$ include all of $T_n\langle\Phi\rangle$. That is (Init) for $n+1$.

By (2) for $\eta_\Phi$, the map $\mu_n(\eta_\Phi)$ sends $\beta_n(\Phi)$ to $\beta_n(\Phi\cdot n)$. So all members of $S$ lie below the last point, whose number is $\beta_n(\Phi\cdot n)$. By (2) for $\varphi\cdot n$, the map $\mu_{n+1}(\varphi)$ has its values in $T_{n+1}\langle\Phi'\rangle$ and is strictly increasing.

(Ext): by (Ext) for $n$, $\mu_n(\varphi\cdot n)$ extends $\mu_{m+1}((\varphi\cdot n)|(m+1))$. By (3) and the case $f=n(\ldots)$ of step $C$, this map is $\mu_n(\varphi)$ on $T_n\langle\Phi\rangle$. (Fun) follows from $(\psi\circ\varphi)\cdot n=(\psi\cdot n)\circ(\varphi\cdot n)$.

*(Len).* A step $C$ or $I$ adds one point to a table of smaller rank. For a step $M$, $\ell_{n+1}(\Phi)=\beta_n(\Phi\cdot n)+1\le\ell_n(\Phi\cdot n)\le\rho_n(\Phi\cdot n)$. $\square$

## 6. What the rows look like

**Lemma 2 (the last row of a step $M$).** Let $\sigma_n=M(a,b)$, and let $y$ be the last row of $T_{n+1}\langle\Phi\rangle$. Then $yx=\mu_n(\eta_\Phi)(x)$ for $x<d_y$, and
$$d_y=\beta_n(\Phi),\qquad c_y=e_a(\Phi)<d_y,\qquad y(c_y)=\ell_n(\Phi).$$

*Proof.* The first two claims hold by definition. Let $m=m_a$. By (Ext), $\mu_n(\eta_\Phi)$ extends $\mu_{m+1}(\mathrm{id},\iota_n(\mathrm{id}))$. Below the last point $e_a(\Phi)$ this is $\mu_{m+1}(\mathrm{id},\mathrm{id})$, the identity. (If $\gamma_a=0$, it is $\mu_m(\mathrm{id})$, again the identity.) The point $e_a(\Phi)$ goes to $e_a(\Phi\cdot n)=\ell_n(\Phi)$ by (4). This is larger than $e_a(\Phi)$. $\square$

The last row of a step $I(b)$ has $S_y=[0,\beta_n(\Phi))$, so $c_y=d_y=\beta_n(\Phi)$. The last row of a step $C$ is inactive.

**Lemma 3 (names).** Let $\varphi:\Phi\to\Phi'$ be a morphism of frames for $n$, let $y$ be a point of $T_n\langle\Phi\rangle$, and put $y'=\mu_n(\varphi)(y)$. Then there are $k$ and a morphism $\xi:\Xi\to\Xi'$ of frames for $k+1$ such that

- $T_{k+1}\langle\Xi\rangle$ is the initial segment of $T_n\langle\Phi\rangle$ with last point $y$;
- $T_{k+1}\langle\Xi'\rangle$ is the initial segment of $T_n\langle\Phi'\rangle$ with last point $y'$;
- $\mu_n(\varphi)$ agrees with $\mu_{k+1}(\xi)$ on the points up to $y$.

*Proof.* By induction on the rank of the target. Since $T_0$ has no points, we can write $n+1$ for $n$. If $y$ is the last point of $T_{n+1}\langle\Phi\rangle$, take $k=n$ and $\xi=\varphi$. Let $y$ be another point.

For a step $I$ use the induction hypothesis for $\mu_n(\varphi)$. For a step $M$ use it for $\mu_n(\varphi\cdot n)$. For a step $C$ let the morphism be $(\varphi,f)$. If $f=o$, use $\mu_n(\varphi)$. If $f=k(g)$, use $\mu_k(\varphi,g)$. If $f=\iota_k(g)$, use $\mu_{n+1}(\varphi,g)$. The rank of its target $(\Phi',\delta'_a)$ is smaller, and the values in question lie in $D(\Phi',\delta'_a)$, which is an initial segment of $D(\Phi',\gamma')$, as shown in section 5. $\square$

The proof also computes $k$ and $\xi$: one follows the cases, and the rank of the target drops each time. When the lemma is used below, $k$ and $\xi$ are these computed values.

For $\varphi=\mathrm{id}$ the lemma says that each row of $T_n\langle\Phi\rangle$ is the last row of some $T_{k+1}\langle\Xi\rangle$ that is an initial segment.

## 7. The row law

**Lemma 4.** Every table $T_n\langle\Phi\rangle$ satisfies the row law.

*Proof.* Let $y$ be a row. By Lemma 3 it is the last row of some $T_{k+1}\langle\Theta\rangle$ that is an initial segment. If $\sigma_k=C$, row $y$ is multiplication by minimum. If $\sigma_k=I(b)$, row $y$ fixes all numbers below $d_y$. In both cases $xz\le x<d_y$ for $x,z<d_y$, so both sides of the law are $xz$.

Let $\sigma_k=M(a,b)$. Put $G=\mu_k(\eta_\Theta)$. So $yx=G(x)$ for $x<d_y=\beta_k(\Theta)$. Let $x,z<d_y$. We must show $G(xz)=G(x)\,G(z)$. Here $xz\le x<d_y$.

Apply Lemma 3 to $\eta_\Theta:\Theta\to\Theta\cdot k$ and the point $x$ of $T_k\langle\Theta\rangle$. It gives $j$ and $\xi:\Xi\to\Xi'$. So $x$ is the last row of $T_{j+1}\langle\Xi\rangle$, the number $x'=G(x)$ is the last row of $T_{j+1}\langle\Xi'\rangle$, and $G$ agrees with $\mu_{j+1}(\xi)$ up to $x$. The tables $T_k\langle\Theta\cdot k\rangle$ and $T_{k+1}\langle\Theta\rangle$ have the same rows below $y$, and $x'<y$. So row $x'$ is the row with this number in our table.

*If $\sigma_j=C$:* rows $x$ and $x'$ are inactive, and $G(\min(x,z))=\min(G(x),G(z))$ because $G$ is increasing.

*If $\sigma_j$ is a step $I$ or $M$:* Here $K_{j+1}=K_j$, so $\xi$ is also a morphism of frames for $j$. By (Ext), $G$ agrees with $\mu_j(\xi)$ on $T_j\langle\Xi\rangle$. By (2), $G(d_x)=G(\beta_j(\Xi))=\beta_j(\Xi')=d_{x'}$. Also $G(c_x)=c_{x'}$. For a step $I$ this holds because $c_x=d_x$ and $c_{x'}=d_{x'}$. For $\sigma_j=M(a',b')$ it holds because $\mu_j(\xi)$ sends $e_{a'}(\Xi)$ to $e_{a'}(\Xi')$. Now there are three cases.

- $z<d_x$. For a step $I$, $xz=z$. Since $G(z)<G(d_x)=d_{x'}$, also $x'G(z)=G(z)$. For a step $M$, $xz=\mu_j(\eta_\Xi)(z)$. This lies below $x=\beta_j(\Xi\cdot j)$, and there $G$ agrees with $\mu_{j+1}(\xi)$, which is $\mu_j(\xi\cdot j)$. By (Fun) and the commuting square (1),
$$G(xz)=\mu_j(\xi\cdot j)\bigl(\mu_j(\eta_\Xi)(z)\bigr)=\mu_j(\eta_{\Xi'})\bigl(\mu_j(\xi)(z)\bigr)=x'\,G(z).$$
- $z=d_x$. Then $xz=x$, and $x'G(z)=x'd_{x'}=x'=G(x)$.
- $z>d_x$. Then $xz=c_x$. Since $G(z)>d_{x'}$, we get $x'G(z)=c_{x'}=G(c_x)$. $\square$

## 8. End of the proofs

**The answers.** By (Init), $T_n$ is an initial segment of $T_{n+1}$. Let $\sigma_n=M(a,b)$ and let $y$ be the last row of $T_{n+1}=T_{n+1}\langle0\rangle$. Here $\beta_n(0)=b$ by (Fun). Let $e=e_a(0)$ be the number of the constant $a$ in $T_n$. By Lemma 2, $d_y=b$, $c_y=e$, and $ye=t_n>b$. So $y$ answers the request $(e,b)$. If $\sigma_n=I(b)$, the last row of $T_{n+1}$ is $[0,b)$ and answers $(b,b)$.

**Theorem 1.** Let $K$ be given. Begin with $\max(K,2)$ steps $C$. Then the table consists of inactive rows, and the constant $a$ is the number $a$. Then treat $b=1,2,3,\ldots$ in turn. For each $b$ take the step $I(b)$ and the steps $M(a,b)$ for all $a<K$ with $a<b$. Each step adds at least one row. So before $b$ is treated, there are at least $2+(b-1)>b$ rows, and the conditions on the steps hold. By Lemma 4 the union of the $T_n$ satisfies the row law, and it answers all requests in the theorem. For a finite set $A$ take $K$ larger than all its members.

**Theorem 2.** Begin with two steps $C$. Then work in stages $s=1,2,\ldots$. In stage $s$ let $t$ be the present length. First take $s\,t$ steps $C$. With empty frames a step $C$ adds exactly one row, so the new length is $t'=(s+1)t$. Then take all steps $I(b)$ with $1\le b<t'$ and all steps $M(a,b)$ with $e_a<b<t'$ that were not taken before, in any fixed order. Here $e_a$ is the number of the constant $a$, which never changes, by (Init). Let $A=\{e_0,e_1,\ldots\}$. Every request $(e_a,b)$ with $e_a<b$ and every request $(b,b)$ with $b\ge1$ is answered at some stage. In stage $s$ all numbers in $[t,t')$ belong to $A$. So $|A\cap[0,t')|\ge\frac{s}{s+1}t'$, and $A$ has upper density 1.

**Base theory and size.** The rank is a primitive recursive function of the list of steps, $n$ and $\Phi$. Give a table of rank $r$ the number $2r$, and a map with target of rank $r$ the number $2r+1$. By section 5 this number drops at each call in the recursion. So at most $2r+2$ calls are nested. Each call is made at arguments that are computed directly from the arguments before. Hence the tables and the maps are primitive recursive functions of the list of steps and of the frames and morphisms. Lemma 1 does not use the conditions on $b$. So these functions are defined for every list in which each step $M(a,b)$ has $a<K_n$, as section 3 asks. Where the definition makes no sense because a condition fails, take the value 0.

For a finite list of steps that satisfies the conditions, the facts proved by induction in sections 5 to 7 have the form "for all frames and morphisms of rank at most $r$, a decidable property holds". For Lemma 3 this is so because $k$ and $\xi$ are computed. By section 4 the quantifier even runs over a finite set with a primitive recursive bound. RCA₀ has induction for such statements. So RCA₀ proves the facts for all finite lists that satisfy the conditions.

Now take the infinite list of Theorem 1 or 2. That its first $n$ steps satisfy the conditions is a decidable statement about $n$, and it is proved by induction on $n$. If it holds for $n$, the facts hold for the first $n$ steps. They give the initial segments $T_0,\ldots,T_n$, and so the lower bound for $t_n$ that the condition on $\sigma_n$ needs. After this all facts hold for the infinite list.

The lists of steps are primitive recursive. In Theorem 1 this is clear, with $K$ as one more argument. So RCA₀ proves one sentence about all $K$. In Theorem 2 each stage is computed from the table before it. So the families are primitive recursive, and RCA₀ proves that they exist. For Theorem 2, whether $x\in A$ can be decided as soon as $t_n>x$. This completes the proofs. $\square$

By (Len), $t_n\le\rho_n(0)=V(0,\ldots,0,w_n)$. This is a tower of $K_n$ twos with $w_n=3\cdot2^n-2$ on top. So for a fixed $K$ the length after $n$ steps in Theorem 1 is bounded by an iterated exponential of fixed height.

**Example.** Let $\sigma_0=\sigma_1=C$ and $\sigma_2=M(0,1)$. Then $T_2$ has the inactive rows 0 and 1. The frame $0\cdot2$ is $((2;0,0),0)$. In $T_2\langle0\cdot2\rangle$ the gap before constant 0 contains $T_2$. So constant 0 is the point 2, constant 1 is the point 3, and there are four inactive rows. Hence $T_3$ has the rows $0,1,2$ and the last row $S_3=\{2\}$. This is the least answer to $(0,1)$ that section 7 of the source note gives.

## 9. Where the strength can lie

| first moved numbers | what is known |
|---|---|
| any finite set | free: RCA₀ proves ID$_A$ (Theorem 1, checked by a second reader, the same model as the writer) |
| some infinite sets, even of upper density 1 | free (Theorem 2, checked by a second reader, the same model as the writer) |
| all numbers from $m$ on | equivalent to ID over RCA₀, for every $m$ ([Theorem 2 of the source note](README.md#6-the-requests-that-carry-everything), checked by a second reader, the same model as the writer) |

So no finite number of first moved numbers gives back ID over RCA₀, unless RCA₀ proves ID.

The lower bound that the source note quotes says that ACA₀ with ID proves every $\Pi^0_2$ sentence that a certain theory $T\supseteq$ ZFC proves, in the uniform sense. Suppose that this bound holds and that $T$ is consistent. Then ZFC does not prove ID. For otherwise $T$ would prove the reflection statement, and with it its own consistency. In that case no finite set, and not the set of Theorem 2, gives back ID even over ZFC.

The corollary in section 1 says that one round of supply is free: all requests up to $n$ can be answered in one finite table. ID asks for more. The new numbers must themselves be served as first moved numbers. In the construction a new number is an active row or a copy of a constant, unless it is a constant itself. Codes exist only for the gaps before constants, so there is no way to answer a request that moves one of the other numbers first. This is the place where the proof does not give ID. Adding later constants, as in Theorem 2, does not repair this, because the numbers between the constants are still not served.

## 10. Checks by computer

[check_finitely_many_first_moved.py](check_finitely_many_first_moved.py) carries out the recursion of section 5. After each step it tests the row law in $T_{n+1}$ for all arguments, that the old table is an initial segment, and that the last row answers its request. These tests do not use the construction. After each step $M$ it also takes a random frame $\Phi$, tests the row law in $T_{n+1}\langle\Phi\rangle$, and tests what Lemma 2 says about $c_y$ and $y(c_y)$. A run stops when a table would get longer than 420 or when the calls are nested too deeply.

It ran for 16 seconds on 2027-01-01 and printed "all checks passed". There were 530 random lists of steps, with two to six constants at the start, and in 180 of them more constants were added later. Together they made 3,624 steps. Of these, 2,144 were of the kind $M(a,b)$, and 342 of those had $a\ge3$. The longest table had 231 rows. There were 1,334 tests with a frame that was not empty. 327 lists were stopped early. With four constants and the requests in the order $(0,1)$, $(0,2)$, $(1,2)$, $(0,3)$ the lengths are 6, 9, 11, 15. At the next request $(1,3)$ the program stops, because more than 3,000 calls are nested. It does not stop because of the length of the table.

With the two limits in the program raised to 12,000 nested calls and length 3,000, and nothing else changed, $(1,3)$ is answered too, and the length is 18. The program then stops at $(2,3)$. With three constants and the requests in the order $(1,1)$, $(0,1)$, $(2,2)$, $(0,2)$, $(1,2)$, $(3,3)$, $(0,3)$, $(1,3)$, the last rows are 3, 5, 6, 9, 11, 12, 16, 19. These are the numbers that [the note on three first moved numbers](three-first-moved.md) gives for its own construction. So in these cases the tables $T_n$ are not long. What grows fast is the number of nested calls and the length of the tables $T_n\langle\Phi\rangle$ on the way. In the run with four constants the longest of these has 324 rows.

These are checks of examples and not a proof.

## 11. What is not shown

- Nothing new is shown about ID itself. In particular there is no new upper or lower bound for it.
- It is not shown which infinite sets $A$ are free. Theorem 2 gives one kind of set, and the construction determines its complement. Nothing is claimed for a set that is given in advance and has an infinite complement. The smallest open sub-question I see: what is the strength of ID$_A$ when $A$ is the set of even numbers? It could be free, equivalent to ID, or in between.
- It is not shown that a set $A$ for which ID$_A$ gives back ID must contain all numbers from some point on.
- The bounds on the lengths are upper bounds only. Nothing is claimed about the growth that four first moved numbers force.
- In the family of Theorem 1, requests $(a,b)$ with $K\le a<b$ may have no answer.
- The remark in section 9 about ZFC rests on a lower bound that is itself partly a draft.

Section 7 of [the note on three first moved numbers](three-first-moved.md) left two things undecided: whether the nested copies of a gap come to an end, and whether the growth is primitive recursive. In the construction given here the nesting ends, by Lemma 1, and the growth is primitive recursive. The Observation in that section is not affected.

## 12. Changes after review

Written by Claude (claude-opus-5-6) on 2027-01-01, in a separate job that combined the two reports. It wrote neither the first text of this note nor the reports. Both readers gave the verdict "holds as written" for Theorem 1, the corollary and Theorem 2. Their remarks are answered here. The label in brackets is the report and the number of the finding.

1. **A false conclusion in section 10, withdrawn** (b1). The first text said that the request $(1,3)$ with four constants goes beyond the limits of the program, and that the tables therefore seem to be much longer than necessary. This is false. The program stopped because of the depth of its calls. Row 17 answers this request, and with three constants the lengths agree with the earlier construction. This job ran the program again with raised limits and found the numbers of report b. No proof used the withdrawn sentence, and nothing else depended on it.
2. **A false sentence about the recursion in sections 5 and 8, corrected** (a2, b2). The first text said that all calls have smaller rank. This is false for the last point of a map, which is read off from a table of the same rank. The repair is to define the tables before the maps at each rank. The number that drops is then $2r$ for tables and $2r+1$ for maps. What depended on the false sentence was that the definition is sound and that the calls have bounded depth. Both hold with the corrected order. The order in which the four facts are proved is now stated as well.
3. **The list of steps** (a3, b3). The first text said without argument that $T_n$ depends only on the steps before $\sigma_n$. The argument is now in section 5. Section 8 now says how the induction on the rank and the induction along the infinite list fit together in RCA₀.
4. **Why the induction statements are decidable** (a1, b4). Lemma 3 says "there are $k$ and $\xi$". It is now said that its proof computes them. Section 4 now shows that there are only finitely many frames and morphisms of each rank, with a primitive recursive bound.
5. **Status.** It stays draft. Both readers regarded items 2 to 4 as matters of wording. But they correct a false sentence inside a proof and add short arguments, and no second reader has read the new passages. A reading of sections 4 to 6 and of "Base theory and size" in section 8 is enough to settle this.

No definition, statement, table or map was changed. The program is the one that both readers ran.

## 13. Changes after a further reading

Written by Claude (claude-opus-5-6) on 2027-01-01, in the job that wrote [report c](../../../reviews/four-first-moved/review-c.md). That job wrote no earlier part of this note. It read sections 4 to 6 and "Base theory and size" line by line, and then the whole note, before it opened the earlier reports. The verdict is "holds as written" for Theorem 1, the corollary and Theorem 2. Every gap that reports a and b named is closed in the present text. The reader is the same model as the writer and the first two readers.

1. **Status.** The status line, the labels of the three results and the table in section 9 now say "checked by a second reader". Item 5 of section 12 describes the time before this reading.
2. **Two half sentences in section 8.** The steps of one stage in Theorem 2 are taken in any fixed order. The tables are defined for every list in which each step $M(a,b)$ has $a<K_n$, which section 3 asks for anyway.

No definition, statement or proof was changed.
