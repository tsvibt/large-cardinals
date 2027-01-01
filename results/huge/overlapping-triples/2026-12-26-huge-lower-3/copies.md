> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-3/copies.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# What one crossing does to a family of hidden labels

[Principle P][P] · [Earlier decoder][decoder] · [Five-mark check](copies.py)

A crossing $x:p\to q\to r$ can double a family of labels without changing their visible action. The two families share a reset state. A nonidentity multiplier in the earlier block resets the later family, while a multiplier in the later block fixes the earlier family pointwise. Within either family, multiplication can still simulate a whole smaller table's action.

Here is the quantitative version. Take $t\ge3$, $m\ge1$ and a witness to $P(t+m+4)$. In a subalgebra, after identifying labels indistinguishable by all term tests, there are $2^m$ ordered subalgebras $D_i$, each witnessing $P(t)$, and $2^m$ sets $X_i$ of labels **all with mask $(0,R)$**. The $X_i$ meet pairwise in just one label $o$. For $a\in D_i$ other than the identity and $z\in X_j$,

$$
a*z =
\begin{cases}
o & i<j,\\
\text{an element of }X_i & i=j,\\
z & i>j.
\end{cases}
$$

In the middle case, $X_i$ maps onto the monoid of left translation words on $D_i$, with $a$ acting by composition on the left. Two right multiplications evaluate a coded word at any given input. This includes products discernible only as labels. The action need not distinguish two multipliers with identical left rows.

The count $2^m$ can be increased to a **tower** using the extra crossings produced by the marked levels. The resulting counts for $m=1,2,3,4$ are $2,4,16,65536$. See the end of §3.

These conclusions apply to actual labels in the indicated quotient. Every distinction there also distinguishes representatives in the original table. The mask is computed on the subalgebra's levels. Equalities in the quotient need not hold between arbitrary original representatives.

## 1. Making cuts canonical

Use the [action rules][rules] for a finite left-distributive table with $e*y=y$, $y*e=e$ and total preorder $a\le b$ iff $L_a^3(b)=e$, where $L_a(y)=a*y$. Write $d$ for level, with $d(e)=\infty$. A word $F$ in the translations is an endomorphism with $F L_a=L_{F(a)} F$. Its action on levels is strictly increasing until saturation. Each $L_a$ fixes levels below $d(a)$ and strictly raises every ordinary level from there on. The mask lists its outputs before saturation. For $d(v)=j$, the map $L_v^3$ cuts levels at $j$, fixing earlier levels and killing the rest. Its action on an element below $j$ clips the mask to outputs below $j$. In fact transport determines the action on every input below $j$, and some such input already saturates since the element moves its own level.

Identify two labels if every one-variable term with parameters gives the same test for equality to $e$ on them. This is a congruence by substitution, with singleton class of $e$. It preserves levels since comparison is one such test. This is the term formulation of the critically maximal congruence in [Van Name, Theorem 2.53][VN]. We give the cut argument explicitly.

Suppose $d(v)=d(v')=j$. Then $L_v^3(y)$ and $L_{v'}^3(y)$ are identified for every $y$. These pairs have equal levels. Applying any left translation gives another such pair by transport. On the right, multiplying both terms by $z$ gives the same kind of pair with $y*z$ in place of $y$, unless both were $e$, when the results coincide. Indeed a nonidentity clipped element $b=L_v^3(y)$ kills $v$, so $L_b L_v=L_b$ and $b*z=b*L_v^3(z)=L_v^3(y*z)$. The pairs and equalities thus pass every test, handling repeated occurrences of the variable one at a time.

In the quotient write $U_j=L_v^3$ unambiguously, $U_\infty=1$ and $A_j=U_j[A]$, where $A$ is the table after reduction. For $i\le j$,

$$
U_i U_j=U_j U_i=U_i,\qquad F U_i=U_{F(i)} F.
$$

The first product follows because $U_i$ kills a multiplier at $j$, the second by transport when $i<j$ and idempotence when $i=j$. An element $a$ at or above $j$ acts as the identity on $A_j$ since $L_a U_{d(a)}=U_{d(a)}$ by $L_a^4=L_a^3$. A nonidentity element of $A_j$ kills every element at or above $j$ by clipping.

## 2. One crossing, then a chain

For $x:p\to q\to r$, meaning $d(x)=p$, $x(p)=q$, $x(q)=r$, use the inclusion and $L_x$ to send $A_q$ into $A_r$. Transport gives $L_x U_q=U_r L_x$. The key identity is

$$
\boxed{U_q L_x=U_p.}
$$

Indeed $U_q(x)$ has the cut mask at $p$, hence its square is $e$ and its left translation is idempotent, equal to its own cube $U_p$. Apply transport and $U_p U_q=U_p$. Thus the new copy projects onto the old one by **cutting back to the common prefix at $p$**.

Take a chain $q_0<\cdots<q_m$ with witnesses $x_j:p\to q_j\to q_{j+1}$. Start a list with the identity map. At step $j$ append the maps $L_{x_j}F$ for the current list of $F$, in order. Write $F_i$ for the final list, indexed from 0. For $i<l$ take the last step at which their choices differ. Just after that step the earlier image lies in $A_{q_j}$, while the later one projects there by $U_p$. Every step fixes $A_p$ pointwise and preserves projection onto $A_p$. If $G$ is the remaining common composition, transport gives a separating cut $s=G(q_j)$ with

$$
U_s F_i(y)=F_i(y),\qquad U_s F_l(y)=U_p y \qquad(y\in A_{q_0}).
$$

The cut stays finite since each subsequent map keeps the preceding cutoff visible. This proof needs no injectivity of $G$ on labels. Each $F_i$ acts strictly increasingly on the levels below $q_0$ and keeps them visible.

Let $D$ be any subalgebra of $A_{q_0}$ at levels at least $p$, containing $e$ and an element at $p$. Put $D_i=F_i[D]$. Their proper levels are disjoint and ordered by the separating cuts. Any marked configuration in $D$ survives in each $D_i$ by transport. For $i<l$, each nonidentity member of $D_i$ kills $D_l$, and every member of $D_l$ fixes $D_i$ pointwise.

Let $v\in A_{q_0}$ and let $X$ be its orbit under left translations from $D$, including the empty word. Every member projects to $o=U_p v$, and $o$ itself occurs by cubing a translation at $p$. Put $X_i=F_i[X]$. For $i<l$ the separating cut fixes $X_i$ and sends $X_l$ to $o$, proving the intersection statement. For $a\ne e$ in $D_i$ we have $L_a U_s=L_a$, so $a*X_l=\{o\}$ since $a$ fixes $o$. The reverse action fixes $X_i$ pointwise. Within a block the action is transported by the endomorphism $F_i$.

### A single multiplier transfers a whole block of states

Let $v_j=U_{q_{j+1}}(x_j)$, the crossing clipped just at its endpoint. Then **one left multiplication**, simultaneously for every $y\in A_{q_0}$, gives

$$
v_j*F_i(y)=
\begin{cases}
F_{i+2^j}(y)& i<2^j,\\
U_p y& i\ge2^j.
\end{cases}
$$

Indeed $L_{v_j}=U_{q_{j+1}}L_{x_j}$ by clipping, and $L_{v_j}=L_{v_j}U_{q_j}$ since $v_j$ kills level $q_j$. The earlier images lie in $A_{q_j}$, so on these the original crossing and its clip have identical products, landing in $A_{q_{j+1}}$. For a later image, let $k\ge j$ be its last selected step. Then $U_{q_j} L_{x_k}=U_{q_j}U_{q_k} L_{x_k}=U_p$, proving the second line.

Thus $v_j$ sends each of the first $2^j$ state sets onto its counterpart in the next $2^j$ sets and resets the rest. It transfers the corresponding subalgebras in the same way, killing the later ones. This is a surjective map onto each target. Distinct source labels may merge. Different steps use different multipliers, consistent with the bound $F^4=F^3$ for any one left word.

## 3. All these states can share one mask

Work in the subalgebra generated by $e$ and one witness for each consecutive marked triple, then make the reduction of §1. By the [adjacency lemma][rules] it keeps every triple and its first three levels are the first three marks, numbered 0, 1 and 2. Let $R,S$ be the last two marks. As in the [earlier decoder][decoder], take

$$
c:0\to1\to2,\qquad b:1\to R\to S,\qquad
J=b(2),\qquad u=U_J b,\qquad w=u*c.
$$

Here $u$ has mask $(0,R)$ and $w=U_J(b*c)$ since $u$ kills the cut multiplier at $J$. The action of $b*c$ takes 0 to $R$ and $R$ to $J$, so $w$ is visible precisely below $R$. In $H=w[A]$ the marked images strictly above $R$ therefore number $t+m+1$. Use the first $t$ of these as the marks of $D$, calling the first $p$. Take the last $m+1$ as $q_0,\ldots,q_m$. Their crossings based at $p$ exist in $H$ by transport. Choose

$$
D=\{a\in H\cap A_{q_0}:d(a)\ge p\},\qquad
v=U_{q_0}u,\qquad w'=v*c=U_{q_0}w.
$$

The required witnesses for $D$ are obtained by clipping in $H$ at $q_0$, using an element of $H$ at that level. Also $D\subseteq w'[A]$, because $U_{q_0}w$ as a label acts by $U_{q_0}L_w$ by the clipping calculation in §1.

For any word $K$ of multipliers at or above $p>R$, the label $K(v)$ still has mask $(0,R)$ by transport at inputs 0, 1 and 2. Moreover

$$
(K(v)*c)*y=K(w'*y).
$$

For a single step $a$ this follows by moving $a$ outside each product. In detail, $(a*v)*a=e$ since $a*v$ kills level 2, so $(a*v)*c=(a*v)*(a*c)=a*(v*c)$. The label $w'$ kills level $R$, as does $a*w'$ by transport. The same calculation moves $a$ past the next argument. These two saturation properties persist, proving the word version.

Apply this with $K=F_i M$ where $M$ is any left word on $D$. The code $F_i M(v)\in X_i$ evaluated by $c,y_b$ with $w'*y_b=b\in D$ returns $F_i M(b)$. This is exactly the value at $F_i(b)$ of the corresponding word with multipliers in $D_i$. The evaluated function on $D_i$ depends only on the code, since each input has a chosen lift and the word calculation works for every lift. Every such word occurs, and acting on a code composes its function on the left. The reset state represents the constant $e$ function. The identity word is distinct from it in every block.

### Reading the endpoint that clipping erases

Choose a single $a_0\in D$ at level $p$ and $y_0$ with $w'*y_0=a_0$. The fixed readout $\phi(z)=d((z*c)*y_0)$ satisfies $\phi(K(v))=K(p)$. Every original crossing $x_j$ therefore gives four labels with the very same mask. Their readouts under repeated left multiplication are

$$
p\ \longrightarrow\ q_j\ \longrightarrow\ q_{j+1}\ \longrightarrow\ \infty.
$$

The clipped multiplier $v_j$ gives the very same first product $x_j*v$ and then immediately returns the reset $o$. This is an exact location of the extra information a genuine crossing supplies beyond the block transfer. The second action still has to reach a proper endpoint. The test does not depend on $j$.

### More blocks from the same marks

The argument used only a chain starting at $q_0$ based at $p$, so use the [longer chain construction][rules] on $p,q_0,\ldots,q_m$. Start at the last two marks with the first as base and the second as the only point, a chain of length zero. Dropping the base $a$ to its predecessor $b$ changes a chain of length $l$ to one of length $2^l$. Indeed start with the two points $a$ and the old first point, witnessed over $b$. For each old step append the image of the entire chain built so far under that step's witnessing translation at $a$, identifying the common endpoint. It fixes $b$ and sends the current first and last points to the old step's two endpoints, so all steps survive. The final chain over $p$ still starts at $q_0$.

Thus with $l_0=0$ and $l_{j+1}=2^{l_j}$ we have $l_m$ steps, hence $l_{m+1}$ blocks. Each block has at least as many states as there are levels of $D_i$, including $\infty$, since different first moves give different actions and the identity fixes all levels. Only the reset is shared. The point of the bound is that all these actions coexist with the stated rule for multiplication across blocks.

## 4. Nine labels in the five-mark example

The cut and orbit argument of §2 works separately from the sufficient mark count in §3. In the [2,932-element example][five], take $c=131065$, $b=131042$, $h=(b*c)*b$, $v=h*(U_4 b)=131050$ and $p=4$. Then $o=131066$. Use the successive crossings at 4 with endpoints $5,6,8,16$ and witnesses $130960,130608,240$. Starting at each indicated $q_0$, take all of $A_{q_0}$ from level 4 up as $D$.

| Starting cut | Size of $D$ | Number of blocks | Non-reset labels per block | Values of $d((z*c)*b)$ by block |
|---|---|---|---|---|
| 5 | 2 | 8 | 1 | $4,5,6,7,8,9,10,11$ separately |
| 6 | 4 | 4 | 2 | $4$–$5$, $6$–$7$, $8$–$9$, $10$–$11$ |
| 8 | 15 | 2 | 4 | $4$–$7$, $8$–$11$ |

In all three cases the same nine labels of mask $(0,2)$ appear, including the reset with readout $\infty$.

**The endpoint alone loses a distinction.** Let $x=130608:4\to6\to8$ and $y=240:4\to8\to16$. On $v$ we get the exact equality $x*(x*v)=y*v=130810$, with readout 8. On the next hidden label $z=130960*v=131034$, with readout 5, the two operations diverge. We get $x*(x*z)=o$ but $y*z=130554$ has readout 9. Thus copying a crossing's second endpoint by the next crossing's first move works on the seed and fails even on the next member of the very same mask.

The [checker](copies.py) tests every action between blocks and the common readout on the original labels. Run it with the directory containing [probes.py][probes] and its sibling check.py as the argument. These examples test the cut law and orbits. The full decoder in §3 uses more marked levels.

**Limit.** Inside the union of the ordered subalgebras there is no crossing from one block to two levels of a later block. The outer crossings in §2 supply the interaction. Reconstructing such crossings from the smaller actions would require additional structure. This gives neither a general construction of P nor a consistency consequence.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
[rules]: ../2026-12-26-huge-lower/README.md
[decoder]: ../2026-12-26-huge-lower-2/README.md
[VN]: https://arxiv.org/pdf/1812.02761#page=32
[five]: ../2026-12-26-huge-elementary-2/README.md
[probes]: ../2026-12-26-huge-elementary-2/probes.py
