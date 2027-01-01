> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-lifting.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Extending the four-answer construction

Research note · 26 December 2026 · Follows [DD-cut-criterion.md, §5](DD-cut-criterion.md)

**The arbitrary-pass problem remains open here.** I obtained a general step for extending a fixed family of masks by a whole interval. It gives the minimum space needed for the next Laver level, or a proof that no amount of space suffices. The step allows new masks. It preserves the previous family exactly under clipping. It can also keep the original starter.

Here are the concrete consequences.

- If the orbit begins $0\to1\to2\to c$ and survives a fourth pass, **any** of the four-answer constructions chosen on the full board extends to level six with the same starter. The earliest possible next mark has a closed formula.
- Under those same hypotheses, if the intermediate mark $v$ is 3, the construction extends through **level nine** with the same starter. This includes every case $c=4$. Four extra levels still see only three orbit passes.
- A three-pass starter beginning $(1,3,4,6)$ obstructs **every** level-six representation even after changing the answers and allowing arbitrary new masks. A complete three-pass example exists. Whether that prefix can occur with four surviving passes is a separate question.
- Remaining inside the given board is an additional requirement. A second example isolates this distinction.

The finite calculations are reproducible with the companion file [`check-dd-lifting.py`](check-dd-lifting.py). The parameterized proofs are below.

## 1. The object being extended

A mask of width $w$ lists a subset of $[0,w)$ in increasing order, indexed from zero. At and beyond its length it outputs the marker $w$. Write $\delta f$ for its first moved input, default $w$, and $P_t$ for the list $(0,\ldots,t-1)$. Products apply the right factor first. Clipping to width $u$ drops all list entries at least $u$. This respects products since masks are inflationary.

A DD answer $d=a\triangleright b$ satisfies $da=ab$ and $\delta d=a(\delta b)$. A complete board supplies an answer to every ordered pair. DD asks for such finite boards with a starter $h$ moving zero and $h^k(0)$ visible for arbitrarily large $k$. LT asks for unbounded periods of the first row of the classical Laver tables.

Use the classical table of level $n$ with $N=2^n$ tags, zero standing for the last row. Write $i\star j$ for application, $i\cdot j=i\star(j+1)-1$ cyclically for composition, $\nu(0)=n$ and $\nu(i)=v_2(i)$ otherwise. Its masks are

$$
J_i(q)=\nu(i\star 2^q),\qquad 0\le q<n.
$$

We use the finite identities $J_{i\cdot j}=J_iJ_j$, $\delta J_i=\nu(i)$, $(i\star j)\cdot i=i\cdot j$ and $\nu(i\star j)=J_i(\nu(j))$. List length is the logarithm to base two of the row period. Projection is reduction modulo half the table size and clipping the masks by one position. For background see [Dougherty and Jech, §§3–4](https://arxiv.org/pdf/math/9209202) and [Hu, §3](https://hexagonmath.org/pdf/2612.03816v1). No unboundedness hypothesis is used for these identities.

A **representation** at width $w$ has marks $0=\phi_0<\cdots<\phi_{n-1}<\phi_n=w$ and masks satisfying

$$
F_0=P_w,\quad F_iF_j=F_{i\cdot j},\quad
\delta F_i=\phi_{\nu(i)},\quad F_i(\phi_q)=\phi_{J_i(q)}.
\tag{1}
$$

We prescribe $F_1$ to be the clipped starter when specified. These equations imply every DD square with the answer tagged $i\star j$. Thus even if we leave the original board, the resulting masks form a complete board. The earlier cut calculation also allows multiple representatives per tag. Equation (1) is a stronger target.

If the starter survives $k$ passes in (1), $J_1^k(0)<n$. Its first $k$ orbit inputs are distinct and in the list domain, so the row period is at least $2^k$. To get DD $\Rightarrow$ LT by this method we need success through unboundedly many **passes**.

### Starting family at level five

Write the orbit $0\to a\to b\to c$. Choose the four answers on the complete board and then clip at $w=c+1$. Keep

$$
r=h\triangleright h,\qquad g=r\triangleright h,\qquad
q=g\triangleright h,\qquad u=q\triangleright q.
$$

Put $v=g(a)$. The marks are $0,a,b,v,c$, with $b<v<c$. The tags $1,2,3,4,8,16$ have masks $h,r,g,q,u,P_c$. For any tag compose the factors among $16,8,4$ appearing in its binary expansion in descending order and append its positive remainder modulo four as one factor. Section 5 of the preceding note proves (1), including all unmarked inputs. In particular $q(b)=v$ and $q(v)=c$.

## 2. A sharp sixth mark for $a=1,b=2$

Assume $h(c)$ visible. Keep **all** the old masks clipped at $c+1$. Define

$$
d=q(v-1),\qquad \boxed{T_{\min}=c+d-v+1}.
\tag{2}
$$

The least possible new mark of a level-six extension is exactly $T_{\min}$, even with the original starter prescribed through this mark. Here and in §3 the extended masks need not belong to the input board.

**Necessity.** At level six $4\cdot4=44$, and tag 44 is tag 12 cut below the new mark $T$. In detail, $32\cdot12=44$ and mask 32 is $P_T$ by (1) and idempotence. If $Q=A_4$, then $A_{12}(v)=T$, so

$$
Q(d)=Q^2(v-1)=A_{12}(v-1)<T.
$$

Since $Q(v)=c$ and $d\ge v$, strict increase gives $Q(d)\ge c+d-v$.

**Room supplied by DD.** Use the answers chosen before clipping. A choice made only after clipping need not answer the same pair upstairs, so the distinction matters here.

Put $f=h\triangleright g$ and $z=f\triangleright h$. With $H=h(v)$, the equations give

$$
f(0)=0,\quad f(1)=c,\quad f(2)=H,\quad z(0)=c,\quad z(c)=H.
$$

Thus $H\ge 2c$. Since $d<c$, (2) gives $T_{\min}<H$. The construction below works whenever $h(v)>T_{\min}$, including if $h(v)$ is still invisible in a prescribed extension.

**Construction.** Write $T=T_{\min}$. First extend the old level five to width $T$ without adding a mark, keeping $0,1,2,v,c$. Use $B_0=P_T$, $B_1=h$ clipped at $T$, and keep the other old lists with just these additions, in increasing input order.

| Tag | New entries appended to its old list |
|---|---|
| 3 | $c+t-2$ for $3\le t<v$ |
| 4 and 8 | $c+t-v$ for $v<t\le d$ |
| 12 | $c+q(t)-v$ for $3\le t<v$ |

Here $q(2)=v$ gives $d\ge 2v-3$, so all displayed lists fit. The six old generators at $c+1$ are $(1,2,c)$, $(0,2,c)$, $(2,v,c)$, $q$, $(0,1,\ldots,v-1,c)$ and $P_c$, respectively.

To verify products, it suffices to check the six old right generators. In the classical level-five table, the complete list of pairs with positive left tag and one of those right generators whose product tag has a potentially changed list is

$$
(i,8),(i,16)\quad(i=1,3,12),\qquad
(i,4),(i,16)\quad(i=4,8).
$$

All added outputs are at least $c+1$, beyond every positive left list's domain. For left tags $1,3,12$ the new inputs lie in $[3,v)$. Of the six right lists only 8 and 16 hit this interval and they fix it. The corresponding products retain the left tag. For left tags 4 and 8 the new inputs lie in $(v,d]$. Only 4 and 16 hit this interval. Tag 16 fixes it and the products with 4 both give precisely the extended list 12. This accounts for every change, including the changed target lists. The marked actions and first moves persist.

Now set $A_0=P_{T+1}$ and $A_{32+i}=B_i$ as unchanged lists for $0\le i<32$. For positive low tags append $T$ to $B_i$ exactly for

$$
D=\{3,12,15,16,17,18,19,20,23,24,27,28,29,30,31\},
$$

and also to tag 1 if $T$ occurs in $h$. This is the required level-six family.

For verification, $D$ is exactly the set of positive low tags gaining output 5 in the classical lift. Inspection of the old words with the additions above gives $|B_i|=\phi_{|J_i|}$ for $i\in D$, where $J_i$ is at level five. Whenever $B_j$ hits a visible mark its input is marked, as is seen on the six generators and hence on products. The one-position rule of §4 therefore reduces to the classical product rule for the bits of $D$. If tag 1 also grows, the new input lies in $[3,v)$, hit only by right generators 8 and 16, which preserve tag 1. No other positive left factor can have product tag 1. This verifies the extra bit as well. The change is at an unmarked input, preserving (1). This proves (2).

## 3. Four more levels when $v=3$

Keep $a=1,b=2$ and now suppose $v=3$. The given four answers are entirely determined below $c+1$. Write $H=h(3)$. The estimate just proved gives $H\ge 2c$. An extension to level nine exists at width $H+1$ with marks

$$
0,1,2,3,c,c+1,c+2,c+3,H.
\tag{3}
$$

This keeps $h$ exactly through $H$. It uses the available space in two intervals simultaneously.

**General rule for gaps.** For any classical level let $m_q=\phi_{q+1}-\phi_q-1$ count the positions after mark $q$ before the next mark or marker. On each nonempty gap choose whether a tag $i$ sends the positions to the gap after $J_i(q)$ preserving their offsets, or saturates them all. Denote the first choice by $E_i(q)=J_i(q)$ and the second by $E_i(q)=\bot$. All maps fix $\bot$. These conditions suffice for (1).

1. The identity keeps each gap. A preserved gap needs $J_i(q)<n$ and $m_{J_i(q)}\ge m_q$.
2. If $J_i(q+1)$ is visible, preserve the gap. Also preserve it if $q<\nu(i)$, to keep the first move exact.
3. $E_{i\cdot j}(q)=E_i(E_j(q))$ on every nonempty gap.

Indeed the first two conditions give increasing lists with the right first moves, and the last gives products on every extra input. With the marked actions prescribed these conditions are also necessary within this particular form of interpolation. They can be solved by forward implications. For a product to preserve a gap both factors must preserve the respective gaps, and the two preservations together force the product.

**Two gaps in (3).** The only possibly nonempty gaps follow indices 3 and 7. They have sizes $c-4$ and $H-c-4$ respectively. The second is at least the first. For $p\in\{3,7\}$ and $f=J_i$ use

$$
E_i(p)=
\begin{cases}
f(p)&p<|f|,\ f(p)\in\{3,7\},\ f(p)-f(p-3)=3,\\
\bot &\text{otherwise}.
\end{cases}
\tag{4}
$$

This keeps a gap when the preceding four classical positions map to four consecutive positions ending at 3 or 7. In particular the gap after 3 can be copied into the one after 7. If a gap is empty, its rule can be ignored. No active gap is sent to an empty one.

The companion file verifies condition 2 and all $2\cdot512^2$ instances of condition 3 by the classical recursion, independently of $c,H$. The first-move clause also follows directly from (4) since a tag fixing through $p$ fixes its preceding three inputs. This finite verification proves the parameterized claim. Tag 1 has list $(1,2,c,H)$, and clipping at $c+1$ gives exactly the six generators of §1, hence the entire old family. Clipping successively at the intermediate marks gives the intervening levels by §4.

For $v=3$ the condition $H\ge2c$ is also necessary at level nine with these initial marks. Tag 15 sends 0 to $c$ and $c$ to $H$. Its strict increase gives the bound. The two extra DD answers $f,z$ in §2 supply precisely this inequality.

## 4. An exact extension step at every level

Let $F$ satisfy (1) at width $w$. We want to keep the old marks, add a new mark $T\ge w$, move the marker to $T+1$ and preserve every old list when clipped at $w$. Write $\circ$ for composition at the new level and $A$ for the desired masks. For any list $a$, write $[a]_u$ for its list of outputs below $u$.

### Why it suffices to look one level ahead

The classical tag $2^m-2^n$ at level $m>n$ acts by left multiplication as

$$
i\longmapsto 2^m-2^n+(i\bmod 2^n).
$$

This follows from the row formula for the cut tag. Its representing mask is $P_{\phi_n}$ since it is idempotent with first move $\phi_n$. An increasing mask with an actual moved output below the marker cannot be idempotent at its first move. Thus clipping below or at $\phi_n$ identifies all lifts of each residue. Clipping at any width after exactly $n$ visible marks gives (1) at level $n$ by projection. This justifies testing a proposed extension one mark at a time.

For a single step this forces

$$
A_0=P_{T+1},\qquad A_N=P_T,\qquad A_{N+i}=[A_i]_T\quad(0<i<N).
\tag{5}
$$

Every low positive $A_i$ has length at most $\phi_{n-1}+1\le w$. Indeed it already moves the last old mark, sending it to $T$ or the new marker. Consequently the value of $A_iA_j$ depends on the right factor only through $F_j$, for $0<i,j<N$. All new right outputs are too large to serve as visible inputs of $A_i$.

The old positive tags generate under composition from those admitting no expression $k=i\cdot j>i>0$. Call the latter generators. To see generation, reduce $j$ in a strict decomposition modulo the row period of $i$. Its remainder $r$ is positive and $i\cdot r\ge i+r>r$ by strict increase within one period. Induct on $k$.

It suffices to check low positive left factors against those old right generators. In fact the upper-left products follow by clipping at $T$ using $ (N+i)\circ j=N+(i\cdot (j\bmod N))$, with the cut itself handled by (5). For a word of low right generators, multiply successively on the right. As a new-level tag this word may represent the upper lift of the intended residue. Both the product of its masks and the intended right factor have the same clip at $w$. Positive low left masks cannot distinguish them, and their new-level classical row periods divide $N$, so the target tags agree too. Right multiplication by $N$ is automatic for low positive tags. This argument works also for a step with no new mark, using the old table alone.

### Adding only one position

Take $T=w$. A low positive tag either keeps its list or appends $w$. Write $b_i$ for the bit saying it appends, and set $b_k=0$ for upper tags. The entire product condition for low positive tags is

$$
\boxed{b_{i\circ j}=b_i\,[\,|F_i|\text{ occurs in the list }F_j\,].}
\tag{6}
$$

Indeed the only way to gain an output is for the old right list to hit the first unused input of the left list. All previous visible outputs are already correct. The upper lists in (5) stay unchanged. For a width increment without a new mark, use the old composition table instead, with no upper tags.

At each tag discard any choices with the wrong marked values, first move or prescribed starter. If membership is required, also discard masks absent from the actual board clipped at $w+1$, including any unavailable fixed masks. The remaining system consists of bit equalities and constants. An extension exists exactly when each equality component allows a common bit. One can search over the free components and whether to insert a mark at each successive position. This gives an exact finite test for representations on a given clipped board, without any assumption that a particular path extends indefinitely.

A useful sufficient condition without board constraints is as follows. Let $D_n$ consist of the positive low tags whose classical list gains output $n$. Assume the preimage of every visible mark under every $F_j$ consists of marks, and $|F_i|=\phi_{|J_i|}$ for $i\in D_n$. Then setting $b_i=[i\in D_n]$ works. For these left tags the hit test is the classical one by reflection of marks, and for other left tags its right side vanishes. Thus (6) follows from the classical equations themselves, and the length assumption gives the marked values.

### Crossing a whole interval at once

This version allows arbitrary new masks. For fixed $T$ it can prescribe the starter throughout. For a free starter it computes the minimum possible $T$.

For $0<i<N$ and $|F_i|\le t<w$ introduce two truth values

$$
X_{it}=[A_i(t)<T],\qquad Y_{it}=[A_i(t)\le T].
$$

Entries earlier than $|F_i|$ are already fixed. Both variables are false beyond the input range $t\ge w$. Impose

$$
X_{it}\Rightarrow Y_{it},\qquad
Y_{i,t+1}\Rightarrow X_{it}.
\tag{7}
$$

Thus a new list segment consists of some interior entries, optionally followed by $T$, and then only the marker. At an old marked input formerly invisible force $X=0$ and set $Y$ to one exactly if the classical new image is $n$. The new mark is automatically sent to the marker by low positive tags. A prescribed starter gives constants of both types, and pins exact interior values. Reject any disagreement with its old clip, or any visible starter input at or beyond $w$.

For every tested product put $k=i\circ j$, $r=k\bmod N$. Here $r=i\cdot j>0$. At each $|F_r|\le t<w$ put $u=F_j(t)$ with default $w$. Then impose

$$
\boxed{X_{rt}=X_{iu},\qquad
Y_{iu}=\begin{cases}Y_{rt}&k<N,\\ X_{rt}&k\ge N.\end{cases}}
\tag{8}
$$

The first equality also identifies the actual interior values whenever true. Indeed a high target clips away exactly $T$, while a low target keeps it. At an earlier input $t<|F_r|$ the old product already gives the final value. Beyond $w$ all these products saturate.

**Decision and construction.**

1. Start from forced truths and follow the implications and both directions of each equality. If a forced falsehood is reached, no extension exists. Set every other unforced variable false.
2. Identify the true $X$ entries by the first equalities in (8). Place a strict inequality from each such entry to the next interior entry in its row. Reject a directed cycle or unequal prescribed values on one identified class.
3. In topological order assign each class the least integer at least $w$ and strictly above its predecessors. Use its prescribed value if present, rejecting a value below this lower bound. Reject an assignment reaching $T$.
4. Use those values, append $T$ where $Y$ is true and $X$ false, and form the upper block by (5).

**Proof of exactness.** Every extension contains all the forced truths and satisfies every equality and strict inequality they induce. Extra true entries cannot remove any of these constraints. Hence the least closure and least integer assignment cannot fail if a solution exists. Conversely (7) makes the constructed lists increasing. The first equation of (8) and the identified values give the interior outputs exactly. The second equation handles the top output and marker, so every tested product holds. The fixed marks and first moves give (1).

With no prescribed starter the system of forced truths is independent of $T$. In the acyclic case the minimum $T$ equals $w$ plus the number of vertices on a longest strict path, taking zero for the empty graph. This optimizes just one step. Other choices at this step may be needed later.

## 5. Two different failures

### A starter obstruction, even with unlimited extra space

Suppose $h$ begins $(1,3,4,6)$ and a representation at some level $\ge6$ keeps these four values. Project to level six. The orbit forces $\phi_1=1,\phi_2=3,\phi_4=6$. Write $v=\phi_3$, $T=\phi_5$. The tag 4 mask sends $3\to v\to6$, so $6-v\ge v-3$, forcing $v=4$.

But at level six $12\cdot1=1\cdot2=13$. Evaluate the corresponding product at input 2. On one side

$$
A_{12}(h(2))=A_{12}(4)=T.
$$

On the other, $A_2(1)=3$ gives $A_2(2)\ge4$, and $h(4)$ is the marker at this level because $J_1=(1,2,4)$ and $4=\phi_3$. Thus $h(A_2(2))=T+1$. Contradiction. The proof makes no choice of $r,g,q,u$.

More generally **neither $h$ nor $A_2$ can hit $v$** at level six. Write $r=A_2$, $g=A_3$. If $r(t)=v$, use $12\cdot2=2\cdot2=14$ to get $T=r(v)$, impossible. If $h(t)=v$, then $h(r(t))=T$ by the preceding product, so $r(t)<v$. But $3\cdot2=1\cdot1=11$ gives $g(r(t))=h(v)=T+1$ while $g(v)=T$, again impossible. In particular the next step requires a common omission in two old lists.

The checker generates a complete board of 32 masks at width seven with this starter, verifies all pairs and checks the four-answer family. This is a three-pass example. **It does not establish that the obstruction survives a fourth DD pass.** It rules out inferring extendibility solely from the complete three-pass prefix. It also shows why even changing the early answers may be insufficient for this method.

### A board can lack required masks even when the equations fit

Start at width nine with $h=(1,2,4,8)$. For each pair fix the prefix before its forced first move, fill intervening gaps as early as possible, and stop after the last forced visible value. Close under these choices. The checker verifies all DD squares and obtains 116 distinct masks. At width six this board lacks the classical actions of tags 3 and 12, namely $(2,3,4,5)$ and $(0,1,4,5)$.

More decisively, a representation retaining the whole starter at width nine must have level nine. The marks through index 4 are forced to be $0,1,2,3,4$, so $h(3)=8$ is visible on a marked input. Classical tag 1 first has a visible image at input 3 at level nine. There are only nine available positions. Every mark is therefore fixed, forcing all 141 distinct classical masks. The board lacks 25 of them, with exactly tags 2, 3 and 12 missing among the composition generators. Section 3 constructs the extension in the unrestricted universe of masks. Again this example itself has only three surviving passes.

## 6. What remains for DD $\Rightarrow$ LT

A first question on actual four-pass boards is whether the common omission just proved necessary can always be arranged. The fourth pass provides constraints involving values above $c$ which were lost on clipping. For instance §2 uses two more DD answers at precisely this point. The example in §5 shows that any proof for arbitrary starters must exploit such constraints, change the starter, or weaken the representation target.

Even when every immediate step works, we need compatible choices through the next **orbit** point. From a representation clipped just after $h^k(0)$, strict marks imply that the classical $k$th iterate is exactly the last visible index. By projection this is the first classical level surviving $k$ passes. Thus an iteration with enough room forced by DD would yield LT. The one-step minimum gives no general guarantee of reaching that index. No implication for unbounded passes follows from the finite checks here.

### Reproducibility

Use `python3 check-dd-lifting.py` with assertions enabled. The program contains the whole-interval solver, the classical recursion, an independent check of all products and DD indices for the exhibited families, the two complete-board examples, 200 parameter choices for §2, and the finite verification of (4). No third-party packages are needed.
