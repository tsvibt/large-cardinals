> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/Comparisons.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A Boolean cube inside the copying algebra

28 December 2026 · Research follow-up to [Greedy Words, §11](Vopenka-greedy-words.md#11-other-perspectives) · Paper proofs, no Lean verification

**Main result.** Start with a separated list of jumps. Apply any sublist in order to a single starting point. Between the resulting points, even after closing the list under *all* legal applications of one jump to another, the graph of strict moves is exactly the directed Boolean cube. Its edge colors are critical points. One can therefore read a subset from a single point by looking at incoming arrows.

This removes the dictionary and matching rules. It also gives an obstruction. Unrestricted frozen points can prohibit every nonzero jump on a full finite prefix. On the other hand, a version allowing freely sampled copies follows by finite Ramsey theory from the uncolored problem. The distinction matters for the proposed finite analogue of Vopěnka.

## 1. The finite problem

Use a finite chain and labeled strictly increasing maps $f$ from the prefix through $A_f$ to the prefix through $B_f=f(A_f)$. The first moved point $c_f$ satisfies $f(c_f)>A_f$. Whenever $B_g<A_f$ the product $h=f*g$ must exist, with

$$
(c_h,A_h,B_h)=(f(c_g),f(A_g),f(B_g)),\qquad
h(f(x))=f(g(x))\quad(x\le A_g).
$$

Also require $f*g=g$ if $B_g<c_f$, injectivity of $g\mapsto f*g$ on its domain, and $f*(g*r)=(f*g)*(f*r)$ whenever $B_r<A_g$ and $B_g<A_f$. Use just the indicated products.

**Copying question.** Are there arbitrarily long lists of marks starting at the least point, such that at every two consecutive marks $b<d$ and **every** point $a<b$ there is a jump $f$ with $c_f=a$, $A_f=b$ and $B_f<d$?

The draft upper bound from one Vopěnka cardinal is in [§11 of the original note](Vopenka-greedy-words.md#11-other-perspectives). The principle is one finite existence question for each requested length. No independence result for it is known to me. The cube theorem below uses just the square and endpoint equations. In particular it makes no assumption on the values chosen to fill the gaps in a copied map.

## 2. Exact cube theorem

Take any list $u_0,\ldots,u_{r-1}$ with

$$
x_0=c_{u_0}<\cdots<x_{r-1}=c_{u_{r-1}}<s<A_{u_0},
\qquad B_{u_i}<A_{u_{i+1}}.
$$

Let $U$ be its closure under legal products. For $0\le n<2^r$ let $z_n$ be the result of starting at $s$ and applying the $u_i$ for the set bits of $n$, least significant bit first. These applications are just evaluations on points. They are legal because the domains are separated. The points are strictly increasing in $n$, since adjoining a new most significant bit puts a copy of the entire previous list above it.

**Theorem.** For any $m,n$ there exists $p\in U$ with $p(z_n)=z_m>z_n$ if and only if $m=n+2^i$ for a zero bit $i$ of $n$. Every witnessing arrow has critical point $x_i$. Moreover, the following three properties of $i,n$ are equivalent.

1. Bit $i$ of $n$ is 1.
2. For some $p\in U$ with $c_p=x_i$, the point $z_n$ is in the moved range of $p$.
3. For some $p\in U$ with $c_p=x_i$, one has $p(c_p)\le z_n\le B_p$.

Thus one can use the whole generated algebra and even replace actual range membership by interval containment. The qualifier **generated** matters. Arbitrary unrelated arrows in a surrounding table are outside the assertion.

**Example.** For three generators the points in increasing order are

$$
s,\quad u_0(s),\quad u_1(s),\quad u_1u_0(s),\quad
u_2(s),\quad u_2u_0(s),\quad u_2u_1(s),\quad u_2u_1u_0(s).
$$

Juxtaposition here denotes ordinary evaluation from the right. The incoming colors at $u_2u_0(s)$ are precisely $x_0,x_2$. The arrow $u_2*u_0$ supplies the first color, sending $u_2(s)$ there. The original $u_2$ supplies the second. Even a long mixed product cannot supply the missing color $x_1$.

### Proof of existence of every edge

For a zero bit $i$ of $n$, apply $u_i$ to the point for the bits of $n$ below $i$. This gives the edge before inserting any higher bits. For each set bit $j>i$ in increasing order, transport the edge by $u_j$ using the square equation. The endpoint of the previous arrow is below the new domain, and $u_j$ fixes $x_i$. Equivalently, the witnessing label is the right-nested product starting with $u_i$ and successively multiplying on the left by those $u_j$. In fact one label supplies all edges changing bit $i$ for a fixed string of higher bits.

### Proof that mixed products add no edges

Call the $z_n$ the listed points and put $\rho(y)=|\{n:z_n\le y\}|$. A point between two listed points has the same cut as the lower one. Write $\nu(D)$ for the exponent of 2 dividing a positive integer $D$.

We prove the following invariant. For every $p\in U$, the points $c_p,A_p,p(c_p),B_p$ are unlisted, $A_p>s$, and exactly one of the following descriptions applies.

* **Block.** $c_p=x_i$. For $a=2^i$ and $H$ divisible by $2a$ put $D=H+a$. Then
  $$
  \rho(A_p)=\rho(p(c_p))=D,\qquad \rho(B_p)=D+a,
  \qquad p(z_{H+j})=z_{D+j}\quad(0\le j<a).
  $$
* **Gap.** $\rho(A_p)=\rho(p(c_p))=\rho(B_p)=D$. Either $\rho(c_p)=D$ or $c_p=x_i$ with $i<\nu(D)$.

The last divisibility condition controls what happens when a product that misses every listed point is itself used in a later product.

In both cases unlisted inputs have unlisted images. For a block the only listed points in the moved interval are exactly the displayed images, and for a gap there are none. More precisely, a block sends each moved input $y$ to cut

$$
\max\{H,\rho(y)\}+a.
$$

This follows by comparing $y$ to the displayed inputs and using the lower bound $p(c_p)$. For a gap all moved inputs go to cut $D$. If the critical point itself is at cut $D$, the gap fixes every listed point in its domain and preserves all cuts there.

Each generator is a block with $H=0$. Its own first moved value lies below $u_i(s)$, and every later bit starts above its endpoint. Now let $h=p*q$ and suppose the invariant holds for both factors. The four unlisted points for $h$ are the images of the four for $q$ under $p$, by the square. Also $A_h\ge A_q>s$. Write $E=\rho(B_q)\le \rho(A_p)=D$.

1. If $p$ is a gap with $\rho(c_p)=D$, all cuts and the displayed block actions of $q$ are unchanged. Low critical points are fixed, and any critical point at its own domain cut stays at that cut.
2. If $p$ is a gap with $c_p=x_i$, all three points $A_q,q(c_q),B_q$ move to cut $D$. The new critical point either moves there too or is a fixed $x_j$ with $j<i<\nu(D)$. Indeed a critical point at its own positive domain cut is above $s$. This gives a gap.
3. Suppose $p$ is a block with parameters $H,a=2^i,D$. If $E\le H$, the same three points go to cut $D$, and the critical point either moves there or is a fixed $x_j$ with $j<i=\nu(D)$. Again this gives a gap.
4. Suppose $H<E\le D$ and $q$ is a gap. Its three points at cut $E$ go to cut $E+a$. A critical point at cut $E$ does too. A low critical point $x_j$ satisfies $j<\nu(E)\le i$, so stays fixed and $j<\nu(E+a)$ since $2^{j+1}$ divides both summands.
5. Finally let $H<E\le D$ and $q$ be a block with parameters $K,b=2^j$. Its upper cut $E=K+2b$ is divisible by $2b$. There is no multiple of $2a$ in $(H,H+a]$, so $b<a$. Hence $2b$ divides $H$ and $K\ge H$. The whole block of $q$ lies in the left half of the block of $p$. The new block has parameters $K+a,b$. Its critical point $x_j$ is fixed by $p$. Its cuts follow from the cut formula and its displayed action follows by the square, since $p$ translates all listed points in that half by $a$ positions.

This proves the invariant. For a block the only listed points in its moved interval have indices in $[H+a,H+2a)$, precisely the right half of an aligned block. Their preimages are specified. For a gap the interval has no listed point. This proves both assertions. In particular the distinct nonempty intersections of moved intervals with the list are exactly the $2^r-1$ right halves of the binary subdivision.

## 3. A bounded number of marks supplies the cube

Number the finite chain starting at 0. The following arguments concern an arbitrary witness to the copying question.

**Supply of disjoint intervals.** If $b<d<e<t$ are consecutive marks with $b>0$, then for $i<b$ there are $N_i$ disjoint successive intervals $[A_f,B_f]$ of jumps of critical point $i$, starting at domain $b$ and ending below $t$, where

$$
N_{b-1}=3,\qquad N_{i-1}=2^{N_i-1}.
$$

The three starting domains are $b,d,e$. Given the list for $i$, start a fresh list with an $(i-1)$-jump at $b$ ending below $d$. For each copier $f$ after the first in the $i$-list, append the products $f*g$ for **all** jumps $g$ accumulated so far on the fresh list. Their domains are moved since they are at least $b$. The critical points stay fixed. Each new interval lies strictly inside $(A_f,B_f)$, so the list doubles. The second domain is at least $d$ throughout. In particular $N_i\ge b-i+2$.

**One point for any subset.** Fix a positive mark $v$ and let the next five marks be $w<b<d<e<t$. Give each point $x<v$ a jump $g_x$ at $w$ with critical point $x$ ending below $b$. Take $v$ successive lifters $L_x$ of critical point $v$ from the preceding construction at $b,d,e,t$. There are enough, since a critical-zero jump at $w$ forces $b\ge 2w+2$. Then

$$
u_x=L_x*g_x
$$

has critical point $x$ and its domain and endpoint are both strictly inside $(A_{L_x},B_{L_x})$. This is the separated list for §2 with seed $s=v$. It works for every subset simultaneously, with every code below $t$.

**One point for any binary relation.** Use the first list to put $q(x,y)=u_x(y)$ for $x\le y<v$. These are pairwise distinct since the moved ranges lie in disjoint intervals. If only simple undirected graphs are wanted, use $x<y$ and this suffices. For the full ordered square, use $2v$ lifters instead, with two copies per critical point. This many are available by $w\ge 2v+2$ and $b\ge 2w+2$. Use the first copy at $x$ on $y$ when $x\le y$, and the second at $y$ on $x$ otherwise. This makes $q$ injective on the square.

Repeat the subset construction for the mark $t$ with five further marks. Let $U$ be this second list's generated algebra. For any binary relation $R$ on the points below $v$, choose the canonical point $z$ for the subset $\{q(x,y):R(x,y)\}$ of points below $t$. Thus

$$
R(x,y)\quad\Longleftrightarrow\quad
\exists p\in U\ \big[c_p=q(x,y)\ \land\ p(c_p)\le z\le B_p\big].
$$

The two lists are fixed **before** $R$ is given. Only $z$ varies. They can even be selected by taking the first admissible lists in a fixed ordering of the finite labels. No invariance of that selection under jumps is assumed. There is a useful stronger property for the second list. If one tests only canonical points, replacing the generated algebra by just its right-nested transports gives the same answers.

**Why an outside point is needed.** For a copier $k$ above the whole generating list, the algebra generated by the $k*u_i$ is exactly the image of $U$ under $p\mapsto k*p$. Indeed all generated endpoints stay below $A_k$, product eligibility is reflected by strict increase, and left distributivity gives the claim by induction in both directions. With seed $k(s)$, its listed points are exactly $k(z_n)$ by the square. Thus moving everything, including the point that records the subset, is automatic. Holding it fixed asks a new question.

## 4. Two obstructions and a positive result

**Full prefixes fail even for one point chosen first.** With the two fixed lists above choose $z$ encoding $R(x,y)$ iff $y=x+1$. Take any strictly increasing map from a prefix through $a<v$ into the points below $v$ with first move $0<c\le a$. The pair $(c-1,c)$ loses its edge. Thus no such map preserves this one frozen relation even in the forward direction. This refutes even the order of quantifiers in which the map can depend on $z$. The condition $c>0$ matters for this example. One can exclude $c=0$ too by adding a loop only at 0.

Here preservation means evaluating both the original and image pairs with the *same* lists and the *same* point $z$. It would be a mistake to drop this qualification when proposing a different finite question.

**Even a much cheaper test can fail.** Let $b<d<e$ be consecutive marks, $b>0$. Take a critical-zero $p$ at $b$ ending below $d$. For $0\le a\le b$ take $k$ at $d$ of critical point $p(a)$, ending below $e$. Since $p(a)>b$, the square gives

$$
(k*p)(x)=k(p(x))\quad(x\le b),\qquad
(k*p)(x)=p(x)\ \Longleftrightarrow\ x<a .
$$

Thus a pair of rows alone can impose any initial cut. For example the cut immediately above a prescribed source endpoint forbids moving that endpoint past itself below the cap while respecting equality. No auxiliary list is required here.

More generally, give increasing probes in $[0,b]$ any string of strict signs. Starting with two identical copies of $p$, at the first probe of each constant run raise the desired row using the displayed operation at the next unused mark above both endpoints. Earlier probes are unchanged, and the entire suffix now exceeds the other row's endpoint. One additional marked interval per run suffices. This proof does not give a constant number of intervals for arbitrary sign strings. The current output used as a critical point can grow after each edit.

**Sampled copies succeed.** In a sufficiently long marked system, fix an initial block of finitely many selected points, with a fixed prefix of that block called the root and a nonempty moving part. Start below a working mark. With $N-1$ further available jump intervals one can form $N$ copies of the block, all sharing the root, their moving parts disjoint and in increasing order. For every pair of copies $i<j$ there is a *single label* taking the first to the second coordinatewise and fixing all points below the first moving point of copy $i$. Its domain covers copy $i$.

Indeed, use a new jump $k$ at the working mark with critical point the first moving point of the last copy. All previous copies except the last are fixed. Append the image of the last copy. For each earlier incoming edge $f$ to the last copy use $k*f$ as its edge to the new copy. The square gives the required action because $k$ fixes the source. The new domains still cover their sources. All endpoints remain below the next mark, so the induction continues.

This applies also to a fixed finite configuration of labels with endpoints among the moving points, provided the first working mark is above their endpoints. Carry the labels using application. When transporting an edge to the next copy, use left distributivity and the fact that the new copier fixes the old source labels. Include the least and greatest points of the moving part as needed to keep the endpoints inside the block.

Now freeze **arbitrary** finitely many relations of bounded finite arity on the points in these copies, even after the copies are built. There are as many copies as desired on which each edge from $i$ to $j$ preserves all those relations on the root, all earlier *selected* copies and copy $i$ together. To see this, color each $h$-subset of copy indices by the entire ordered diagram of relation values on its blocks and the root. Apply finite Ramsey successively for $1\le h\le$ the maximum arity. Repetitions and tuples touching the root are included in the diagrams. Replacing the last index used by a later one preserves the diagram. The edge fixes the earlier selected points exactly, as required.

Consequently arbitrary frozen tests on a freely thinned collection of such blocks add no existence strength to arbitrary lengths of the uncolored copying problem. The conclusion need not include the original block, any intervening point, or a preassigned critical point. Those omissions are essential to this proof.


## 5. What survives

[Unique normal forms](Normal-forms.md) gives one way to prescribe a relation before requesting preservation. It specifies the relation on the points with no incoming move and asks whether every such prescription extends across the entire jump graph. The requirement has an equivalent elementary statement purely in terms of undoing jumps. I would test that statement before introducing extra tests on words.

The small checks in [comparisons.py](comparisons.py) use the least-fill rule on one and two separated generators. The rule can already fail on three generators, since there may be too few positions between prescribed output values. It is only an example builder. The cube theorem is conditional on the copying laws. The checks for the suffix construction verify the successive edits directly, without asserting that the artificial maps in that computation form a complete copying system.
