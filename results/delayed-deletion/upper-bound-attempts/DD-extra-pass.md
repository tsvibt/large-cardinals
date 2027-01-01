> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-extra-pass.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# One more pass by simultaneous filtering

Research note · 25 December 2026

**Result.** For the weaker recursive rules, starting with a huge ultrapower of order $h$, I can reduce a step from $h+1$ to $h+2$ passes to finding one old label with finitely many prescribed values and a specified lower prefix. I can supply it for $h=1$. At arbitrary $h$ I can supply it under an additional closure assumption below the next target. The next order of hugeness gives a rank model of that assumption.

I do **not** get arbitrary lengths from a fixed order. From three passes onward, a successful extension requires many earlier labels starting at the same critical point as the starter and surviving on inputs beyond its previous last input. Closing the old starter together with any number of filters of higher critical point cannot supply them. On finite boards this part works for arbitrary DD answers, even if we make different choices for every pair.

## 1. Rules and notation

On a well-order of visible points with a final marker, an action fixes the marker, is strictly increasing as long as its values are visible, and stays at the marker thereafter. Write $d(a)$ for the first moved point, with the marker as default, and $ab=a\circ b$. An answer $c=a*b$ satisfies

$$
                 ca=ab,\qquad d(c)=a(d(b)).                         \tag{1}
$$

A pass is a step of the orbit from the first move to another visible point. For $\mathrm{DD}(k)$ we want a finite board answering all ordered pairs with a starter making at least $k$ passes from the least position. A proper action crosses if some finite iterate of its first move hits the marker. It then has no fixed visible point at or above its first move.

Use the basic system of [the finite generation note](DD-generated-filters.md), §§1–5. Here are the facts needed from it.

* At ordinal width $s$ a label in $F_s$ carries a mask, enumerated increasingly and then saturated at $s$. The identity $e$ is common to all widths. The cut $P_t$ has mask $[0,t)$. Write $x|t$ for restriction and $\ell x$ for the length of its mask.
* Each proper label has a well-founded tree of children. Its answer to $y$ is the child indexed by $y|\ell x$. All answers satisfy (1). A cut $P_t$ returns $y|t$ padded, with $e$ padded to $e$. Both restriction and padding are homomorphisms on labels. The original systems also have exact intersection. After thinning the order we use only (1).
* Every finite subset generates a finite algebra. More generally this follows if every proper left factor has lower-rank answers and its response factors through a homomorphism of right operands into a locally finite algebra. Indeed, for finitely many seeds the image of all terms under each such homomorphism is finite. Each seed thus has a finitely branching well-founded tree of reachable children. Together these trees and $e$ contain all term values.
* At a strongly inaccessible $\mu$, $F_\mu=\bigcup_{t<\mu}F_t$ and $|F_t|<\mu$ for $t<\mu$. At $\mu+1$ the only proper label of length $\mu$ is $P_\mu$. Also $|F_{\mu+1}|\le\mu$. Stop each tree at $e,P_\mu$. All other nodes branch fewer than $\mu$ ways, the paths are finite and the remaining masks each have size less than $\mu$. The edge labels come from $F_\mu$. There are at most $\mu^{<\mu}=\mu$ such codes. Transitive targets closed under $\mu$-sequences agree with the source on these systems through $\mu+1$, by induction on width and tree rank, treating the one exceptional cut by its definition.

No left distributive law is imposed. For the new top algebra we require the abstract factorization rule in the third bullet together with the projections below. Membership of the new starter in the universal family $F_s$ at every width is a stronger requirement.

## 2. Two maps from one measure

Take an ultrapower $j:V\to M$ by a set measure $U$ witnessing $h$-hugeness, with $h\ge1$. Here the hypothesis on the ultrapower is sequence closure through its $h$th critical iterate. We allow a measure giving additional closure. Put

$$
 \kappa_0=\operatorname{crit}(j),\quad \kappa_{i+1}=j(\kappa_i),
 \quad \lambda=\kappa_h,\quad D=j(\lambda),\quad T=j(D),
 \quad \xi=\sup j\,''\lambda.
$$

Assume $M$ is closed under $\lambda$-sequences in $V$. Thus $\lambda$ is strongly inaccessible in $V$, $D$ is strongly inaccessible in $M$, and $\lambda<\xi<D$. For the upper inequality use $j\,''\lambda\in M$ and regularity there. See [Hu, Definition 14.1 and Proposition 14.2](https://hexagonmath.org/pdf/2612.03816v1#page=39) for the measure convention.

Let $i:M\to N$ be the internal ultrapower by $j(U)$. By elementarity $N$ is closed in $M$ under $D$-sequences. In particular $F_{D+1}^M=F_{D+1}^N$. We also use the **different** map $j\upharpoonright M:M\to N$. Applying $j$ to the definition of the first ultrapower from $U$ gives the internally computed second ultrapower. Relativizing formulas to these definable classes gives preservation of the computations of $F$, restriction and products. In particular
$$
           b\in F_{D+1}^M\quad\Longrightarrow\quad
                   j(b)\in F_{T+1}^N.                              \tag{2}
$$
The map moving positions in (2) is $j$, including on points outside its range. The role of $i$ is to give closure and agreement.

### The old label

In $M$ the mask $j\,''(\lambda+1)$ gives a label $P\in F_{D+1}^M$ with
$$
                     P*b=j(b|(\lambda+1)).                           \tag{3}
$$
Its orbit is $\kappa_0,\kappa_1,\ldots,\lambda,D$, and the mask saturates just after input $\lambda$.

Here is the internality check. At width $t\le D+1$ let $r$ be the order type of the image points below $t$. For a proper prefix use the children $j(z)|t$ for $z\in F_r^V=F_r^M$. We have $t\le j(r)$ and $|F_r|\le\lambda$. The mask and whole child list belong to $M$ by closure. Each child is an existing tree there. Evaluation at $j(a)$ gives (1), and membership at $j(a)$ gives exact intersection. At any lower width $v$ with corresponding length $u$, the equality $j(z)|v=j(z|u)|v$ gives coherence of the whole rule. The fixed prefixes and first cut use $F_{\kappa_0}\subset V_{\kappa_0}$. This proves the claim by induction on $t$. The proof also works up to $j(r_0)+1$ in place of $D+1$ if $r_0$ is inaccessible, $M$ is closed under $r_0$-sequences and the image enumeration crosses there in finitely many steps.

Form the finite algebra and finite set
$$
 B=\langle P,e\rangle\subset F_{D+1}^M,\qquad
 C=\{d(b): b\in B,\ d(b)<D\}.
$$
By (1), $C\cup\{D,D+1\}$ is invariant under $B$ and includes the whole orbit. In fact
$$
                              C\subset\xi.                           \tag{4}
$$
Indeed $P|D$ is the padded label from width $\xi$. Its mask is $j\,''\lambda$, and its children are $j(z)$, $z\in F_\lambda$, each already at a width $j(u)<\xi$ since $z\in F_u$ for some $u<\lambda$. The construction at $\xi$ has the same child rule. Since restriction and padding preserve products, $B|D\subset F_\xi^M$ as raw trees. Every proper member there has first move below $\xi$.

## 3. A sufficient condition involving one old label

Suppose there is a label $Q\in F_T^N$ satisfying
$$
 Q|(D+1)=P,\qquad Q(a)=j(a)\ (a\in C),\qquad Q(D)=T.                \tag{5}
$$
Here $T$ on the right is the marker of width $T$. The first requirement is equality of labels, including the response rule. The second asks for only finitely many values. For $a\le\lambda$ it is automatic. The third requires saturation by $D$.

**Extension theorem.** Under (5) there is a locally finite system obeying the weaker recursive rules, with a starter having $h+2$ passes. In particular $\mathrm{DD}(h+2)$ holds.

Use the visible order $Y=C\cup[D,T]$ with marker $T+1$. At width $T+1$ retain the old labels
$$
             X=\{x\in F_{T+1}^N:x|(D+1)\in B\}.
$$
They form a subalgebra, and their actions preserve $Y$ with its marker. For inputs in $C$ this follows from the lower projection, and at and above $D$ it follows from extensivity. Their first moves are retained. Write $\rho x=x|(D+1)$.

Add $H$ acting by $j$ on $C\cup\{D\}$ and saturating above $D$. Add $K$ with the same action except that it saturates already at $D$. Thus $K$ acts like padded $Q$ on this order. Keep the two labels $K,Q$ distinct. Set $\rho H=\rho K=P$. For each $b\in B$ put $L_b=j(b)$, an old label by (2) and the calculation
$$
 \rho L_b=j(b|(\lambda+1))=P*b.                                     \tag{6}
$$
Use the following operation, padding all lower outputs when necessary.

* Keep all old products. The identity acts on the left as usual.
* Use $H*y=L_{\rho y}$ and $K*y=L_{\rho y}|T$.
* Put $P_T*H=P_T*K=K$.
* Every other old proper $x$ uses $x*H=x*K=x*Q$.

Equation (6) and the prefix of $Q$ prove that $\rho$ is a homomorphism. For $H*y$ evaluate at $H(a)=j(a)$ with $a\in C\cup\{D\}$. The output is $j((\rho y)(a))$, with $j(D+1)=T+1$. This equals $H(y(a))$ since clipping $y(a)$ above $D$ has no effect there. The first-move calculation is identical. Saturated inputs are automatic. The calculation for $K$ clips this one at $T$, taking account of the identity when the projected first move reaches the marker. For old proper left factors, the only difference between $H$ and $Q$ on $Y$ is the value at $D$. Every such left factor sends $T$ to the marker by crossing. Hence (1) holds for both new right operands. The exceptional cut returns the indicated clipped action. This proves (1) for every pair.

### Checking the recursive rules

At the lower width $T$ use the old labels with lower projection in $B$, and one label $K$ using the same rule as above. Here all old proper left factors use $Q$ when given $K$. This algebra is locally finite. For any finite generating set, include $Q$ and the finite list $L_b|T$ among its old seeds. The old algebra they generate, together with $K$, contains every term. Local finiteness of the internal system is absolute for a finite list of seeds, since the finite closed set supplied in $N$ works externally.

The map $\pi$ sending an old label to its restriction at $T$ and sending both $H,K$ to the lower $K$ is a homomorphism. For an old left operand only $e,P_T$ project to the identity. Their special rules work precisely because $K$ was kept as a separate label. For every other old left operand use the old restriction law at $T$ with $Q$ on the right when necessary. For the two new left operands use $\rho\pi=\rho$, reading the lower projection on the left side.

Now $H,K$ factor through $\rho$, the cut $P_T$ through $\pi$, and all other proper left factors through $\pi$ followed by looking up the right input, using $Q$ for the lower $K$. This last lookup need not preserve products. Order the padded old labels from width $T$ first by their tree ranks, then $K$, then $P_T$, then the remaining old labels by their tree ranks, then $H$. All products with proper left operand descend. The finite generation lemma applies.

Finally keep just the visible first moves generated from $H,e$. By (1) these points and the marker are invariant and contain the full orbit through $T$. The least retained point is $\kappa_0$. Renumbering yields the finite DD board. This argument does not assert exact intersection after thinning.

There is a partial converse to (5). If the answer to $(P_T,H)$ is required to be an old label with lower projection $P$, its restriction to $T$ must satisfy (5), by evaluating (1) at the retained points. Allowing a new answer with its own future rule, as here, avoids treating that converse as a general necessity.

## 4. When the extra pass is available

### One ordinary huge embedding

For $h=1$ put $a=\kappa_0$ and $b=\lambda$. Then $C=\{a,b\}$. To check this directly, the following list of eight **masks** contains the masks of every generated label at width $D+1$.

* The identity, $P_D,P_b,P_a$.
* $P$ and $P^-$, where the latter omits the last value $D$ of $P$.
* $R=[0,b)\cup\{D\}$ and $S=[0,a)\cup\{D\}$.

For a cut on the left the clipping rule preserves the list. For instance $P_b*P=P_a$, since the first output of $P$ above the fixed prefix is $b$. For $P$ or $P^-$ on the left and a challenge starting at $a$, the answer starts at $b$. At $b$ its value is determined by (1) at $a$, and is either $D$ or the marker. For a challenge starting at or above $b$ the answer starts at $D$ or is the identity. For $R$ on the left and a challenge starting at $a$, the input $a$ is fixed by $R$, and the output at $a$ is $D$ or the marker. All other challenges to $R$, and every challenge to $S$, give first move $D$ or the identity. This proves the list is closed for the given rules. Both $a,b$ occur by the orbit.

Consequently padded $P$ itself satisfies (5). The new starter in §3 has the three passes
$$
                   \kappa_0\longmapsto\kappa_1
                   \longmapsto\kappa_2\longmapsto\kappa_3 .
$$
The gain here concerns the construction of a recursive system from this particular ultrapower. The small finite instance of DD is elementary on its own.

### An intermediate closure hypothesis at each order

Suppose, for some strongly inaccessible $r$ in $V$, that
$$
       \max C<r<D,\qquad M\text{ is closed under }r\text{-sequences in }V.
                                                                    \tag{7}
$$
In particular $\lambda<r$. The last paragraph of the internality argument in §2 gives the old label with mask $j\,''(r+1)$ at width $j(r)+1$ in $M$. Its orbit crosses after reaching $D$, since $r<D$. Its restriction to $D+1$ is exactly $P$, including the child rule. By elementarity $N$ is closed in $M$ under $j(r)$-sequences and $j(r)$ is inaccessible in $M$. Thus the label also belongs to $F_{j(r)+1}^N$. Pad it to width $T$. This gives (5).

A sufficient assumption independent of $B$ is
$$
               M\text{ is closed under all sequences of length }<\xi
               \text{ in }V,\qquad \xi=\sup j\,''\lambda.             \tag{8}
$$
Indeed there are unboundedly many inaccessibles below $\lambda$ in $V$. The critical point is measurable, hence a limit of inaccessibles, and this property transfers up to $\lambda$ since the target agrees below $\lambda$. More explicitly, the assertion of unboundedly many inaccessibles transfers one step at a time using agreement below each new height. By (4) choose an inaccessible $u<\lambda$ with $j(u)>\max C$. The ordinal $r=j(u)<\xi$ is inaccessible in $M$ and remains so in $V$ by (8). This gives (7). We obtain
$$
 \boxed{\quad \text{an order-}h\text{ ultrapower with (8)}
                 \ \Longrightarrow\ \mathrm{DD}(h+2).\quad}
$$
Condition (8) is substantial. Already $\xi>\lambda$, and in this setting (8) even supplies closure at $\xi$ by joining the $\lambda$ bounded pieces along $j\,''\lambda$. There is no assertion that ordinary $h$-hugeness supplies (8).

### Comparison with the next order

In an almost $(h+1)$-huge embedding the closure extends to all lengths below $D$, so $\xi<D$. There is a more precise comparison which avoids assuming that the given embedding already has a single measure defining it. An almost $(h+1)$-huge embedding gives an inaccessible $D$ such that $V_D$ satisfies the existence of a set ultrapower as in (8).

Here are details. Use the original embedding $J$ and its $\lambda,D,\xi$ as above. Closure below $D$ makes $D$ inaccessible in $V$ by transfer and agreement on smaller sequences. Choose a cardinal $\eta$ with $\xi<\eta<D$. Derive the measure $W$ on $\mathcal P(\eta)$ from the seed $J\,''\eta$, which is in the target by closure. It belongs to $V_D$. For its ultrapower $j_W$ the factor map to the original target is evaluation at the seed. It fixes every ordinal through $\eta$. Indeed the identity class maps to the seed, and intersecting that class with $j_W(\beta)$ for $\beta\le\eta$ produces a set whose order type maps to $\beta$. Thus every such $\beta$ is in the factor range, which implies pointwise fixation by induction.

In particular $j_W$ agrees with $J$ on all inputs below $\lambda$ and has the same critical sequence through $\lambda$, the same $\xi$, and $j_W(\lambda)>\eta$. The identity class equals $j_W\,''\eta$. Each $j_W(\beta)$ for $\beta<\eta$ belongs to it by the factor map. Conversely any member maps to some $J(\beta)$ in the seed and therefore equals $j_W(\beta)$ by injectivity. This gives closure under $\eta$-sequences by applying the ultrapower to a list of representatives and reading it at the seed on the image indices.

These facts hold also for the ultrapower computed in $V_D$. For the ordinals in question all representing functions to ordinals at most $\lambda$ and all comparisons belong to that rank. The seed calculation uses functions on $\mathcal P(\eta)$ into $\eta$ and the same measure. Internal sequence closure follows by the same representative argument in $V_D$. This proves the rank-model comparison. The assertion about the ultrapower may be expressed by a set measure and its definable class ultrapower. It is a comparison at a given order, not an argument passing from one fixed $h$ to every length.

### Why taking a longer literal prefix fails for the original measure

For $h\ge2$ there is a $q\in C$ strictly between $\lambda$ and $D$ which is strongly inaccessible in $M$. Here is a direct verification for these particular labels.

Write $p=P|(\lambda+1)$, $A=P*P=j(p)$ and $Z=A*P$. The label $p$ is the seed on $j\,''(\kappa_{h-1}+1)$. Its definition from $U$ makes sense in $V$ and gives the same label through width $\lambda+1$ by agreement there. Applying $j$ to that definition shows that $A$ is the corresponding seed for $i$ on $i\,''(\lambda+1)$, computed in $M$. Its rule at this width gives
$$
                              Z=i(p).
$$
In $M$ the enumeration of $p$ takes every inaccessible input through $\kappa_{h-1}$ to an inaccessible, since it acts there by $j$ and the input cardinals are computed correctly in $V$. By elementarity $Z$ takes inaccessible inputs through $\lambda$ in $N$ to inaccessibles there. In particular $q_0=Z(\kappa_1)$ is inaccessible in $N$, hence in $M$ by agreement through $D$. It lies strictly between $\kappa_2$ and $\kappa_3$ by evaluating (1) at $\kappa_0,\kappa_1$ for $A*P$. Also $q_0$ is a generated first move, by transporting the first move of $A$ through $Z$.

Now $q=P^{h-2}(q_0)$ lies in $(\lambda,D)$ and is a generated first move by (1). Each remaining input in this computation is below $\lambda$, so its inaccessibility in $M$ transfers back to $V$, and $P$ acts on it by $j$. This proves the assertion.

For the usual order-$h$ measure concentrated on subsets of $\lambda$ of size $\kappa_{h-1}$, the index set has cardinality at most $\lambda$ by inaccessibility. Consequently $|D|^V\le 2^\lambda$ by counting representatives. No ordinal strictly between $\lambda$ and $D$ is inaccessible in $V$. In particular $q$ cannot be inaccessible there. If $j\,''q$ belonged to $M$, the representative argument of the preceding subsection would give closure under $q$-sequences, making inaccessibility at $q$ absolute. This is impossible.

Thus for this ultrapower even the literal prefix through the required input $q$ is unavailable in $M$, hence in $N$. Condition (5) deliberately asks for agreement on the finite set $C$ instead. The argument does not exclude another label satisfying it.

## 5. Why the construction cannot just be repeated

There is an obstruction independent of elementary embeddings and of the universal families $F_s$. We use (1) on the board in question, so a sparse order suffices. Assume all proper actions cross, as in the recursive systems and automatically on a finite board.

### A restriction on every term in the old algebra

Fix a least position $o$ and an old starter $P$ with
$$
       u_0=o,\ u_1,\ldots,u_{k-1}=\lambda,\ u_k=D
$$
as successive orbit points. Assume $P$ is saturated at every input above $\lambda$. Allow any further generators fixing $o$, and any combination of composition and choices of answers (1). Work on the enlarged order, with $P$ padded.

**Lemma.** If a resulting action $f$ starts at $o$, then $f^j(o)\ge u_j$ for $0\le j\le k$. If $f^k(o)=D$, it agrees with $P$ on the orbit through $D$ and saturates on every input above $\lambda$.

For an answer $c=a*b$ starting at $o$, we have $d(b)=o$ and $a(o)=o$. Thus $c^j(o)=a(b^j(o))$. Equality at step $k$ implies $b^k(o)=D$ and $a(D)=D$. Hence $a$ fixes through $D$ by crossing. On inputs between $\lambda$ and $D$ use $ca=ab$ and induction to get saturation, which propagates above $D$ as well.

For composition take a factor $b$ starting at $o$. The composite dominates $b$, so its iterates dominate those of $b$. Equality at step $k$ forces equality throughout, since a strict increase at an earlier step would persist by strict monotonicity below the marker. The composite is saturated wherever $b$ is saturated. This proves the lemma.

### Earlier answers forced by a longer starter

Now suppose $H$ has orbit $u_0,\ldots,u_k=D,u_{k+1}=T$. An arrow $p\to q$ means some label starts at $p$ and sends it to $q$. Transport by a label $a$ sends arrows to arrows, and whole critical sequences to their pointwise images, while those images remain visible. This follows by iterating (1).

Take any $\lambda<q<D$ with a path of arrows from $q$ to $D$. Transport that path by $H$. It runs from $H(q)>D$ to $T$. Let $x_1,\ldots,x_m$ be its successive labels in traversal order. Each fixes through $D$. Starting with $c_0=H$, take $c_i=x_i*c_{i-1}$. For every $t\le D$ we have
$$
                   c_i(t)=x_i(c_{i-1}(t)).
$$
Consequently $c_q=c_m$ has first move $o$, agrees with $H$ on the orbit up to and including the output $D$, and satisfies
$$
              c_q(t)=H(t)\quad(t<q),\qquad c_q(q)=T.                 \tag{9}
$$
For the first equality use $H(t)<H(q)$ and the first moves of the transported path. If proper left factors have lower-rank answers, $c_q$ is strictly earlier than $H$, since $x_m$ was itself obtained with left operand $H$. The previous lemma excludes $c_q$ from the old algebra. Different $q$ give different actions by (9).

At $k=3$ the first such point is easy to see. Put $A=H*H$ and $Z=A*H$. Then $Z(u_0)=u_2$ and $Z(u_2)=u_3$. Thus $q=Z(u_1)$ lies strictly between $\lambda=u_2$ and $D=u_3$. Transport the arrow $u_1\to u_2$ by $Z$ to get $q\to D$. A single further transported arrow and one answer already force (9).

### Counting the missing answers

Put $E_0=1$ and $E_{n+1}=2^{E_n}$. For $k\ge3$ at least
$$
                       E_{k-1}-E_{k-2}-1                             \tag{10}
$$
distinct actions of the form (9) are needed. The path count uses the doubling construction of [Dougherty, §2, Lemmas 2–3](https://arxiv.org/pdf/math/9205202#page=4). We give the argument to keep track of the endpoint $\lambda$.

Write $[p,b,c]$ for a label starting at $p$ with successive values $b,c$. Transport by $H$ gives each consecutive orbit triple. Begin with $[u_{k-2},\lambda,D]$. Suppose we have a chain of $n$ triples $[p,b_i,b_{i+1}]$, $0\le i<n$, and a triple $[x,p,b_0]$ with $x<p$. Start the new list with the latter. At step $i$ transport the entire current list by the label for $[p,b_i,b_{i+1}]$ and append the result. This works since it fixes $x$ and carries the endpoints $p,b_i$ to $b_i,b_{i+1}$. The length doubles at each step. Lower the first entry one orbit point at a time, using the consecutive orbit triples. At the end there are $E_{k-2}$ triples with first entry $o$ running from $u_1$ to $D$.

In the initial list $\lambda$ occurs after zero triples. Under a lowering, an endpoint previously after $m$ triples occurs after $2^m$ triples. Hence in the final list $\lambda$ occurs after $E_{k-3}$ triples. Start with the arrow $o\to u_1$ and now transport and append the current arrow path by the successive triples of the list. Its length doubles at each step. The path to $D$ has $E_{k-1}$ edges and its prefix to $\lambda$ has $E_{k-2}$. All interior points of the remaining segment give (9), proving (10).

For transitions from three, four and five passes the respective bounds are 1, 11 and 65,519. This counts required distinct actions outside the specified old algebra. It gives no bound on how many independent new generators suffice to supply them.

### Consequence for one fixed order

With $P$ from §2 the only old seed starting at $\kappa_0$ is $P$ if we add just the images $j(b)$ for $b\in B$ and arbitrary generators fixing $\kappa_0$. All these images fix $\kappa_0$ since their first moves are at least $j(\kappa_0)$. For $h\ge2$ the desired extension has $k=h+1\ge3$. Thus even generating the entire algebra from these seeds with arbitrary crossing responses cannot supply all the answers below $H$. In §3 we use a larger old family and (5) supplies a genuinely different label at the bottom critical point when needed. In the $h=1$ construction the three-pass starter again saturates just after its penultimate input. The same obstruction applies to extending it by that restricted recipe.

The open problem is to produce earlier actions such as (9) with their full future response rules at unboundedly many stages from a fixed hypothesis. The obstruction leaves room for simultaneous filtering that builds new labels at the original critical point. It does not rule out an upper bound from fixed-order hugeness.

## Appendix. A finite check of the two projections

Here is a finite analogue of §3, independent of the ultrapower proof. Use $D=2,T=4$, the usual 32-row recursion for old products, and $Q$ the padded row 1 from width 3. The new $H$ has mask $(1,2,4)$ and $K$ has mask $(1,2)$. The eight lifts are computed from the first row at width 5. The check keeps only the generated labels. All 900 ordered pairs pass both equations and exact intersection. Both projections preserve products and proper left factors descend. Left distributivity fails on labels at $(4,K,K)$, although the two outputs here have the same mask. This calculation tests the response rules. It is not a strength comparison.

Run in Python 3.9 or later with assertions enabled.

```python
from itertools import product
N=32
row={0:[*range(1,N),0]}
for a in range(N-1,0,-1):
    r=[(a+1)%N]
    while r[-1]:
        p=row[r[-1]]
        r.append(p[a%len(p)])
    row[a]=r
def old(a,b):
    r=row[a]
    return r[(b-1)%len(r)]
def pad(x,n):return (x%2**n-2**n)%32 if x%2**n else 0
H,K=-1,-2
Q=25
def m(a):
    a={H:1,K:Q}.get(a,a)
    return tuple((v&-v).bit_length()-1 for i in range(5) if (v:=old(a,2**i)))
def pi(a,n=4):
    if a<0:return K if n==4 else Q
    return pad(a,n)
def star(a,b):
    if a==0:return b
    if a==16:return pi(b)
    if a<0:
        z=old(1,pi(b,3))
        return z if a==H else pi(z)
    return old(a,Q if b<0 else b)
def d(a):return next((i for i,x in enumerate(a) if i!=x),len(a))
def mul(a,b):return tuple(a[i] for i in b if i<len(a))
def check(U):
    for a,b in product(U,repeat=2):
        c=star(a,b)
        assert c in U
        x,y,z=map(m,(a,b,c))
        assert tuple(sorted(set(x)))==x and set(x)<=set(range(5))
        assert d(z)==(x[d(y)] if d(y)<len(x) else 5)
        assert mul(z,x)==mul(x,y)
        assert set(z)&set(x)==set(mul(x,y))
        for n in (3,4):
            assert pi(c,n)==star(pi(a,n),pi(b,n))
            assert tuple(i for i in m(pi(a,n)) if i<n)==tuple(i for i in x if i<n)
U={H}
while True:
    V=U|{star(a,b) for a,b in product(U,repeat=2)}
    if V==U: break
    U=V
assert len(U)==30 and len(set(map(m,U)))==26
assert m(H)==(1,2,4) and m(K)==m(Q)==(1,2)
assert {d(m(x)) for x in U}==set(range(6))
assert all(pi(x,n) in U for x in U for n in (3,4))
check(U)
from functools import cache
@cache
def height(x):
    if x==0:return 0
    return 1+max(height(star(x,y)) for y in U)
assert all(height(star(x,y))<height(x) for x,y in product(U,repeat=2) if x)
assert star(4,star(K,K))==6 and star(star(4,K),star(4,K))==22
assert m(6)==m(22)
print("30 labels, 26 masks, 900 pairs verified, height",height(H))
```
