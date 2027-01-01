> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/dd-rigidity.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# What composition alone forces in delayed deletion

Research note, December 25, 2026. The finite examples have a standalone verifier, `check-dd-rigidity.py`.

**Result.** For a starter beginning with 1, 2, every representation of a classical composition monoid on masks contains an ordered set of positions on which all the masks act classically. There is no assumption that the representation respects the Laver operation or the first-deletion rule. The result applies at every level, with any number of surviving passes.

This rules out two proposed constructions. A trimmed DD board closed under cuts and composition can lack a representation with its given starter. Even allowing arbitrary complete enlargements at the same width fails for another board. Both failures concern keeping specified data. The implication from DD to LT remains open here.

## 1. Definitions and finite facts

A mask at width $s$ lists a subset of $0,\ldots,s-1$ in increasing order. Treat the list as a function indexed from zero with value $s$ at every missing input, including $s$. Its first deletion $d$ is its least moved input, or $s$ for the identity. A board is complete if for any two masks $a,b$ it supplies some $c$ with

$$
c a=a b,\qquad d(c)=a(d(b)).
$$

Juxtaposition means composition, right factor first. DD asks for each $k$ for a finite complete board with $d(h)=0$ and $h^k(0)<s$. LT says the classical first-row periods are unbounded.

At level $n\ge1$ let $N=2^n$, using tags $1,\ldots,N$ with $N$ representing zero. Write $\star$ for the Laver operation, $x\cdot y=x\star(y+1)-1$ cyclically for composition, and $v$ for valuation with $v(N)=n$. Define

$$
J_x(j)=v(x\star 2^j)\quad (0\le j\le n).
$$

We use the finite-table facts in [Hu, §3](https://hexagonmath.org/pdf/2612.03816v1#page=6) and [Dougherty and Jech, §3](https://arxiv.org/pdf/math/9209202#page=9). In particular, projection is reduction modulo powers of two. A row increases from $x+1$ to $N$ in one period, which is a power of two and at most doubles at a lift. The recurrence is $x\star(y+1)=(x\star y)\star(x+1)$. The action $J_x$ is a mask of length the base-two logarithm of the period. We have

$$
d(J_x)=v(x),\quad v(x\star y)=J_x(v(y)),\quad
J_{x\cdot y}=J_x J_y,\quad (x\star y)\cdot x=x\cdot y.
$$

The operation $\star$ is left distributive. The monoid $T_n$ uses only $\cdot$, with unit $N$. A representation here is a unital monoid homomorphism $x\mapsto F_x$ to width-$s$ masks. Put $H=F_1$ and assume $d(H)=0$.

## 2. The intrinsic cuts

Let $e_j=N-2^j$ for $j<n$ and $e_n=N$. For $j<n$, the last $2^j$ entries of the tag set form the consecutive final block starting just after $e_j$. Its intermediate rows have period dividing $2^j$ by the period bound. The recurrence thus makes the row of $e_j$ run consecutively to $N$, and $J_{e_j}=P_j$, the cut fixing exactly the inputs below $j$. More explicitly, its left translation takes $b$ to $e_j+1+((b-1)\bmod 2^j)$. The case $j=n$ uses the identity row. Hence $e_i\cdot e_j=e_{\min(i,j)}$.

We need the following uniqueness fact at the level of tags.

$$
y\star y=N\quad\Longleftrightarrow\quad y=e_{v(y)}.
$$

For the nontrivial direction let $j=v(y)<n$. If $y\ne e_j$, let $r>j$ be the first zero bit above bit $j$. At level $r+1$ the tag projects to $u=2^r-2^j$. For $u<b<2^r$, the period of $b$ at level $r$ is at most $2^r-b<2^j$, so at level $r+1$ it divides $2^j$. Since $2^j$ divides $u$, the recurrence takes the row of $u$ consecutively through $u+1,\ldots,2^r$. Thus $u\star 2^j$ is visible, giving $J_y(j)<n$ and $y\star y\ne N$. This argument also works when there are no intermediate tags.

It follows that any tag whose action is a cut is the corresponding $e_j$. Indeed its action saturates at its first deletion. Taking enough composition powers of any mask gives the cut at its first deletion. Therefore $x^n=e_{v(x)}$ in $T_n$. The only idempotent masks are cuts, so for a nondecreasing sequence $\phi$ we have

$$
F_{e_j}=P_{\phi_j},\qquad d(F_x)=\phi_{v(x)},\qquad \phi_0=0,\quad \phi_n=s.
$$

For the second equality take a sufficiently large power in both monoids. The zero tag for composition is $e_0=N-1$, with empty image under $F$.

## 3. A short iteration that rules out collapse

**Normalization lemma.** If $H(0)=1$ and $H(1)=2<s$, then $\phi_1>0$.

Define tags by

$$
a_0=1,\qquad b_i=1\star a_i,\qquad a_{i+1}=b_i\star 1.
$$

Stop on reaching $a_i=N-1$. The $a_i$ are odd and $v(b_i)=1$ before stopping, since $J_1(0)=1$. The valuation of $a_i+1$ follows the first-row orbit exactly. In fact

$$
J_{a_{i+1}}(0)=J_{b_i}(J_1(0))
=J_{b_i}(1)=J_1(J_{a_i}(0)).
$$

The first equality uses $a_{i+1}=b_i\star 1$ and $v(1\star 1)=1$ via the identity $(b_i\star 1)\cdot b_i=b_i\cdot 1$, evaluated on 0 where $J_{b_i}$ fixes 0. The last uses $b_i\cdot 1=1\cdot a_i$. Thus $J_{a_i}(0)=J_1^{i+1}(0)$, which reaches $n$ in at most $n$ passes. The only tag sending 0 to $n$ is $N-1$, since $J_x(0)=v(x+1)$ cyclically.

Now put $A_i=F_{a_i}, B_i=F_{b_i}$. We use just

$$
B_i H=H A_i,\qquad A_{i+1}B_i=B_i H.
$$

Suppose $\phi_1=0$. Then $A_i$ and $B_i$ all move 0. If $A_i(0)=1$, the first equation gives $B_i(1)=2$. Strict increase and movement at 0 force $B_i(0)=1$. The second equation gives $A_{i+1}(1)=2$, hence $A_{i+1}(0)=1$. Starting with $A_0=H$, this continues to the terminal tag, whose mask is empty. Contradiction.

More generally the same proof works with $H(0)=p>0$, $H(p)=2p<s$ when every mask of the representation moving 0 has first value at least $p$. Strict increase then gives $B_i(0)\le p$ and $A_{i+1}(0)\le p$ in the respective steps.

## 4. Recovering the classical action

For $0\le j\le n$ let $z_j=e_j-1$ cyclically. These are the tags of the singleton actions $(j)$, with the empty action for $j=n$. The key is an equality of tags

$$
x\cdot z_j=z_{J_x(j)}.
$$

Indeed $(x\star e_j)\star(x\star e_j)=x\star(e_j\star e_j)=N$ by left distributivity. By §2 and valuation, $x\star e_j=e_{J_x(j)}$. Subtract one.

**Rigidity theorem.** If $\phi_1>0$, set $\alpha_j=F_{z_j}(0)$. Then

$$
\alpha_0=0,\qquad \alpha_n=s,\qquad
F_x(\alpha_j)=\alpha_{J_x(j)}\quad\text{for every }x,j.
$$

The endpoints follow from $z_0=e_1$ and $z_n=e_0$. The equation follows from the tag equality. The visible marks form a strictly increasing initial sequence. Indeed applying the equation with cuts shows that any visible $\alpha_j$ lies in $[\phi_j,\phi_{j+1})$. Also for each $j<n-1$ there is an action sending $j$ to $j+1$. Take $x=N-2^{j+1}-2^j$. As in §2, intermediate tags between $x$ and $N-2^{j+1}$ project at level $j+1$ to rows with period less than $2^j$, so at level $j+2$ the desired output has valuation $j+1$ and projection preserves it. Thus an invisible mark forces all later ones invisible.

Writing $r$ for the number of visible marks, restriction to them and renumbering gives precisely the classical action family at level $r$ by projection. In particular the representation needs at least as many distinct masks as that family. This holds for arbitrarily long orbits. If $H^k(0)$ is visible, its position is exactly $\alpha_{J_1^k(0)}$.

**Consequence for any pass count.** Suppose at some level the classical $k$-th iterate of 0 is visible and equal to $R$. In every representation at any level with $H$ beginning in 1, 2 and $H^k(0)$ visible, $H^k(0)\ge R$. Indeed projection makes the visible classical value independent of level, and $\alpha_R\ge R$. If equality holds, $\alpha_j=j$ through $R$, so clipping the represented family at width $R+1$ recovers every classical action at that width. This conclusion is conditional on having the representation.

The theorem does not identify $\phi_j$ with $\alpha_j$. Nor can the hypothesis on $\phi_1$ be dropped in general. Restrict the classical actions to the final segment beginning at position 1 and renumber. This is a representation because the actions are extensive, but $P_1$ becomes empty. The normalization lemma is what excludes this possibility for the starters used below.

## 5. Two failures of the proposed construction

Here the boards are adaptations of the earlier trimming examples. The new point is that the obstructions apply even to composition alone.

**Width 9, selection inside the board.** Generate from $h=(1,2,4,8)$, filling every unforced gap in an answer with the earliest legal entries and stopping as soon as all required entries and the fixed prefix have been supplied. In detail, for $t=ab$ begin the answer with the cut at $p=a(d(b))$. Impose $c(a(i))=t(i)$ for every visible $t(i)$ with $a(i)\ge p$, filling gaps by the smallest strictly increasing values above $p$. The verifier checks that this succeeds throughout, generates 116 masks, answers every pair, contains every cut, and is closed under composition.

For any representation with $F_1=h$, §§3–4 force the marks $0,1,2,4$ at indices $0,1,2,4$, respectively. To see this, the first four classical outputs of row 1 at level nine are $1,2,4,8$, and at lower levels they are clipped. A visible value of $h$ at a mark forces the corresponding classical output to be visible. Thus $\alpha_3=3$, and $h(3)=8$ forces $n\ge9$ and $\alpha_8=8$. All nine marks must be in their original positions. Every level-nine action is required. There are 141 distinct ones, including $(0,1,4,5)$ which is absent. Closing under cuts and composition again changes nothing.

This example can be enlarged to the classical family. It also permits the earlier three-pass construction after clipping at width five. Neither operation is a selection at the given width inside the 116 masks.

**Width 12, even with enlargement.** Generate from $h=(1,2,4,11)$ by the same rule, with two exceptions

$$
(0,1,4)*(0,2)=(0,4,10),\qquad
(0,4,10)*(1,2)=x=(4,5,6,8,10,11).
$$

The verifier checks all 220 masks and all 48,400 ordered pairs. These exceptions allow extra outputs, so this second example does not settle the trimmed enlargement question.

As before, any representation forces $\alpha_j=j$ for $0\le j\le4$ and $\alpha_8=11$. At level nine, tags 16, 48 and 112 send $(4,5)$ to $(5,6),(6,7),(7,8)$ respectively. Thus each of the four gaps from $\alpha_4$ to $\alpha_8$ is at least $\alpha_5-4$ by strict increase on the whole input interval. Their sum is seven, forcing $\alpha_5=5$. Tag 12 sends $(2,3)$ to $(4,5)$, so $b=F_{12}$ satisfies $b(2)=4,b(3)=5$.

No complete board can contain both $x$ and $b$. An answer $c$ would require

$$
c(6)=x(4)=10,\qquad c(8)=x(5)=11,
$$

leaving no integer for $c(7)$. This excludes any representation with this starter in any complete enlargement on these positions, at every level.

## 6. The precise remaining issue for arbitrary passes

There is a much smaller test than full composition. Use the tag sequence in §3, ending at $a_t=N-1$. For each step ask only for masks $A_i,B_i$ with $A_0=H$ and

$$
B_i H=H A_i,\qquad A_{i+1} B_i=B_i H,\qquad A_t(0)=s
$$

where the terminal condition is imposed once. No other tags are required. By monotonicity,

$$
A_{i+1}(0)\le A_{i+1}(B_i(0))=H(A_i(0)).
$$

Hence $H^{t+1}(0)=s$. If $H^k(0)<s$ then $k<t+1$, so $J_1^k(0)<n$. Conversely the classical masks pass the test whenever that iterate is visible. Thus having such witnesses for unbounded $k$ is equivalent to LT. Indeed visibility for $k$ steps forces first-row length at least $k$, and unbounded length lets one extend any already visible orbit by one step at a higher level, by projection.

**Why the two equations alone cannot close the proof.** DD supplies them for as many steps as requested by taking $B_i=H*A_i$ and $A_{i+1}=B_i*H$. Then $d(A_i)=0$ and $d(B_i)=H(0)>0$ by induction, so $B_i(0)=0$ and in fact $A_i(0)=H^{i+1}(0)$. Consequently the missing terminal condition for this choice says exactly that the DD orbit has saturated by the classical stopping time. Changing the choices among DD answers has no effect on this value. The argument isolates the comparison without establishing it.

One sufficient uniform statement would be that for every board of width $s$ with starter $H$, the classical stopping time at level $s$ is at least the first $i$ with $H^i(0)=s$. A weaker version could use a provably total larger level or pass to a different starter preserving unbounded survival. The counterexamples do not refute either comparison. They exclude insisting that every board realize all the tags with its original starter, even when the only algebraic requirement on those tags is composition.

## Verification

Run `python3 check-dd-rigidity.py` with assertions enabled. The program constructs the two boards, checks their properties by evaluating the definitions, computes the small classical rows used above, and checks the singleton and iteration identities through level ten. The all-level arguments in §§2–4 and 6 are independent of the numerical tests.
