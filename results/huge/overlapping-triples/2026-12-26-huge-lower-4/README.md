> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-4/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# What survives the second application of a crossing?

26 December 2026 · [P][P] · [Earlier crossing argument][earlier] · [Copies][copies] · [Checker](check.py) · [What can be lost](loss.md)

A crossing $x:p\to q\to r$ has to copy an entire family of tests, **with the same right arguments**, twice. Two forms of this statement have different advantages.

* At the successive endpoint cuts the entire pattern of first returns to the identity is preserved. As a result, paths with the same endpoints agree on that pattern. This lets one track the hidden information that no crossing can erase.
* For the actual, unclipped multiplication, a test can continue as long as the current label kills a specified lower level. Then every answer, including at the last probe, is transported as an actual label. This gives a long test working unchanged before, during and after a crossing.

For $k\ge5$ marks set $W_2=2$, $W_{j+1}=1+2^{W_j-1}$ and $n=W_{k-1}-1$. We obtain **five labels of one mask** and a common test of length $n-1$ reading five distinct levels. After the first step between labels, a single genuine crossing takes the remaining three steps. No shorter test distinguishes the five states under the continuation and domain rules in §3. At width $W_k$ the multipliers can be chosen so that **every shorter test fails, with arbitrary arguments throughout**. See the corollary at the end of §3. At larger widths the continuation rule still matters for the general proof about unclipped labels.

For five marks the concrete example is especially simple. All five rows here agree on **every unrestricted test of length at most two**. The three fixed right arguments $131065,131065,123392$ separate them.

| Label | Mask | Final level |
| --- | --- | --- |
| 127742 | $(0,8)$ | 11 |
| 125694 | $(0,8)$ | 12 |
| 121598 | $(0,8)$ | 13 |
| 113406 | $(0,8)$ | 14 |
| 129790 | $(0,8)$ | $\infty$ |

## 1. A bit for every first return

Write $L_a(b)=a*b$. Assume the finite LD table has $e*a=a$, $a*e=e$, and $a\le b$ iff $L_a^3(b)=e$ is a total preorder. Write $d(a)$ for its level, $a(i)$ for the resulting action on levels, and $\infty=d(e)$ for the terminal level. An action is strictly increasing until saturation, fixes everything below its own level, then strictly raises each ordinary level. A mask lists its visible outputs.

As in [Copies, §1][copies], identify labels that no term with parameters can distinguish by testing equality to $e$. This preserves the levels. Put $U_i=L_v^3$ for $d(v)=i$ and $A_i=U_i[A]$. In the quotient $U_i$ is independent of the choice of $v$. These projections commute, composing to the lower cut. They clip lower masks to outputs strictly below $i$. Every nonidentity element of $A_i$ kills all levels from $i$ on and stays in $A_i$ under right multiplication. Every multiplier at or above $i$ fixes $A_i$ pointwise. For a word $F$ of left translations,

$$
F L_a=L_{F(a)}F,\qquad F U_i=U_{F(i)}F.
$$

Write $i^+$ for the next actual level, possibly $\infty$. The only label in $A_{i^+}$ at level $i$ is the cut $K_i$. Indeed any such label kills its own level, hence acts by $U_i$ since its translation is idempotent by LD. Its translates also kill their own levels. Thus two such cut labels pass all term tests alike. Under any $F$, the image of $K_i$ is the corresponding cut at $F(i)$, using $K_\infty=e$.

Fix $a\in A_p$ different from $e$. Consider the labels $b\in A_{p^+}$ with $U_p b=a$. For any list of right arguments write $b[w]$ for the left-associated product beginning with $b$. A first return for $a$ is a word $w$ for which $a[w]=e$ but no proper prefix has this property. Since a proper label in $A_p$ ignores everything in an argument beyond its projection to $A_p$, one may use arbitrary ambient arguments.

For every such $w$ record one bit for $b$,

$$
\beta_b(w)=
\begin{cases}
0& b[w]=e,\\
1& b[w]=K_p.
\end{cases}
$$

These exhaust the possibilities. Indeed the projections of the products for $b$ give those for $a$ until the first return, because each proper intermediate label below level $p$ in $A_{p^+}$ kills level $p$. To see the last fact, the action strictly raises each input from its first move, so the input $p$ already saturates. Thus $L_b U_p=L_b$, and the same holds at each such intermediate label.

Two labels over $a$ are indistinguishable by **all** right tests reading the final level iff these bit functions agree. Before the first return both levels are determined by the projected calculation. At the return the bit gives the exact label, and afterwards the same arguments give identical answers when the bits agree.

Equivalently they pass all term tests with parameters **internal to $A_{p^+}$**. Indeed the relation on this cut of having equal projection and passing the same right tests is a congruence. Right multiplication preserves the relation up to a common first return, after which the outputs coincide. Every proper left multiplier of the cut ignores the difference since it kills level $p$. The identity multiplier does nothing. Conversely final levels are detected by comparisons, which are term tests for equality to $e$. External left multipliers need not ignore the difference. See the [endpoint example](loss.md).

### The endpoint law

For $d(x)=p$ and $x(p)=q<\infty$ write

$$
T_x=U_{q^+}L_x.
$$

If $b$ lies over $a$ as above, $T_x b$ lies over the **same** $a$, now in $A_{q^+}$ with $U_q(T_x b)=a$. This follows from $U_q L_x=U_p$ as in [Copies, §2][copies]. Its bit function is exactly $\beta_b$, on the same first-return words of $a$.

To prove it, $T_x b$ kills $p$. At the predecessor $j$ of $p$, $b(j)$ is either $p$ or $\infty$, so $(T_x b)(j)$ is either $q$ or $\infty$. There is no later visible output in $A_{q^+}$. The case of no predecessor cannot arise with $a\ne e$. Consequently $L_{T_x b} T_x=L_{T_x b}$, by applying $L_z L_v=L_z$ whenever $z*v=e$. Hence

$$
(T_x b)*y=T_x(b*y)
$$

for every argument. This proof repeats until the first return, when $T_x$ sends $K_p$ to $K_q$ and $e$ to $e$.

In particular every realized bit function at $p$ also occurs over $a$ at $q$. Different functions cannot coalesce. There is no need to move any test parameter or to invert a label map.

Now let $x$ be a genuine crossing, so $x(q)=r<\infty$. The label $x*x$ starts at $q$ and sends it to $r$. With $v=U_{r^+}x$ we have on the whole table

$$
\boxed{T_{x*x}T_x=U_{r^+}L_x^2=L_v^2=L_v T_x.}
$$

Transport gives the first equality using $L_{x*x}L_x=L_x^2$ and $(x*x)(q^+)\ge r^+$. For the others use $L_v=U_{r^+}L_x$ by clipping, and $x(q^+)\ge r^+$. Thus the actual second application of $v$ copies the same bit function again. Any other sequence of increasing endpoint transfers from $p$ to $r$ gives that function too. If $r$ is the last ordinary level, the internal tests are the full tests, so all those final labels agree in the quotient.

This is a law about distinctions visible within the endpoint cut. It does not assert injectivity on arbitrary ambient labels.

## 2. Unclipped products with a fixed lower test

Fix $g<p$. Allow another right argument while the current state $z$ is proper and **kills level $g$**, meaning $z(g)=\infty$. Call this the guard. Stop at the first failure, still recording the last answer.

Let $b\in A_{p^+}$, and let $F$ be any word in multipliers of level at least $p$ with $F(p)<\infty$. Then $F$ preserves and reflects the guard at every reached state. It transports the full tree of allowed tests, with the same arguments, by

$$
(Fb)[w]=F(b[w]).
$$

Indeed, $F$ fixes $g$ and $(Fz)(g)=F(z(g))$. Every nonidentity source state up to stopping lies in $A_{p^+}$. Hence every ordinary level of the state or output on $g$ is at most $p$, and remains visible under $F$. This proves both directions of the guard test. If $z$ passes, so does $y*z$ for any factor $L_y$ at level at least $p$, since $y$ fixes $g$. Then $y*z$ kills $y$ and

$$
(y*z)*h=(y*z)*(y*h)=y*(z*h).
$$

Apply the identity through the word, then through the successive probes. This proves the claim, including the last answer even if the next probe is forbidden.

Take $F=L_x$ and $L_x^2$. Every bit at a first return reached by such a test is now read as $e$ or the corresponding actual cut at $q$ and then at $r$, without imposing endpoint projections. A third iteration need not reflect anything at $p$ since $x(r)=\infty$.

## 3. A common long test before and after a crossing

Assume $P(k)$ for $k\ge5$, meaning every increasing triple of $k$ marks is a trajectory. Use the subalgebra generated by the witnesses for consecutive triples and $e$, followed by term reduction. Distinctions here imply distinctions between original representatives. Equalities are stated in this reduced subalgebra. The [earlier proof][earlier] gives levels $x_0=1,x_1=2,\ldots,x_n$ and labels

$$
c:0\to1\to2,\qquad b_i(1)=x_i,\quad b_i(2)=x_{i+1},\quad d(b_i)=1.
$$

Put $u_i=U_{x_{i+1}} b_i,\ w_i=u_i*c$ for $1\le i<n$. The mask of $u_i$ is $(0,x_i)$, and $w_i$ maps $[0,x_i)$ into $[x_i,x_{i+1})$, taking 0 to $x_i$ and saturating at $x_i$.

Use the descending indices $n-1,\ldots,3$ and then 1. **Omitting 2 leaves a crossing available above the final test.** For a prefix $S$ of the indices above 2, let $F_S$ be the composition of $L_{w_i}$ for those indices, smaller indices applied first. Write $F$ for the full composition above 2. It is visible on every level below $x_3$.

Set

$$
g=F(2),\quad t=F(w_1(1)),\quad
h=F((b_1*c)*b_1),\quad x=F(w_2*c).
$$

Then $g<t<P=F(x_2)$. By transport $h$ starts at $t$ and sends it to $P$. Also $x:P\to Q\to R$ with $Q=F(w_2(1))$ and $R=F(w_2(2))$. Indeed $w_2$ is visible at 0, 1 and 2, and all three outputs are below $x_3$.

### The pair and its test

Begin in the image $F[A]$ with the two labels $F(u_1)$ and its clip at $t$. They agree through a single probe on that image's levels. Multiplying first by $F(c)$ and then by $F(b_1)$ reads $t$ and $\infty$. Lift the pair outwards as in [§§3–4 of the earlier proof][earlier]. At each enclosing index $i$, with $S$ the preceding larger indices, multiply both current labels on the right by $F_S(u_i)$. Replace the first test argument $F_{S\cup\{i\}}(c)$ by two copies of $F_S(c)$.

For precision, the argument domains are the starting algebra for the first two probes, then the images by prefixes $F_S$ of lengths $1,2,\ldots,n-3$, respectively. The earlier changing-domain proof applies because each new image is generated by the images of the original generators. Its first three levels are the images of 0, 1 and 2 whenever another step is required. In that proof the only branch able to distinguish at an outer step is the one reducing two arguments to one in the next image. Thus the first distinguishing length is $2+(n-3)=n-1$. At minimum width every relevant local gap is empty and the earlier unrestricted argument applies.

Every proper prefix on the displayed distinguishing path kills $g$. In the inner pair this follows from $u_1(2)=w_1(2)=\infty$ and transport, also for the clipped label. Each outer lift introduces only the starting label and its product by $F_S(c)$ before rejoining the old calculation. These kill $F_S(2)$ and $F_S(x_i)$ respectively by the lift formulas. Both levels are at most $g$, since the next image starts at $F_S(x_i)$.

The final pair has the form $b',U_t b'$ by homomorphicity of the cut and the fact that the inner pair had this form. Replace $b'$ by $b=U_{t^+}b'$ in the ambient reduced subalgebra and put $a=U_t b$. This extra clip avoids relying on adjacency of $t$ to its successor in an image algebra. No earlier distinction can be introduced by a common output clip. Until a first identity the new products are the clips of the old ones, and at a simultaneous identity the two calculations thereafter agree. The displayed proper prefixes have level at most $g<t$, so the test still reads $t$ and $\infty$. Its proper prefixes still kill $g$. Both starting masks are $(0,x_{n-1})$.

### Five coexisting labels

Consider

$$
b,\qquad h*b,\qquad L_x(h*b),\qquad L_x^2(h*b),\qquad a.
$$

They share the same mask since the multipliers fix its inputs and outputs, including the first saturated input. The same length-$n-1$ word reads $t,P,Q,R,\infty$ respectively. This follows from §2 at starting level $t$ using the words $1,L_h,L_xL_h,L_x^2L_h$. For $a$ use clipping. One more application of $L_x$ to the fourth label gives $a$ since $L_x^3=U_P$ and $U_P L_h=U_t$.

No shorter **guarded** test in the specified domains separates any two of these five labels. Indeed before the first return of the projected state $a$, each proper prefix of $b$ has the same level below $t$ as that of $a$. Those levels are fixed by all four words. Whenever the prefix passes the guard for $b$, it passes for $a$ too. Until a distinction, an earlier simultaneous identity makes both calculations stop. Thus any shorter test allowed for all five gives equal readings. More generally the same proof works for any of the pairs, taking a test to be admissible only while both states pass the guard.

Without the guard the endpoint-clipped copies still have the original first-return bit function by §1. This gives the corresponding lower bound for ordinary tests in the same domains on those clipped states. The raw labels may in principle be separated earlier by going beyond a guard failure. The distinction between these two claims matters.

### Corollary at the doubling bound

Suppose the number of ordinary levels is exactly $W_k$. There exist five states as above with no domain restriction or guard on shorter tests. One actual crossing produces the last three transitions with no further clipping between them.

First quotient the **whole** table by all term tests. Only then select the subalgebra generated by consecutive witnesses. Do not quotient again inside that subalgebra. It has every ambient level by the width bound, and each global cut restricts to it since the cut can be represented there. Thus the computations with these labels take place in the global quotient. Equality of the results of level tests there gives equality of readings for the original representatives with arbitrary original arguments.

At equality each $x_i=2^i$, and $w_i$ acts by adding $2^i$ on $[0,2^i)$, since $b_i*c$ sends $0$ to $2^i$ and $2^i$ to $2^{i+1}$. Every intervening input is forced by strict increase. Thus $F$ adds $2^n-8$ below 8, and $t,P,Q,R$ are the translates of $3,4,5,6$. The pair $b,a$ above has first distinguishing length $n-1$ for unrestricted arguments. Indeed the innermost pair agrees on every mask input by exact translation. At each outer lift the interval of the [local obstruction lemma][earlier] consists of just its left endpoint. Hence each lift adds one to the unrestricted depth, and the final common clip preserves the displayed separating test.

Choose $H=U_{P^+}h$ and $X=U_{R^+}x$. Then $H$ sends $t$ to $P$, and $X:P\to Q\to R$ is still a genuine crossing. The element $H*b$ is exactly the endpoint transfer of $b$, lying in $A_{P^+}$. Since $P^+=Q$ and $Q^+=R$, transport gives

$$
L_X U_{P^+}=U_{Q^+} L_X.
$$

In particular $X*(H*b)$ already lies in $A_{Q^+}$. The next product lies in $A_{R^+}$ by the choice of $X$. These two actual products are precisely the two endpoint transfers of §1. The third product is $a$ because $U_P L_H=U_t$. The first-return bit function therefore gives the same length-$n-1$ test with readings $t,P,Q,R,\infty$, and no shorter test can separate any two. In detail, before that length a first return of $a$ must have bit zero for $b$. The four non-reset states all return to $e$ simultaneously, after which every continuation is identical. A word with no such return reads the same lower level on all five states.

Attainment of the width bound at larger $k$ remains a hypothesis here.

## 4. Check and limits

Run [check.py](check.py) with the directory containing the five-mark [construction and probes][five] as its only argument. It constructs the sample, checks the test and every shorter probe by row periods, and verifies the two endpoint identities on 12,843 crossing and source-label pairs.

The preserved information is a whole family of first-return choices, including the universal answers on shorter tests in the indicated domains. The argument does not make a long orbit of a single multiplier. In particular it gives no reflection or consistency lower bound by itself.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
[copies]: ../2026-12-26-huge-lower-3/copies.md
[earlier]: ../2026-12-26-huge-lower-3/README.md
[five]: ../2026-12-26-huge-elementary-2/README.md
