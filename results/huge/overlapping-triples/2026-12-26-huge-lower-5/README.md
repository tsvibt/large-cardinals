> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-5/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 6 links remapped, one word changed in section 5. Not peer reviewed.

# A growth reduction for the width of overlapping triples

26 December 2026 · [P][P] · [Previous width calculation][earlier] · [Checker](check.py) · [Width, words and the consequence of a weak upper bound](width.md)

**Whether $w(k)$ eventually dominates every primitive recursive function remains open.** A local comparison of chain lengths suffices for that growth. A Ramsey argument reduces the full question to tables in which the comparison fails everywhere in a precise translated sense.

Here $w(k)$ is the least number of ordinary levels of a finite $P(k)$ witness. The bound for the full class uses a minimum over a restricted class. For statements about total functions assume witnesses exist for every $k$. Eventual domination means that for each unary primitive recursive $f$, for **all** sufficiently large $k$, $w(k)>f(k)$. Merely ruling out a primitive recursive upper bound would be weaker.

The new comparison concerns how much room remains to repeat an operation after moving its base one step to the right. If the earlier interval supports a chain of length $L$, even $\lfloor\log_2 L\rfloor$ steps in the next interval are enough. Six marks passing the comparisons force at least $2^{256}$ levels **before** the last mark. The previous doubling argument gives 65,536 there. The known five-mark table passes every comparison. Section 6 weakens the test further in response to a counterexample from the construction branch.

## 1. What to test

Use a finite left-distributive table with $e*x=x$, $x*e=e$, and $x\le y$ iff $L_x^3(y)=e$ a total preorder, where $L_x(y)=x*y$. The top is denoted $\infty$. Write $d(x)$ for the level of $x$, and $x(i)$ for its action on level $i$. In $P(k)$ there are $k$ ordinary marked levels, and for every three $a<b<c$ some $x$ with $d(x)=a$, $x(a)=b$, $x(b)=c$.

We use the [action rules][rules]. A left word $F$ is a composition of left translations, including the empty composition. It acts on levels, strictly increasingly until saturation, and transports rows by $F L_x=L_{F(x)}F$. A row fixes levels below its own and strictly raises ordinary levels at or above its own. Its third iterate kills those levels.

**Weak steps.** Call $u\to v$ a step based at $a<u$ if some row $x$ satisfies

$$
d(x)=a,\qquad x(a)=u,\qquad x(u)\le v<\infty.
$$

The final target can be enlarged freely. A chain is a list of increasing points with a step at a common base between each successive pair. Its length is the number of steps. For $a<b<c$ write

* $\lambda(a,b,c)$ for the maximum length from $b$ through $c$, starting exactly at $b$ and ending at most at $c$, based at $a$,
* $\mu(a,b,c)$ for the maximum with the same base and endpoint bound but allowed to start anywhere in $[b,c]$.

Length zero is allowed. A positive-length chain may always be taken to end exactly at the specified bound. Transport by $F$ preserves a chain when the image of its last bound is ordinary. Both maxima are finite longest-path calculations.

**Comparison.** For any ordinary $a<b<c<d$, call the quadruple good if for **every** left word $F$ with $F(d)<\infty$,

$$
\boxed{\displaystyle
\mu(F(b),F(c),F(d))\ \ge\
\left\lfloor\log_2 \lambda(F(a),F(b),F(c))\right\rfloor .}
\tag{1}
$$

Use 0 on the right for a zero source length. The identity is one test. A saturated fourth image imposes no condition. The chains in (1) use the whole ambient table, including any unmarked levels. Goodness transports whenever the last image is ordinary, by composing words. It also persists if $d$ alone is increased, because fewer words qualify and each remaining target bound increases.

It suffices to test single left translations and the identity. Indeed $L_aL_b=L_{a*b}L_a$. Replacing a pair by $(a*b,a)$ while neither factor is $e$ never decreases the sum of the level indices. A step with unchanged sum has $d(b)<d(a)$, so the next step increases the sum strictly. Thus a factor becomes $e$ and the pair reduces to one translation. Iterate over the word.

### Why this is weaker than asking for a single shift

If an actual row $J$ sends $a$ to $b$ and $J(c)\le d$, the quadruple is good. Its third iterate kills $a$, so $J(b)>c$ since $J(c)$ is visible. Apply $J$ to the source chain to obtain a target of the **full** source length, starting later. After any qualifying $F$, use $F(J)$ in the same way. In contrast, the literal request $J(a)=b,J(b)=c,J(c)=d$ is impossible by the cap.

A row taking $a$ to $b$ can also die by input $c$, with (1) still holding. This happens on all the marked quadruples of the five-mark example. Goodness only asks for lengths, allowing a different collection of witnesses for every translated instance.

## 2. The growth theorem

Suppose there are $s\ge4$ increasing ordinary levels for which every consecutive triple has an ordinary marked-triple witness and **only the consecutive quadruples** need be good. Define functions on positive integers by

$$
D_1(j)=2^{j-1},\quad D_{i+1}(1)=1,\quad
D_{i+1}(j+1)=L+\lfloor\log_2 D_i(2^L)\rfloor,
\quad L=D_{i+1}(j).
$$

Start with $j=1$. For $i=s-3,s-4,\ldots,1$ replace $j$ by $2^{D_i(j)}$. Then the number of ordinary levels before the final one is at least

$$
B(s)=2^j.
$$

In particular $B(4)=4$, $B(5)=16$ and $B(6)=2^{256}$. These are lower bounds for the stated configurations, with no assumption about minimal width.

The following argument adapts [Dougherty, §2, Lemmas 2–6 and Proposition 7][D]. The important change is the use of translated numerical comparisons at the steps where a single embedding would need a visible third move. The logarithm loss in the recurrence is included.

### Two copying arguments

**Dropping a base.** A chain of length $l$ based at $b$ from $c$ to $d$, together with a witness $a\to b\to c$, yields a chain of length $2^l$ based at $a$ from $b$ to $d$. Begin with the one step $b,c$. For each old step $u,v$ append the image of the entire current list under its witness, which fixes $a$, moves $b$ to $u$, and sends $u$ to at most $v$. Identify the common endpoint and enlarge the last target to $v$. For $l=0$ take $c=d$. Also, any length-$l$ chain based at $a$ forces distance at least $2^l$ from $a$ to its endpoint, by doubling at each step. Indeed the witness maps $[a,u]$ into $[u,v]$ strictly increasingly.

**Copying good steps.** Call a list $\delta_0<\cdots<\delta_j$ good over $a,b$ if each $(a,b,\delta_i,\delta_{i+1})$ is good. Suppose $a<b<c<d$ is good and a chain with base $c$ runs from $d$ to $t$ in $l$ steps. Then one gets a good list of $2^l$ steps over $a,b$ from $c$ to $t$. Start with $c,d$. Repeat the same doubling, since the witnesses fix both $a,b$. Here we use the two closure properties after (1), including enlargement of the last target.

### The nested induction

Let $z_0<\cdots<z_j<\eta_0<\cdots<\eta_m$ with $j,m\ge1$. Suppose the $\eta$ list is good over $z_{j-1},z_j$. Require all consecutive quadruples of $z_0,\ldots,z_j,\eta_0$ to be good, and ordinary triple witnesses for every consecutive triple of $z_0,\ldots,z_j,\eta_0,\eta_1$.

**Claim.** There is a length-$D_j(m)$ chain based at $z_j$ from $\eta_0$ to $\eta_m$.

Induct first on $j$, then on $m$. For $m=1$ use the last ordinary triple witness. Suppose the chain to $\eta_m$ has length $L=D_j(m)$ and one more good step to $\eta_{m+1}$ is given. We estimate the chain available one base lower.

* For $j=1$, dropping the base gives length $2^L$ based at $z_0$ from $z_1$ to $\eta_m$.
* For $j>1$, copy good steps using the quadruple $(z_{j-2},z_{j-1},z_j,\eta_0)$ and the length-$L$ chain. This gives a good list of length $2^L$ over $z_{j-2},z_{j-1}$ from $z_j$ to $\eta_m$. Appending copies never edits the first step $z_j,\eta_0$. The smaller-$j$ induction therefore has the required seed triples and gives length $D_{j-1}(2^L)$ based at $z_{j-1}$ from $z_j$ to $\eta_m$.

Apply (1) with the identity to $(z_{j-1},z_j,\eta_m,\eta_{m+1})$. It supplies a chain in the next interval based at $z_j$, of length at least the logarithm rounded down of the quantity just obtained. Enlarge the previous chain's final target to the new starting point. This is why $m\ge1$ matters. Append the new chain and enlarge its end to $\eta_{m+1}$. For $j=1$ this adds $L$ and doubles the length. Otherwise it gives the stated recurrence. If there are more than enough steps, take an initial segment of the needed length and enlarge the last target. This proves the claim.

For the original $s$ levels start the claim at $j=s-3,m=1$ with the last two levels as $\eta_0,\eta_1$. When $j>1$, the second copying argument converts the resulting chain into a good list one stage lower, whose first step is unchanged from the original adjacent seed. Continue downwards. At $j=1$ drop the base once, then use the distance bound. This is exactly the algorithm for $B(s)$.

## 3. Why the conditional lower bound is nonprimitive

For clarity let $G_0(t)=t+1$ and $G_{i+1}(t)=G_i^{\,t}(t)$, with superscript denoting iteration. Every primitive recursive function is eventually bounded by some fixed $G_i$ on the maximum input. Indeed composition costs finitely many iterations after raising all component bounds to a common index. Primitive recursion on an input at most $t$ costs at most $t+1$ iterations of a common bound, bounded by two applications of the next function. Raising the index again absorbs those two. One may work throughout with the maximum of the inputs and a fixed sufficiently large constant, absorbing all small arguments.

For $j\ge1$ and $L\ge1$ we have

$$
D_j(2^L)\ge2^{D_j(L)},\qquad
D_{j+1}(t+1)\ge D_j(D_{j+1}(t)).
$$

The first is direct for $D_1$. All $D_j$ dominate $D_1$ pointwise. Indeed the recurrence with $D_j\ge D_1$ gives the increment at least $2^L-1$ from value $L$, so $D_{j+1}(t+1)\ge2^{D_{j+1}(t)}$. This also proves the first inequality for higher indices. The second now follows by taking logarithms in the recurrence.

Consequently $D_j(2t)\ge2G_{j-1}(t)$ for every $t\ge4$. The base is direct. For the step, $D_{j+1}(t)\ge2t$ and the next $t$ updates each apply at least $D_j$ to the preceding value, so induction gives the required doubled bound.

For each fixed $j$, the algorithm for $B(s)$ reaches index $j$ after $s-3-j$ updates each at least doubling its positive argument. Thus the input there eventually exceeds $2s$, and the final bound eventually exceeds $G_{j-1}(s)$. This proves **eventual domination**.

## 4. An equivalent restricted growth problem

Define $v(k)$ by the same minimization as $w(k)$ with two extra restrictions in the ambient table.

1. **Absorption.** For all marked $a<b<c$, every row $x$ with $x(a)=b$ has $x(c)=\infty$.
2. **Exponential deficits.** For every marked $a<b<c<d$ there exists a left word $F$ with $F(d)<\infty$ and
   $$
   \lambda(F(a),F(b),F(c))\ \ge\
   2^{\,1+\mu(F(b),F(c),F(d))}.
   $$
   The word may depend on the quadruple. It need not fix its first point. This is precisely failure of (1).

An empty minimum is $+\infty$. This convention makes statements about lower bounds meaningful even if these restricted configurations stop at finite size.

Let $R(m)$ be the diagonal two-color Ramsey bound for 4-subsets. A primitive recursive upper bound suffices. For instance take $R_1(m)=2m$, then $R_i(m)=(L+1)2^{\binom{L}{i-1}}$ where $L=R_{i-1}(m)$, and put $R=R_4$. Choose $L$ points in order, repeatedly halving the remaining pool so the color of each newly completed $(i-1)$-subset with any one later point is constant. There are at most $\binom L{i-1}$ halvings and $L$ points removed. The induced coloring of $(i-1)$-subsets finishes the induction.

Put $K(m)=R(R(m)+1)$. For $m\ge4$,

$$
\boxed{\quad w(K(m))\ \ge\ \min\{1+B(m),v(m)\}.\quad}
$$

Here is the proof, including which table supplies the comparisons.

* Color 4-subsets by existence of a row $J$ taking the first point to the second and the third to at most the fourth. Keep $R(m)+1$ homogeneous marks. In the positive case all the selected quadruples are good by §1 and we are done.
* In the negative case let $t$ be the last selected mark. Project by the cut just **above** $t$ and discard $t$ from the marks. For this projection choose a label $u$ at the next level, possibly $e$, and use the image of $L_u^3$. This is a homomorphic image inside the original table, keeping every level through $t$. The comparison is inherited. For every triple of the remaining marks no original row carrying its first point to its second can take its third to a value $\le t$, by using $t$ as fourth point. Thus all such rows in the image kill the third point. This is literal absorption.
* Now color 4-subsets of the remaining $R(m)$ marks by (1), **using this entire projected table throughout**. Keep $m$ homogeneous marks. Positive gives §2. Negative gives both restrictions defining $v(m)$. Do not clip again or pass to a smaller subalgebra at this stage. Those operations could remove the translated deficit witnesses.

In the first two positive cases the distance bound supplies at least $1+B(m)$ ordinary levels. In the final case projection never increased width.

Therefore $w$ dominates every primitive recursive function eventually **if and only if** $v$ does. One direction uses $v\ge w$. For the other, given a primitive recursive $f$, choose a nondecreasing primitive recursive majorant $f^*$. Apply the two domination assumptions for $B,v$ to the primitive recursive function $f^*(K(m+1))$. For all sufficiently large $m$ and $K(m)\le k<K(m+1)$, monotonicity of $w$ and the boxed inequality give $w(k)>f(k)$.

There is also a separate equivalence for the weaker issue of having a primitive recursive majorant. If $w\le f$, then eventually $1+B(m)> f(K(m))$, forcing $v(m)\le f(K(m))$. All earlier $v$ are finite by downward closure of the restricted configurations and can be bounded by a constant. The converse is immediate.

### What absorption says algebraically

Let $a<b<c$ be marks, $x(a)=b$ and $d(h)\ge c$. In a restricted table,

$$
x*h=e,\qquad L_x L_h=L_x,\qquad
L_{h*x}=L_h L_x.
$$

Indeed $h*x$ still takes $a$ to $b$ since $h$ fixes both points. Thus it too kills $h$, so $L_{h*x} L_h=L_{h*x}$, and LD gives the last identity. With $d(g)\ge c$ as well, one gets

$$
(h*x)*(g*y)=h*(x*y)
$$

for **every** $y$. The entire right variation by $g$ disappears at the level of labels. Conversely $x*h=e$ for one $h$ at level $c$ already tests the required saturation of that row.

These equations hold no matter how the labels are generated. Clipping a single generator at its endpoint only controls that generator and its lower projections. A translate by an action moving the endpoint need not belong to that old cut. For instance $F U_i=U_{F(i)}F$ transports a bound to one potentially farther up. Consequently the clipped normal form alone gives no proof here that all rows in a generated table satisfy absorption.

## 5. Checks and a counterexample

[check.py](check.py) takes the directory of the [five-mark example][five] as its argument. Run with Python and assertions enabled. It checks absorption over the full table, constructs chain lengths by dynamic programming and tests all qualifying translations using the single-row reduction. For the marked quadruple $(0,1,2,4)$ it finds 30 translated instances. The other four quadruples have just one each. All pass (1), despite every marked triple satisfying absorption. In particular the second restriction is doing real work.

### Why the ambient table matters

The [long-crossing construction][long] illustrates a genuine deficit. Put $q=2^m$ for $m\ge4$ and take its crossing $1\to q\to q^2$ together with every triple from 0 on the powers of two through $q^2$. On the four marks $0,1,q,q^2$ the identity word already gives $\lambda=m$ and $\mu=1$. The first value follows from doubling and the available powers. For the second, any candidate $x$ based at 1 with $x(1)=u\ge q$ and $x(u)\le q^2$ carries the power-of-two steps through $q$ to steps based at 0, since it fixes 0. Hence $q^2\ge x(u)\ge x(q)\ge qu$, forcing $u=q$ and $x(u)=q^2$. No second step fits. This example shows that the numerical condition is an extra hypothesis even at four marks.

In contrast, take **any four marks**, first clip through the fourth, then keep only the algebra generated by their two consecutive witnesses and the identity. The [adjacency lemma][adj] makes the first three levels consecutive, so $\lambda=1$. Every qualifying word fixes all levels since the fourth mark is the last available level. Thus (1) always holds in this smaller algebra. This is precisely the loss of source chains that the two-stage reduction avoids.

The missing result is a growth lower bound for $v$. In particular, fullness of the overlapping triples has not been shown to forbid a long sequence of translated exponential deficits. Their locations can differ from one quadruple to another. If one could bound the number of marks in such a configuration by an absolute constant, the reduction would already prove the desired result. Even an unbounded family would suffice if its minimum widths can be proved to dominate all primitive recursive functions. No such bound is claimed here.

## 6. The comparison is only needed after two earlier steps

Here is a refinement prompted by the example in §5. It gives the same $B(s)$ with a weaker hypothesis. In each translated test write $(A,B,C,D)=(F(a),F(b),F(c),F(d))$. Always require $\mu(B,C,D)\ge1$, which is automatic for marked quadruples. **Require (1) only when** there are ordinary points $B<p<v<C$ with

* an actual triple $A\to B\to p$, and
* two weak steps $p\to v\to C$ based at $B$.

In particular the two earlier steps and the requested new steps all use the **same base** $B$. As before, the earlier steps need not use the same row.

**Proof.** The modified condition still transports and still permits enlargement of the fourth point, since the extra premise uses only the first three. Thus both copying arguments go through. The only place that invokes (1) itself is the passage from $\eta_m$ to $\eta_{m+1}$ in the nested induction. For $m=1$ the required increment is exactly one, since $D_i(1)=1$ and $D_i(2)=2$ at every index. So the unconditional one-step requirement suffices. For $m\ge2$ the chain already built from $\eta_0$ to $\eta_m$ has length $D_j(m)\ge2$ based at $z_j$. Take $p=\eta_0$, take $v$ to be its first successor, and stretch the second step to end at $\eta_m$. The seed triple $z_{j-1}\to z_j\to\eta_0$ supplies the other premise. The original proof can now apply (1) with the identity exactly as before.

For the Ramsey reduction of §4 one can therefore require the two extra premises at **each** translated deficit witness. A positive first coloring still suffices, since the selected marks supply the unconditional step. The second coloring uses the modified condition. All marked quadruples and their qualifying images have that unconditional step, so a negative color certifies the two premises as well as the deficit. This imposes no new requirement on $w$.

There is also a useful way to demand **arbitrarily many earlier and later steps** when searching for the obstruction. In a table for $v(1+(m-1)(h+1))$ retain every $(h+1)$st mark starting with the first. Between consecutive retained marks there are $h$ spare marks. For every retained quadruple, take its original deficit witness $F$. All intervening marks survive this same translation through the fourth point. Use $B$ as base and the images of $h$ spare marks between the second and third points followed by $C$. Likewise use $B$ as base and $C$, the $h$ spare images after it, and $D$. Dropping bases as in §2 gives at least $T_h$ earlier steps and $T_{h+1}$ later steps, where $T_0=0$ and $T_{i+1}=2^{T_i}$. The first earlier point also has the required seed from $A,B$ when $h\ge1$. These lower bounds hold **at the very translation witnessing the deficit**. One may take $h=m$ at the cost of starting with $m^2$ marks. Thus a candidate primitive recursive construction for all $k$ would eventually have to accommodate such deficits with long chains on both sides.

**Why the four-mark construction does not settle this version.** Take the raw [long-crossing table][long] of §5 with the four-element base. Its last mark $q^2$ is the highest ordinary level, so a qualifying translation fixes all levels. In this table there is no step at base 1 with endpoint at most $q$.

Indeed, at the first doubling the level-1 rows are upper copies of the base's bottom rows. Their only possible visible first move from 1 is to 2, and they kill 2. In every subsequent doubling, inherited level-1 rows are lower copies. A lower copy either preserves an old trajectory, loses its last point, or replaces a visit to the old top ordinary level by a visit to an equal or later level. In the last case, if it is the first move which is replaced, the new row kills that new point because it is at or above the old top. This follows directly from the lower row rule through the projection. Thus these copies cannot create a step ending at or below $q$ from a row with none. The added $X$ rows have base 0. Every added $Y$ row at 1 has first move at least $q$, so its second move is too late. This proves the assertion by induction.

Consequently the large deficit in §5 is compatible with the modified condition on those four marks. A more discriminating test for a construction is to retain the deficit **while fitting the earlier two steps into the interval**. Even a single such example would still leave the simultaneous many-mark problem open.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
[rules]: ../2026-12-26-huge-lower/README.md
[earlier]: ../2026-12-26-fixed-huge-candidates/README.md
[D]: https://arxiv.org/pdf/math/9205202
[five]: ../2026-12-26-huge-elementary-2/README.md

[long]: ../2026-12-26-huge-elementary-5/README.md
[adj]: ../2026-12-26-huge-lower/README.md
