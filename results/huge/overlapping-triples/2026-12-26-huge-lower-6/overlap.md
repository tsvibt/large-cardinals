> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-6/overlap.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 6 links remapped. Not peer reviewed.

# An exact local loss and a test with one more crossing

[Previous comparison][old] · [Elementary construction][construct] · [Numerical checks](overlap.py)

**Yes, loss is possible with arbitrarily many earlier overlapping crossings.** In the [explicit construction][construct] take $q_j=2^{2^j}$. The four levels $0,1,q_j,q_{j+1}$ realize all their triples. For $j\ge2$ one has

$$
\lambda(0,1,q_j)=2^j,\qquad \lambda(1,2,q_j)=j,\qquad
\mu(1,q_j,q_{j+1})=1.
$$

The example for $j=2$ needs exactly 257 levels. Section 2 explains why these counts are forced by the displayed locations and proves a second result. **Every six-mark witness** yields an instance of the loss in a subalgebra while retaining a whole five-mark block before the last step. This deduction from a given witness is independent of the construction.

The catch is that the last step we choose can lose an important connection to the earlier chain. A row at the **starting point of the earlier chain** carrying that point through both new endpoints makes the loss to one step impossible. Below we isolate a sufficient condition for nonprimitive recursive growth that tests only this sort of overlap. It needs no quantification over translations. The general case of the condition remains open.

## 1. Notation

Use the [finite algebra of P][P] with identity $e$, left distributivity $x*(y*z)=(x*y)*(x*z)$, $e*y=y$, $y*e=e$, and total preorder $x\le y$ defined by $L_x^3(y)=e$ with $L_x(y)=x*y$. Use ordinary levels $0,\ldots,N-1$ below the top $\infty$. Write $d(x)$ for the level of a label and $x(t)$ for its action on levels. A **triple** $a\to b\to c$ is exact. It means $d(x)=a$, $x(a)=b$, $x(b)=c$ for one label $x$. $P(k)$ requires every triple on a set of $k$ ordinary marks. We write $w(k)$ for the minimum $N$.

We use the [elementary action and generation arguments][rules]. Left translations and their compositions $F$ transport triples by acting on all three entries whenever the last remains ordinary. A row fixes all levels below its own, raises all ordinary levels from its own onwards, and is strictly increasing until saturation. Two consecutive triples on four points imply all four triples. Indeed for $g:a\to b\to c$ and $x:b\to c\to d$ use $x*g$ and $(x*x)*g$. Consecutive triples give all triples by induction on span.

A **weak step** from $u$ to $v$ based at $a$ requires an exact $a\to u\to r$ with $r\le v<\infty$. A chain uses one base throughout. As in the [growth note][old], let

* $\lambda(a,b,c)$ be the maximum number of weak steps based at $a$ starting exactly at $b$ and ending at or before $c$,
* $\mu(a,b,c)$ be the maximum with starting point anywhere in $[b,c]$.

A zero-step chain is allowed. A nonempty chain may stretch its last step to a later target. These functions measure the whole specified table, including unmarked levels.

Two facts will be used repeatedly. First, a length-$l$ chain based at $a$ from $b$ to at most $c$ implies $c-a\ge2^l(b-a)$, because each step maps the old interval strictly increasingly into the next one. Second, given $a\to b\to p$ and a length-$l$ chain based at $b$ starting at $p$ and ending by $c$, we get $\lambda(a,b,c)\ge2^l$. Start with the single step $b,p$ based at $a$. Each row for the old chain fixes $a$ and sends $b$ to the current endpoint. Append the image of the current list under this row and enlarge the new last target as needed. This doubles the length each time.

## 2. The local counterexample

### How to keep all four triples when minimizing the last endpoint

Generate a subalgebra using $e$ and one row for every consecutive marked triple. Renumber the remaining levels. Write $a,b,p$ for the first three marks and $g_0,g_1$ for the first two generators. In this subalgebra $a$ is the lowest level, since products cannot lower the level of the right argument.

**Lemma.** Whenever $x$ witnesses $b\to u\to v$, there is a witness to $a\to b\to u$.

Follow the rightmost leaf of a term giving $x$. It gives $x=F(g_i)$ for a composition of left translations by elements of this same algebra. Since $d(x)=b$ and the level action is extensive, only $i=0,1$ are possible.

* If $i=1$, $F$ fixes $b$ and therefore also $a$, and $F(p)=u$. Use $F(g_0)$.
* If $i=0$, then $F(a)=b$ and $F(b)=u$. The composition is a single left translation. Indeed $L_r L_s=L_{r*s}L_r$, and replacing a pair of proper factors this way increases the sum of their levels or swaps unequal levels so the next replacement increases the sum. Eventually one factor is the identity. Reduce the whole word by pairs. Since $a$ is bottom and moves, the resulting row has level $a$.

Thus every such step already completes an exact four-mark configuration on $a,b,u,v$. An alternative proof works for generators consisting just of $g_0:a\to b\to p$ and a list of rows at $b$ whose first images $u_i$ all have witnesses to $a\to b\to u_i$ inside the generated table. For a rightmost generator at $b$ apply $F$ to its corresponding witness. In particular an exact chain at $b$ starting at $p$ suffices, by successive four-point completions.

### Choosing the last step

Suppose there is a threshold $s$ with $n$ earlier weak steps from $p$ to at most $s$ based at $b$, and at least one exact triple $b\to u\to v$ with $u\ge s$. Among **all** such triples choose one with minimum $v$. Put $C=u$, $D=v$. Then

$$
\boxed{\lambda(a,b,C)\ge2^n,\qquad \mu(b,C,D)=1.}
$$

The first inequality follows by dropping a base. For the second, the chosen row supplies one step. Two steps would give a first step with actual endpoint strictly below $D$, contradicting minimality. The lemma gives all four triples on $a,b,C,D$. The earlier chain still starts at $p$ and can end at $C$. Only its final target may have needed enlargement. The exact triples of the initial marked block up to $s$ are unchanged.

For $n\ge2$ this violates the [logarithmic comparison even with the extra premise of its §6][old], already with the identity as translation. There is no assumption that $C,D$ are the original last two marks.

**Six marks suffice.** Start with $a,b,p,r,s,t$. The earlier steps use $b\to p\to r$ and $b\to r\to s$. The row $b\to s\to t$ guarantees a candidate. The five marks $a,b,p,r,s$ retain all ten of their triples. In fact the same argument works with arbitrarily long initial marked blocks, given the corresponding witnesses. This argument uses a given witness to $P(k)$. We do not know an explicit six-mark table.

There is a useful size check. Given $n$ earlier steps and even one later step as above, concatenation gives $n+1$ steps based at $b$. Dropping the base and counting distance gives

$$
D-a\ \ge\ (b-a)\,2^{2^{n+1}}.
$$

For two earlier steps this costs at least 257 ordinary levels. If that bound is attained the earlier capacity at $a$ is exactly 4 and the later capacity at $b$ exactly 1, even without minimizing. Indeed $C-a\ge16(b-a)$, and each later step can append a copy of the entire earlier chain at $a$.

### Sharp examples

The construction supplies $0\to1\to2$ and all the $1\to q_i\to q_{i+1}$ through the requested index. The chain based at 1 gives the two lower bounds at $q_j$ in the introduction. One extra step before $q_j$ at either base would contradict the distance bound, after dropping to 0 if necessary. If two steps were possible from at least $q_j$ to $q_{j+1}$ at base 1, the same reasoning would require $q_{j+1}\ge 2^{2^{j+2}}$. Thus the counts are exact and independent of any unlisted rows. In fact $\mu(1,q_j,q_{j+h})=h$ by the same reasoning for all $h\ge1$ available in the table. Closure of the displayed generators keeps the triples and hence the counts.

### Many losses in the same table

Beginning at any threshold $s_0$ repeat the minimum-endpoint choice, taking $s_{i+1}=v_i$ after choosing $b\to u_i\to v_i$ with $u_i\ge s_i$. If a chain of length $l$ is available starting at or after $s_0$, this procedure lasts at least $l$ steps. By induction its $i$th end is no later than the corresponding end of any competing chain. This also proves

$$
\mu(b,u_i,v_j)=j-i+1\qquad(i\le j).
$$

For the upper bound a longer competing chain would finish its first $j-i+1$ steps before $v_j$, whereas the greedy choices from $u_i$ have earliest possible ends. Each pair $u_i,v_i$ gives all four triples with $a,b$. If $n$ earlier steps were available from $p$ to $s_0$, then $\lambda(a,b,u_i)\ge 2^{n+i}$. Hence there can be many losses on a common lower pair, with long chains on both sides if the last bound is enlarged to $v_j$. For $i<j$ we make no claim that $b\to u_i\to v_j$ is exact. Nor do the individually complete four-point configurations automatically form a single larger marked set.

## 3. What the minimization must lose

Suppose now that a row witnesses $p\to C\to D$ with $b<p<C<D$. It fixes $b$, so it transports a whole $b$-based chain from $p$ to $C$ into one from $C$ to $D$. In particular

$$
\lambda(b,C,D)\ \ge\ \lambda(b,p,C).
$$

The very same conclusion holds for a weak step at $p$ from $C$ to $D$. With two earlier steps this rules out such a row in the example of §2. In a configuration with a spare **marked** $p$ this row is mandatory. It also persists after any translation keeping $D$ ordinary.

The distinction matters. The question for a lower bound concerns loss relative to the chain at $a$, which can be exponentially longer than the chain at $b$. Merely copying the $b$-chain may still leave a deficit. The following test separates this issue from the failure in §2.

## 4. A sufficient growth test restricted to linked crossings

Consider consecutive marks $a<b<p<t$ in a witness. For every pair of actual rows

$$
p\to t\to r,\qquad p\to C\to D,\qquad r\le C,
$$

test the inequality

$$
\boxed{\displaystyle
\mu(b,C,D)\ \ge\ \big\lfloor\log_2\lambda(a,b,C)\big\rfloor^2.}
\tag{*}
$$

Here $r,C,D$ need not be marked. This is an ordinary calculation on one table. Only two earlier seeds $a\to b\to p$, $b\to p\to t$ are needed from the marks. There is no quantifier over translations. The new test asks for more steps numerically than the previous logarithmic test, on a different, more restricted set of instances. Neither implication between the two criteria is needed.

**Theorem.** The minimum width among witnesses in which every consecutive quadruple passes $(*)$ eventually exceeds every primitive recursive function. Equivalently, any sequence of such witnesses has this lower bound as the number of its marks grows. The theorem is conditional when applied to unrestricted $w(k)$.

**Proof.** On nonnegative integers put

$$
G_0(m)=2^m,\qquad G_{j+1}(0)=1,\qquad
G_{j+1}(m+1)=L+\lfloor\log_2 G_j(L)\rfloor^2,
\qquad L=G_{j+1}(m).
$$

Each $G_j(1)=2$. The functions are increasing, by induction.

Let $z_0<\dots<z_{k-1}$ be the marks. We claim that whenever a chain of length $m$ at $z_{j+1}$ begins at $z_{j+2}$ and ends at or before $y$, then

$$
\lambda(z_j,z_{j+1},y)\ \ge\ G_j(m).
$$

At $j=0$ this is the doubling argument of §1. For the step from $j$ to $j+1$ put $a,b,p,t=z_j,z_{j+1},z_{j+2},z_{j+3}$ in that order. Induct on chain length at $p$. For zero steps use $b\to p\to t$. For one step use doubling to get two steps at $b$.

Suppose there are $m+1$ steps with $m\ge1$. Write $C$ for the starting point of the last step and $D$ for its actual last image, so $D\le y$. The first step gives $p\to t\to r$ for some $r\le C$. The preceding $m$ steps give a chain at $b$ of length at least $L=G_{j+1}(m)$ from $p$ to at most $C$. Take its first $L$ steps. The smaller-$j$ claim gives $\lambda(a,b,C)\ge G_j(L)$. Now $(*)$ gives the required increment at $b$. Stretch the end of the nonempty old chain to the beginning of this new chain and concatenate. This proves the claim.

In particular $\lambda(z_j,z_{j+1},z_{k-1})\ge G_j(k-j-3)$ by using the original marks as the chain. We give the growth details because simply removing the square from $(*)$ in this argument would leave $G_j(m)=2^m$ at **every** index.

### Growth of the recurrence

Set $R_j(n)=\lfloor\log_2 G_j(n)\rfloor$. For $n\ge1$,

$$
2^{n-1}\le R_1(n)\le 2^n-1,
$$

since $G_1$ starts with $G_1(1)=2$ and replaces $L$ by $L+L^2$, between $L^2$ and $2L^2$. The $G_j$ are nondecreasing in $j$ by this first comparison with $G_0$ and induction in the recurrence. Hence for $j\ge2$ and $n\ge1$,

$$
R_j(n+1)\ge 2(G_j(n)-1)\ge G_j(n)\ge 2^{R_j(n)}.
$$

It follows for every $j\ge1,t\ge1$ that $R_j(2^t)\ge2^{R_j(t)}$. For $j=1$ use the two bounds on $R_1$ directly. Thus, putting $s=R_{j+1}(n)$ for $n\ge1$,

$$
G_{j+1}(n+1)\ge R_j(G_{j+1}(n))^2
\ge R_j(2^s)^2\ge2^{2R_j(s)}.
$$

In particular $R_{j+1}(n+1)\ge R_j(R_{j+1}(n))$.

For comparison put $H_0(t)=t+1$ and $H_{i+1}(t)=H_i^{\,t}(t)$, where the superscript denotes iteration. As in [the earlier growth proof, §3][old], each primitive recursive function is eventually majorized by some fixed $H_i$ on the maximum input. Composition costs a fixed number of iterations of a common bound. Recursion up to input $t$ costs at most $t+1$ iterations, absorbed by going up two indices. One may include a fixed large constant in the maximum to handle small inputs.

Induction gives $R_j(2t)\ge2H_{j-1}(t)$ for $t\ge4$ and $j\ge1$. For $j=1$ use the lower bound on $R_1$. For $j+1$ start with $R_{j+1}(t)\ge2t$ and apply the previous iteration inequality $t$ times. Finally for fixed $j$ take $t=\lfloor k/3\rfloor$. For all large $k$, $k-j-3\ge2t$. Given any primitive recursive $f$, choose $j$ large enough to bound $\max_{i\le3t+2} f(i)$ by $H_{j-1}(t)$ eventually. The chain bound then exceeds $f(k)$, as does the width. This proves the theorem.

### A numerical distinction at six marks

With six marks $a<b<p<t<C<D$ the ordinary marked triples already trigger $(*)$ with $r=C$. Two earlier steps at $b$ give $\lambda(a,b,C)\ge4$. The new test asks for four steps at $b$ from somewhere at or after $C$ through $D$. Together with the earlier two this gives six, hence at least $2^6=64$ steps at $a$ and at least $2^{64}+1$ ordinary levels. The unconditional bound from the same argument using only the two transported steps of §3 is $2^{16}+1$.

This isolates a smaller construction problem than all of $P(6)$. It would suffice to find just the four rows

$$
0\to1\to2,\qquad 1\to2\to4,\qquad
2\to4\to16,\qquad 2\to16\to65536.
$$

The first three are the [known five-mark pattern][five], also realized in the [new short-row variant](../2026-12-26-huge-elementary-6/endpoint.md). The new row would falsify $(*)$ at the first possible size. Indeed $\lambda(0,1,16)=4$ by doubling and distance. At base 1 we have two steps to 16 and two more to 65536 by transport. A fifth step in the concatenation would require an endpoint at least $2^{32}$. So $\mu(1,16,65536)=2$ while $(*)$ asks for 4. For minimality, any triggering configuration contains two steps based at $p$ preceded by the two lower seeds. Two drops of base give $2^{2^2}=16$ steps at $a$, hence endpoint distance at least 65,536. This width argument does not construct the new row.

### What a small construction would have to supply

The same [fixed-arity Ramsey argument][old] applies. Color every marked quadruple by whether $(*)$ passes for that quadruple in the whole table. A homogeneous positive sequence gives the theorem above. A homogeneous negative sequence supplies, for **every** selected $a<b<p<t$, rows $p\to t\to r$ and $p\to C\to D$ with $r\le C$ failing $(*)$. These rows can depend on the quadruple. Keep the entire table when evaluating them.

In detail let $V(m)$ be the minimum width in the latter case and $B(m)$ the minimum in the positive case, using infinity for an empty class. If $K(m)$ is a strictly increasing primitive recursive bound for the two-color Ramsey number on 4-subsets, then

$$
w(K(m))\ge\min\{V(m),B(m)\}.
$$

Hence eventual domination by $w$ is equivalent to eventual domination by $V$. Use $V\ge w$ in one direction. In the other, for a primitive recursive bound $f$ compare both minima at $m$ with $\max_{i\le K(m+1)}f(i)$ and use monotonicity of $w$ between $K(m)$ and $K(m+1)$. A primitive recursive upper bound on $w$ would give one on $V$ too, since the positive alternative eventually exceeds that bound at $K(m)$ and small cases follow by taking subsets.

This reduction leaves a concrete problem. Can the shortfall persist when the row at $p$ copies the complete earlier chain, yet the demand from the lower base $a$ is much greater? The earliest-endpoint construction cannot answer it by itself.

## 5. What is checked

Run **python3 overlap.py PATH**, where PATH is the [five-mark example directory][five] containing check.py and probes.py. The script checks the completion lemma in the actual table, the interval selection calculation, the spare-point inequality and the first nontrivial recurrence values. The five-mark example has no pair of rows triggering $(*)$ on its marked quadruples. It checks the boundary case of the argument, with only one earlier step. The sharp width estimate explains why a two-earlier-step example cannot occur at that size.

A second optional directory argument points to the [dyadic construction][construct] with its check.py. This verifies the indicated generators and the mixed probes from [the companion note](README.md) at widths 17, 257, 4,097 and 65,537. At each width the checker also tests 4,000 sampled distributivity triples, the preorder and projection laws on their inputs, and sampled homomorphism and composition equations for every active index at that stage. The random seed is fixed. These are finite checks on the lazy implementation. The construction proof is needed for the full result.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
[old]: ../2026-12-26-huge-lower-5/README.md
[construct]: ../2026-12-26-huge-elementary-6/README.md
[rules]: ../2026-12-26-huge-lower/README.md
[five]: ../2026-12-26-huge-elementary-2/README.md
