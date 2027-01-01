> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/square-upper-bounds.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Upper bounds for finite commuting squares

*December 23, 2026. Research note. The model comparisons and the finite-extraction argument below are my deductions. I have not established priority or had them independently checked.*

## 1. The question

On $[0,s]$ for a positive integer $s$, take maps $f$ with $f(s)=s$ and $x<y\Rightarrow f(x)<f(y)$ unless $f(x)=s$. Put $c(f)=\min(\{x:f(x)>x\}\cup\{s\})$. A family is admissible if for every ordered pair $f,g$ in it, some member $h$ satisfies

$$
hf=fg,\qquad c(h)=f(c(g)).
$$

Composition is right to left. Write $P$ for the assertion that for every positive $n$, some such finite family has a member with $0<f(0)<\cdots<f^n(0)<s$. Write LT for unboundedness of the first-row periods of the classical Laver tables.

There are two different comparisons of interest.

- Several theories strictly weaker than Hu's $U_1$ in consistency strength prove $P$. The familiar theories in §2 also prove LT.
- The sufficient condition in §3 dispenses with left distributivity entirely. I get $\mathrm{LT}\Rightarrow Q\Rightarrow P$ and a direct proof of the second implication. I do **not** know if either implication reverses.

No proposed lower bound for $P$ is assumed here.

## 2. Strictly weaker model hypotheses

Write $H(i)$ for existence of an $i$-huge cardinal. Let $T_b=\mathrm{ZFC}+\{H(1),\dots,H(b)\}$ and $T_H=\bigcup_{b\ge1} T_b$. In contrast, $U_1$ is ZFC with the one sentence $\forall i\in\omega\,(i\ge1\to H(i))$.

Consider these extensions of ZFC, each by one sentence. All the quantifiers over $b$ are internal.

| Theory | Extra assertion |
|---|---|
| $C$ | For every $b\ge1$ there is a countable transitive model of $T_b$. |
| $W$ | For every $b\ge1$ there is a countable $\omega$-model of $T_b$. |
| $R$ | Uniform arithmetic $\Sigma^0_1$-reflection for $T_H$. |

An $\omega$-model is required to have the actual natural numbers up to isomorphism. Its other ordinals may be ill-founded. The models for different $b$ need have no relationship.

**Comparison.** Each theory in the following list proves the next one's added axiom and the existence of a set model of the next theory.

$$
U_1\quad\Longrightarrow\quad C\quad\Longrightarrow\quad W
\quad\Longrightarrow\quad R.
$$

Consequently each step is strict in the usual consistency-strength comparison, assuming consistency of the stronger theory. More precisely, the stronger theory proves consistency of the weaker and PA verifies the downward consistency implication. An upward consistency implication provable in PA would violate the second incompleteness theorem for the stronger theory.

**First step.** The proof of Hu [1, Proposition 17.1] gives, uniformly in $b$, an inaccessible rank modeling $T_b$. Take a countable elementary substructure and its transitive collapse. This proves the added axiom of $C$. To obtain a single model of $C$, take any inaccessible $\kappa$. Every countable transitive witness just obtained belongs to $V_\kappa$, since it has countable transitive closure. The satisfaction statements for these sets are absolute. Hence $V_\kappa\models C$.

**Second step.** A transitive model is an $\omega$-model. For the model assertion, let $M$ be just one transitive model of ZFC supplied by $C$. For each $b$, existence of a countable $\omega$-model of $T_b$ is analytic in $b$. Use a real coding a membership relation on the natural numbers, a satisfaction relation for the countable structure satisfying the Tarski clauses, and an enumeration matching its internal naturals bijectively with the ordinary numerals. The remaining checks are arithmetic. Equivalently this is existence of a branch through a tree on finite sequences of natural numbers defined uniformly from $b$.

If $M$ saw no such branch, it could rank the tree by ordinals. That ranking would really be well-founded by transitivity, contradicting the exterior branch. Thus $M$ sees the existence of the required witness for every $b$. It has the correct $\omega$, so $M\models W$. There is no need for $M$ to contain the original transitive witnesses.

**Third step.** Every proof in $T_H$ uses orders bounded by some $b$. Apply the proof inside the corresponding $\omega$-model. Arithmetic truth there agrees with actual arithmetic truth. This proves $R$, indeed full arithmetic soundness of $T_H$ as expressed using satisfaction for the set $\mathbb N$. The extra axiom of $R$ is itself arithmetic. Consequently any one of the $\omega$-models of ZFC supplied by $W$ satisfies $R$, which gives the model assertion.

By Hu [1, Theorem A], $R$ is equivalent over ZFC to $\mathrm{ZFC}+\mathrm{LT}$. Even $\mathrm{PA}+\mathrm{RFN}_{\Sigma^0_1}^{\mathrm{arith}}(T_H)$ suffices for $P$ by the elementary row argument in §4. Mere consistency of $T_H$ is not known here to imply $P$.

One can insert a further strict step between $W$ and $R$. Use ZFC plus uniform **full** arithmetic soundness of $T_H$, expressed by set satisfaction. $W$ proves that sentence, and any supplied $\omega$-model satisfies it, because its satisfaction for arithmetic agrees with ours on all codes. This full soundness principle proves $\operatorname{Con}(R)$ as follows. If ZFC proved the negation of the arithmetic reflection sentence of $R$, so would $T_H$. Full soundness gives the truth of reflection and would also give its negation. The deduction theorem rules out an inconsistency of $R$. For this last comparison the claim is consistency, with ordinary completeness giving a set model.

## 3. A sufficient condition using maps on well-orders

Here is a way to approach $P$ directly. The idea is to allow completions to carry extra information and require only a bound on how far down a change in that information can be detected. A second condition prevents indefinite chains of new completions. Together they force a finite family.

Take an ordinal $\Omega>0$ and a set $A$ of labels with an identity label $1$. Each $a\in A$ acts by a map $f_a$ on $[0,\Omega]$ strictly increasing until it reaches the absorbing top, as in §1. Write $c_a$ for its first moved point, with default $\Omega$. Different labels can induce the same map. The identity acts identically.

We ask for a binary operation $*$, a function $d:A^2\to[0,\Omega]$ measuring length of agreement, and an ordinal-valued rank $\rho$ on labels. The assumptions are the following.

1. $1*b=b$ and the square and first-move rules hold.

   $$
   f_{a*b} f_a=f_a f_b,\qquad c_{a*b}=f_a(c_b).
   $$

2. $d$ is symmetric, $d(a,b)=\Omega$ exactly for $a=b$, and $d(a,1)=c_a$. Agreement obeys

   $$
   d(a,e)\ge\min(d(a,b),d(b,e)).
   $$

   In particular the identity is the unique label acting trivially.

3. Completions respect the following single bound.

   $$
   d(a*b,a'*b')\ \ge\
   \min\bigl(d(a,a'),\,f_a(d(b,b'))\bigr).
   \tag{A}
   $$

4. If $a\ne1$ and $a*b\ne1$, then $\rho(a*b)<\rho(a)$.

Call a nonidentity label $j$ suitable if the orbit starting at $c_j$ reaches $\Omega$ in finitely many steps. Write $Q$ for existence, for every $n\ge1$, of such data with a suitable $j$ for which $f_j^n(c_j)<\Omega$. The well-order and system may depend on $n$. A finite version $Q_{\mathrm{fin}}$ requires both to be finite.

There is no assumption that $*$ is left-distributive or that the labels compose. No continuity axiom at limit ordinals is needed. For infinite orders the finite crossing requirement matters.

### Finite-extraction theorem

**Claim.** The subalgebra generated by $1,j$ is finite. In particular $Q\Rightarrow Q_{\mathrm{fin}}\Rightarrow P$.

*Proof.* Let $B$ be that subalgebra. Every nonidentity member crosses the top in finitely many steps from its first moved point. For the induction step, the two parts of the square rule give

$$
f_{a*b}^i(c_{a*b})=f_a(f_b^i(c_b)).
$$

If $b=1$, the product is the identity. Otherwise a crossing for $b$ suffices.

For each $\delta\le\Omega$, identify $a,b\in B$ when $d(a,b)\ge\delta$. This is an equivalence relation. All the maps are inflationary by transfinite induction, so (A) makes it a congruence. Let $B_\delta$ be the quotient. The identity class consists of exactly the labels with $c_a\ge\delta$.

If $B$ is infinite, choose the least $\delta$ with $B_\delta$ infinite. Such a $\delta$ exists by separation at $\Omega$, and $\delta>0$.

Fix a nonidentity class $u$ of $B_\delta$, with representative $a$. Some $\beta<\delta$ has $f_a(\beta)\ge\delta$. Indeed start at $c_a<\delta$ and take the last step before the orbit crosses $\delta$. By (A),

$$
d(b,b')\ge\beta
\quad\Longrightarrow\quad
d(a*b,a*b')\ge\delta.
$$

Hence $u$ has only finitely many different products $u*v$ in $B_\delta$, because $B_\beta$ is finite by minimality. This argument uses one smaller cutoff per left factor, with no assumption of a common cutoff.

Assign each nonidentity class the minimum rank of its representatives in $B$. Every edge $u\to u*v$ with both endpoints nonidentity strictly decreases that rank. To see this use a minimum-rank representative of $u$ and any representative of $v$.

All nonidentity classes are reachable from the class of $j$ by such edges. In a product term whose left child represents the identity, erase that left child and follow the right child. Otherwise reach the left child first and append one edge. This is an induction on terms. If the class of $j$ were the identity there would be nothing to generate.

We have a finitely branching tree of paths from a single root with no infinite branch, by the decreasing ranks. König's lemma makes it finite, contradicting infinitude of $B_\delta$.

Finally restrict to the finite chain $D=\{c_a:a\in B\}$, including $\Omega=c_1$. It is closed under all actions by the first-move rule. Its least element is $c_j$ by inflationarity and induction on terms (a product with right input $1$ has critical point $\Omega$). Reindex in increasing order, forget the labels, and keep the set of resulting maps. This directly gives $P$.

For the finite labeled version, round every $d$ down to the largest member of $D$ below or equal to it and then reindex. Monotonicity of every map and closure of $D$ preserve (A). Use the finite order of the ranks. This yields $Q_{\mathrm{fin}}$. $\square$

The key step is that the right input only has to be known to a **strictly smaller** cutoff. A mere bound on the rank of a lift controls the length of paths, but by itself that argument gives no bound on the number of children.

## 4. Where the sufficient condition comes from

### 4.1. A finite upper bound from LT

In the classical table of size $2^s$, use row indices $0,\ldots,2^s-1$ with **index zero** as the identity label (called $1$ abstractly in §3). Let $v_s$ be the two-adic valuation capped at $s$, with $v_s(0)=s$. Take

$$
f_a(t)=v_s(a*2^t),\qquad
d(a,b)=v_s(a-b),\qquad
\rho(a)=2^s-a.
$$

Inputs to $*$ are taken modulo $2^s$. Hu [1, §3.1] gives the map properties, the square, and $c_a=v_s(a)$. A nonzero product of a nonzero left factor has larger numerical index than that factor, giving the rank decrease.

For (A), changing the left operand preserves agreement modulo the common power of two by projection of tables. For a change in the right operand put $t=v_s(b-b')$ and $r=f_a(t)$. At level $r$ row $a$ takes column $2^t$ to zero. Its period thus divides $2^t$, so it agrees on $b,b'$ at level $r$. Combine the two changes by the agreement inequality. Level zero is trivial.

Under LT, [1, (3.5)] makes the actions of row index one truncations of a total strictly increasing map sending $0$ to $1$. Choose $s$ beyond the desired iterate. Every nonidentity finite map crosses. This proves $\mathrm{LT}\Rightarrow Q_{\mathrm{fin}}$ by finite arithmetic.

In particular $\mathrm{ZFC}+Q$ is strictly weaker in consistency strength than $U_1$, already because $U_1$ proves consistency of $R$, and $R$ proves $Q$. I have no separation of $Q$ from LT.

### 4.2. Directly from rank embeddings, without a Laver table

There is also a direct ordinal realization via Hu [1, Proposition 4.2]. This section uses his trace construction through its target-lowering step, before its distributivity argument. Here are the additional verifications for the criterion.

For an orbit of length $n$ use $E(n+1)$ in Hu's notation. Let $\gamma=u_{n+1}$ and $\eta=u_{n+2}$ for the critical sequence there. In particular $V_\gamma\prec V_\eta$. Use the allowed embeddings $F:V_\gamma\to V_\theta$ with $\gamma\le\theta\le\eta$ of [1, §4], including the inclusion, whose nontrivial critical orbits cross $\gamma$ in finitely many steps. The label is the relation

$$
T_F=\{(x,y)\in V_\gamma^2:y\in F(x)\}.
$$

The points of the well-order are zero and the limit ordinals through $\gamma$, with $\gamma$ as top. Reindex this order by an ordinal with a last point. Below the top act by $\alpha\mapsto\min(\gamma,F(\alpha))$, and fix the top. Ordinal membership in the trace determines these values. First moved ordinals are limit ordinals, so they survive this restriction. A nontrivial orbit still crosses the top. The original embedding restricted to $V_\gamma$ supplies the required long orbit.

Use the trace product of [1, (4.2)] and the least possible target height for a trace as its rank. The closure and lowering argument in that proposition gives the rank decrease. It also gives the square on the ordinal maps. In detail, for a nontrivial $F$ choose a limit $\xi<\gamma$ above the last orbit point before crossing, so $F(\xi)>\gamma$. The proof finds a smaller representative $g$ agreeing with $G$ in trace through $\xi$, whose application $F(g)$ restricted to $V_\gamma$ represents the product. For $\alpha<\xi$ this application sends $F(\alpha)$ to $F(g(\alpha))$ when $F(\alpha)<\gamma$. Either $g(\alpha)=G(\alpha)<\xi$ or both values are at least $\xi$ and hence give the same capped result. If $F(\alpha)\ge\gamma$ both sides saturate. This proves the square. The first-move calculation is also in [1, §4].

For the new ingredient define $d(T_F,T_G)$ to be the greatest cut $\delta$ of the indicated well-order at which the traces agree on $V_\delta^2$. This exists by taking unions at limits of cuts. Agreement with the inclusion trace lasts precisely through the critical point. For a moved critical point $\kappa$, the pair $(\kappa,\kappa)$ distinguishes the traces at every higher cut.

To check (A), first keep the right trace fixed. The product through a limit cut $\delta$ is determined by the left trace through $\delta$, since each smaller section of the right relation is itself in $V_\delta$. Next keep the left trace fixed. Agreement of right traces through a cut $\beta<\gamma$ gives identical images of that section under $F$, hence product agreement through $\min(F(\beta),\gamma)$. The latter follows by restricting the larger image sections to $V_{F(\beta)}^2$, using preservation of restriction by $F$. At zero the assertion is empty, and at $\gamma$ the right traces are equal. This proves the bound by taking the smaller of the two agreements. No identity comparing two differently nested products was used.

### 4.3. The criterion really allows failure of distributivity

Use the size-32 table and all its maps, agreements and ranks from §4.1. Change exactly the entries with left operand 6 and right operand congruent to 1 modulo 4. Replace their value 7 by 23. Denote this operation by $\diamond$. The criterion still holds but

$$
4\diamond(2\diamond1)=7,\qquad
(4\diamond2)\diamond(4\diamond1)=23.
$$

Even the corresponding point maps differ. The two maps, on $0,\ldots,5$, are $(3,4,5,5,5,5)$ and $(3,5,5,5,5,5)$. In particular this example is not a change of names between identical actions.

Here is a direct exhaustive check. The original row computation follows the classical recurrence. The final loop checks (A) by reducing to the canonical representatives at every cutoff. For a cutoff $r$, the first operand need only be known modulo $2^r$ and the second modulo $2^t$, where $t$ is the least input whose image reaches $r$. The check also verifies that $t$ is determined by the first reduced operand.

```python
s, N = 5, 32
def v(x):
    return min(s, (x & -x).bit_length()-1) if x else s
A = [list(range(N))] + [[0]*N for _ in range(N-1)]
for a in range(N-1, 0, -1):
    for i in range(N-1):
        A[a][i+1] = A[A[a][i]][(a+1) % N]
f = [[v(row[(1 << x) % N]) for x in range(s+1)] for row in A]
B = [row[:] for row in A]
for b in range(1, N, 4):
    assert B[6][b] == 7
    B[6][b] = 23
for a in range(N):
    assert f[a][-1] == s
    assert all(f[a][x] == s or f[a][x] < f[a][x+1] for x in range(s))
    assert next((x for x in range(s) if f[a][x] != x), s) == v(a)
    for b in range(N):
        k = B[a][b]
        assert (k == b if a == 0 else k == 0 or k > a)
        assert v(k) == f[a][v(b)]
        assert all(f[k][f[a][x]] == f[a][f[b][x]] for x in range(s+1))
        for r in range(s+1):
            u = a % (1 << r)
            t = next(x for x in range(r+1) if f[a][x] >= r)
            assert t == next(x for x in range(r+1) if f[u][x] >= r)
            assert k % (1 << r) == B[u][b % (1 << t)] % (1 << r)
assert B[4][B[2][1]] == 7 and B[B[4][2]][B[4][1]] == 23
assert f[7] != f[23]
```

This example separates the equations as laws on the supplied operation. The unchanged underlying maps also admit the original Laver operation on the labels. The example gives no separation of unboundedness principles.

## 5. The virtual embedding and indiscernible approach

A tempting source of weaker embeddings is the shift of Silver indiscernibles of $L$ under $0^\#$. See [2, slide 10] for the link to virtual rank-into-rank embeddings. There is a precise obstruction to keeping just the distinguished sequence.

**Gap lemma.** Suppose we have any family of ordinal maps satisfying just the two square requirements of §1, allowing an arbitrary well-ordered domain with an absorbing top. Write $u_i=f^i(c_f)$ and suppose $u_{l+1}$ is below the top, with $l\ge1$. Then there is an increasing injection

$$
[u_0,u_l)\longrightarrow [u_l,u_{l+1}).
$$

*Proof.* Take $r$ completing $(f,f)$. It fixes $u_0$ and sends $u_i$ to $u_{i+1}$ for $i\ge1$ as far as needed. Start with $a_0=f$. For $i=0,\ldots,l-2$ take $a_{i+1}$ completing $(r,a_i)$. Thus $a_i r^i=r^i f$. Since $r^{l-1}$ fixes $u_0$ and sends $u_1,u_2$ to $u_l,u_{l+1}$, respectively, $a_{l-1}$ sends $u_0$ to $u_l$ and $u_l$ to $u_{l+1}$. Restrict it to the indicated interval. $\square$

In a finite witness starting at zero this gives $u_{l+1}\ge2u_l$ and hence $s\ge2^{n-1}+1$ for an $n$-step orbit. For the pure shift on indiscernible indices, $u_i=i$, the condition already fails at $l=2$. Thus a family preserving the distinguished sequence cannot contain that shift and meet all the squares. The failure concerns maps of the indices. There may be plenty of room among the actual ordinals between two indiscernibles.

For an external or generic elementary embedding, the other obstacle is that a bounded piece of the graph of a second embedding need not belong to the source structure. One cannot simply apply the first embedding to such a piece. In the criterion of §3 a replacement would have to provide sufficiently consistent completions, for example the agreement inequality and a descending rank. I do not have a construction from $0^\#$, virtual rank-into-rank, or any familiar large cardinal below the finite-hugeness scheme. Neither obstruction rules out such a construction.

## 6. What this settles

The model-theoretic comparisons give strict weakenings of $U_1$, all with sufficient strength for LT. The well-order argument isolates an alternative target for a direct upper bound on $P$. Its sufficient conditions allow failure of left distributivity, and its proof does not construct a Laver table. The remaining question is whether any theory that cannot already prove LT can supply $P$ or the stronger sufficient condition $Q$.

**References**

1. Boyang Hu, [Classical Laver tables and the Wholeness Axiom](https://hexagonmath.org/pdf/2612.03816v1), v1, December 18, 2026. In particular Theorem A, §§3–4, Proposition 17.1.
2. Victoria Gitman, [The old and the new of virtual large cardinals](https://victoriagitman.github.io/files/udineVirtual.pdf), slide 10.

