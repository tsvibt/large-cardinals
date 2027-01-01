> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-compatible-rows/README.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped; remark on how the checker was run cut. Not peer reviewed.

# Compatibility after two tests

28 December 2026 · Finite arguments over PA · [Previous note][S] · [Checker](paths.mjs)

I pursued the implication from the two tests to compatible rows, allowing arbitrary reselection. There are three results.

1. **Reselection on the original marks can fail even with all the triples.** From any witness to the two tests in the uniform version $S_1(k)$, $k\ge5$, one obtains another $S_1(k)$ witness in which every reselection fails on the first four marks and any later mark. This converts the earlier local obstruction into a theorem for complete witnesses. It is conditional only on the input instance.
2. **An exact test for F.** Starting at a cut, walk by multiplying on the right by selected rows. At each step a single pair of comparisons limits the possible next rows. The maximum level reached on the probes is exactly the maximum below the cut in the generated algebra. One step gives the mixed tests. Allowing every finite walk gives F. This describes what extra products need to be controlled after compatibility.
3. **For any prescribed finite depth**, one only needs to treat walks containing a row with the endpoint being tested, after thinning. The Ramsey bound here depends on the depth fixed in advance.

I do not have the uniform implication $S\Rightarrow S_{\rm mix}$ allowing thinning or a change of table. The first result explains why a repair has to use that freedom. No large-cardinal or interpretation results are assumed in the finite proofs.

## 1. The questions

Take a nonempty finite algebra with
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$
Require $x\preceq y$ iff $L_x^3(y)=e$, with $L_x(y)=x*y$, to be a total preorder. Use $\delta$ for the quotient level, $\infty=\delta e$ for the top, and $x(\delta y)=\delta(x*y)$. A row $x:a\to b\to c$ has $\delta x=a$, $x(a)=b$ and $x(b)=c$. Ordinary levels are those below $\infty$. Products of labels use $*$ and composition of actions is rightmost first.

On $k$ marked ordinary levels choose a row for every increasing triple. For $x:a\to b\to c$ and each mark $d>c$ consider the following tests.

* $S_1$ requires $x(t)<d$ for marked $t<c$ and $x^2(p)<d$ for marked $p<b$.
* $S_2$ also requires $x(y(p))<d$ for every chosen $y$ with the same middle and last marks $b,c$, and every marked $p<b$.
* $S_{\rm mix}$ requires $x(i)<d$ whenever $i<c$ is marked or is the image of a mark under any chosen row.
* F requires $x(i)<d$ for all ordinary $i<c$ in the table.

One row per triple suffices in F by using the least later mark when there is one. The unindexed principles ask for arbitrarily many marks. The shorter $S$ asks only for a row $x:a\to b\to c$ with $x^2(p),x(t)<d$ for each $a<p<b<t<c<d$. By [the previous note §1][S], $S(2k)\Rightarrow S_1(k)$ and $S_1(k)\Rightarrow S(k)$.

We use the [finite action laws][L]. Each action is extensive and strictly increasing up to saturation. The only label at infinity is $e$, by the preorder test with $L_e$. A row fixes below its start and strictly raises ordinary points at and above its start. For a word $D$ of left translations write $D\triangleright v$ for its action on a label. Then $(D\triangleright v)D=Dv$ on levels, so it transports the entire trajectory, including infinity. In particular every term is the transport of its rightmost generator by a word of left translations by subterms.

A root $P_j$ at level $j$ satisfies $P_j*P_j=e$. It exists at every level, with $P_\infty=e$. Its translation $R_j$ is an idempotent endomorphism, acting on levels as the cut keeping everything below $j$ and sending the rest to infinity. For a label $v$ starting below $j$, $R_j v$ has the action of $v$ with outputs at or above $j$ replaced by infinity. Indeed on inputs below $j$ use distributivity. At the predecessor of $j$ the output is already killed, hence also at all higher inputs. For existence at ordinary $j$ take $L_{z*z}^3(z)$ with $\delta z=j$. See [the previous note §2][S]. The proofs do not identify labels having equal level actions.

## 2. An obstruction with every triple present

**Theorem 1.** For each $k\ge5$, PA proves that if $S_1(k)$ has a witness then there is an $S_1(k)$ witness in which **no subset of the marks containing the first four and at least one further mark** admits $S_2$ with any choice of row labels in that table. The new table has at most the original number of labels.

**Proof.** Call the first four marks $a<b<c<d$. From the chosen generators replace only the row $y:b\to c\to d$ by
$$
                        Y=R_{d^+}y,
$$
where $d^+$ is the immediate successor of $d$ in the ambient chain of levels. Thus $Y$ has the same trajectory but
$$
                       Y(i)=\infty\qquad(c<i<d).
$$
The only marked inputs below $d$ are $a,b,c$. The only marked square inputs below $c$ are $a,b$. All required tests for $Y$ therefore pass. Take the subalgebra $H$ generated by $e$, roots at the marks, and these chosen rows. The cut used to form $Y$ can be external to $H$. The preorder is equational and restricts exactly, so the marked comparisons and tests survive.

**Rigidity at the first four marks.** Every $v\in H$ with trajectory $(b,c,d)$ is $D\triangleright Y$ for an action $D$ fixing through $d$. To prove this, follow a term for $v$ to its rightmost generator. Its first three trajectory entries must be ordinary and bounded coordinatewise by $(b,c,d)$. The only possible origins are the four triples on $a,b,c,d$. If the last entry is $d$, the transporting action fixes $d$, hence fixes everything through it. This leaves only $Y$.

The remaining possible origin $(a,b,c)$ would require a word $D$ with
$$
                       (Da,Db,Dc)=(b,c,d).
$$
All labels in $H$ start at or above $a$. Any label $u$ moving $a$ must start at $a$, and then $u(a)\ge b$. Moreover if $u(a)=b$ then $u(b)\ge c$. Both bounds follow by tracing $u$ itself to the rightmost generator and using extensivity on the second and third trajectory entries, with infinity allowed. Look at the first factor moving $a$ in evaluation order for $D$. The final values force $u(a)=b$ and $u(b)=c$ by monotonicity, even if earlier factors have moved $b$. But then $u(c)=u^3(a)=\infty$, so the original $c$ cannot reach $d$. This proves rigidity.

Consequently **every** $v:b\to c\to d$ in $H$ kills $(c,d)$, by transport of $Y$ through an action fixing this interval. For every $x:a\to c\to d$ we have
$$
                       c<x(b)<d,\qquad v(x(b))=\infty .
$$
The input $b$ remains a mark on every subset in the theorem. The mixed test fails for every later bound. This completes the proof.

For $k\le4$ the $S_2$ requirements add nothing to $S_1$, since two distinct starts with common middle, endpoint and later bound require five marks. Thus five is the first possible size for this phenomenon. The theorem is a transformation of witnesses. It does not assert $\neg S_2(k)$, nor does it assert an unconditional construction of $S_1(k)$ for all $k$.

In particular this construction can start even with an F table on the original marks. The conflict survives arbitrary thinning **above** $d$. A theorem forcing compatibility by thinning must be free to change an early mark or pass to another table.

## 3. Which products matter below a cut?

The following lemma works for a partial collection of triples. Take a finite set $B$ of ordinary probe levels including $c$. For each chosen row $g:a_g\to b_g\to f_g$ require these three levels and a level $s_g>f_g$ to be probes. Require
$$
                            R_{s_g}g=g .
$$
This equality of labels can be obtained by clipping once at $s_g$. For the general lemma one may also allow $s_g=\infty$ as an extra probe, using $R_\infty=1$. Write $H$ for the subalgebra generated by these rows, $e$ and the probe roots. Assume some probe is below $c$.

Start at the label $u_0=P_c$. From the current label $u$, a step with letter $g$ is
$$
 \boxed{\quad u\longmapsto u*g
 \quad\text{if}\quad u(b_g)<\infty,\qquad u(s_g)=\infty .\quad}       \tag{1}
$$
At each state, including the start, read $u(p)$ for $p\in B$ when $u(p)<c$. Call the largest value so read on walks of length at most $l$ the number $M_l(c)$, and over all finite walks $M(c)$. It suffices to visit each reachable label once for the latter. In particular a shortest path to any state takes fewer than the number of labels in the ambient algebra.

**Theorem 2.**
$$
                 M(c)=\max\{\delta v:v\in H,\ \delta v<c\}.
$$
The equality concerns the maximum. The pruning in (1) need not enumerate every smaller level.

**Proof.** Every state belongs to $H$, and the output at a probe $p$ is the level of $u*P_p$. This gives one inequality.

For the other work in $K=R_c[H]\subseteq H$, which realizes exactly the levels of $H$ below $c$, together with infinity. Its generators are the images of the given generators. Every ordinary $u\in K$ satisfies $P_c*u=u$, and $u*P_c=e$. For the second assertion, commutation $R_c L_u=L_u R_c$ holds by distributivity. The predecessor of $c$ is raised by $u$ and its output is fixed by the cut, hence is infinity. In particular
$$
                       u*(P_c*g)=u*g .                              \tag{2}
$$
Here and below one may use a predecessor in the ambient table. The same argument for any root $r$ shows that if $r*u=u\ne e$, then $u*r=e$, and
$$
                   r*(u*w)=u*(r*w)=u*w .                           \tag{3}
$$
Thus all ordinary continuations by right multiplication, until the first $e$, stay strictly below $\delta r$.

We recall the left-associated word argument from [§6 of the internal columns draft][I]. A word survives if each nonempty prefix is ordinary. If a nonfinal prefix has value a root $r$, erase that prefix. The suffix alone survives and its final level is unchanged. Indeed, after each successive letter the original value is $r$ times the suffix value, by induction using (3) and distributivity. Its being ordinary means that the suffix value has the same level below $\delta r$.

For completeness a surviving word in a table of $k$ ordinary levels has length at most $2^k-1$. Cut at the highest ordinary level. If a prefix reaches it, the first such prefix is a root there, since its square has higher level. The preceding part and the suffix after that root both survive the cut, by erasure for the suffix. If no prefix reaches the highest level, the whole word survives the cut. This proves the bound by induction. If a surviving word for $y$ has $y*V$ ordinary, extend the word to one for $y*V$ by induction on remaining length allowance and then term size. Append a generator directly. For $V=I*J$, use $y*V=(y*I)*(y*J)$. If $y*I=e$ reduce to $J$. Otherwise extend strictly to $y*I$, then use the smaller length allowance with right term $y*J$. Structural induction, dropping a left child equal to $e$, now represents every ordinary element by a surviving word.

Take a shortest surviving word in the image generators reaching the maximum level below $c$. No proper nonempty prefix is a root, by erasure. Every letter before the last is therefore an image of a chosen triple row, since a product with a root on the right is a root. Start with $P_c$ and multiply successively by the corresponding original rows, omitting the final letter. This evaluates the same prefixes by (2). The last letter only contributes its start $p\in B$, giving the output $u(p)$, also when the word has length one.

At a nonfinal letter $g$, let $u$ be the preceding state. Nonrootness of $u*g$ implies
$$
           e\ne(u*g)*(u*g)=u*(g*g),\qquad u(b_g)<\infty .
$$
If $u(s_g)$ is ordinary, it is below $c$ and at most the maximum. The label $r=u*P_{s_g}$ is then a root at this level. Since $R_{s_g}g=g$, distributivity yields
$$
                        r*(u*g)=u*g .
$$
By (3) every ordinary continuation, including the last letter, stays strictly below $u(s_g)$. This contradicts maximality. Hence $u(s_g)=\infty$ as required in (1). Every step is legal, proving the equality.

**Interpretation.** Put $\ell(u)=\min\{i:u(i)=\infty\}$. The next row must have $b_g<\ell(u)\le s_g$. Rows entirely on one side of this inequality can be discarded when searching for the largest level. The second inequality comes from a statement about labels. A bound on the values of $g$ alone would not justify the calculation with $r$.

## 4. The exact relation to F

Choose $k$ pairs of ordinary probe levels
$$
             m_0<s_0<m_1<s_1<\cdots<m_{k-1}<s_{k-1}.
$$
Only the $m_i$ are marks. Write $s(c)=s_i$ when $c=m_i$. Use all $2k$ points as $B$. Choose one row $g$ per marked triple, clipped at $s_g=s(f_g)$ as in §3. For each $c$ occurring as an endpoint require
$$
                 x(M_l(c))<s(c)\qquad(x\text{ ending at }c).       \tag{4}
$$
Write $W_l(k)$ for this assertion and $W_*(k)$ for the version using $M(c)$.

**Corollary.** Over PA,
$$
 \begin{aligned}
 F(2k)&\Rightarrow W_*(k)\Rightarrow F(k),\\
 S_{\rm mix}(2k)&\Rightarrow W_1(k)\Rightarrow S_{\rm mix}(k).
 \end{aligned}
$$

For the first left arrow pair successive marks and use each full row with bound $s(c)$. Clipping at that bound preserves the entire action below $c$. For the right arrow take $H$ of Theorem 2 and use the maximum equality. Its levels inherit the comparisons, and $s(c)$ is below each subsequent mark.

For the second left arrow pair the marks in the same way. Clipping preserves every needed probe output and can only remove an input from an antecedent by making it infinite. At one step $(P_c*g)(p)<c$ is exactly the original value $g(p)$ when that value is below $c$ and $p<c$. For the converse consider such a value on the retained marks. If $b_g\ge c$, an output below $c$ can only come from a fixed input. If $s_g<c$, the value is below the probe $s_g<c$ by clipping, and the zero-step bound suffices. In the remaining case $b_g<c\le s_g$ the one-step test applies. This includes all self-images needed for the square test.

Thus on taking universal closures $W_1$ is equivalent to $S_{\rm mix}$ and $W_*$ to F. A bound $l$ specified in advance, even a very large one, leaves a genuine question about the rest of the walks. Existence of different tables for every finite depth does not by itself give one table passing all depths at a given size.

### The next test in explicit form

For fixed chosen data passing depth one, an additional failure at depth two requires rows $g,h$, a probe $p$ and a row $x$ ending at $c$ with
$$
 \begin{gathered}
       b_g<c\le f_g,\qquad g(b_h)<c\le g(s_h),\\
       (g*h)(p)<c,\qquad x((g*h)(p))\ge s(c).
 \end{gathered}                                                    \tag{5}
$$
Conversely these conditions give a failure. Indeed the first step of (1) has the indicated form since each clipping level is just after its endpoint in the probe order. The first state $P_c*g$ kills exactly the inputs $i$ with $g(i)\ge c$, so the second step has the indicated form as well. Equation (2) identifies the second state with $R_c(g*h)$.

**Correction.** A previous version wrote $b_h<b_g\le f_h$ in the second test. This is exact for $f_g=c$. If $f_g>c$ the first state may saturate before $b_g$. For example row 3 in the classical size-128 table has trajectory $0\to2\to4$ and sends 1 to 3. Cutting at 3 thus kills input 1 already. One always has $b_h<b_g$ at a legal second step. After the thinning below, a remaining failure also has $f_h\ge b_g$, since $f_g=c$ or $f_h=c$. The maximum theorem and checker use (1) directly.

### Bounded walks only need one occurrence of the tested endpoint

**Theorem 3.** Fix $l$. In (4) retain the zero-step tests. Among all positive walks of length at most $l$ ending in a probe evaluation, check the bound only when some letter has last mark $c$. On taking universal closures in $k$ this is equivalent to $W_l$. In particular, in (5) one may focus on
$$
                         f_g=c\quad\text{or}\quad f_h=c
$$
after thinning, provided the one-step tests hold.

**Proof.** If a walk is legal, every state after the start belongs to $K$ and kills inputs at or above $c$ by (2) and the proof of Theorem 2. Thus every letter has middle, and hence start, strictly below $c$. A probe with output below $c$ is itself below $c$. If the walk has no letter ending at $c$, its row indices and probe index all avoid the pair indexed by $c$.

For $r\le l$ and each possible order and equality pattern of the $3r$ row indices and the probe index, use the raw value
$$
        V=\bigl((\cdots((g_1*g_2)*g_3)\cdots)*g_r\bigr)(p)
$$
with the evident one-letter convention. Each chosen label already includes its clipping. This value uses only the named pairs. Color by comparing $V$ with a further marked point whose index is distinct from the pattern, including each possible position of that point in the order. Use both choices of probe within its pair. There are finitely many patterns. Apply finite Ramsey successively for their arities, at most $3l+2$.

Keep alternate pairs of a large homogeneous set, starting at the second. Suppose the walk in the retained data reads a value below $c$. The raw value equals this reading since the walk just evaluates the image of the left-associated product under $R_c$, by (2). The mark $q$ immediately before $c$ in the homogeneous set is spare. It has the same order position as $c$ relative to all named indices. Hence $V<c$ gives $V<q$ by homogeneity. The original zero-step test gives $x(q)<s(c)$ for every row $x$ ending at $c$. This proves the desired assertion in the retained data. The tests for walks already containing the endpoint persist directly since labels and probes were retained unchanged.

The reduction is finitary for every prescribed depth. Its Ramsey bound depends on that depth. The shortest walk to a maximum can instead be bounded by the size of the table, which becomes known only after choosing the marks and the witness. Interchanging those bounds would leave a gap.

## 5. A two-step failure in 49 elements

This example concerns the maximum calculation for a **partial** family of rows, so it does not separate any of the universal principles. In the classical table on residues modulo $4096$, use valuation levels, with $12$ denoting infinity. Take probes $0,2,4,5,8,11$ and rows
$$
          g=2063:0\to4\to8,\ s_g=11,\qquad
          h=4067:0\to2\to4,\ s_h=5 .
$$
The generated algebra including the probe roots and $e$ has 49 labels. Both rows satisfy their required clipping identities. The relevant level actions are as follows.

| Label | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $g$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | $\infty$ |
| $h$ | 2 | 3 | 4 | $\infty$ | $\infty$ | $\infty$ | $\infty$ | $\infty$ |
| $g*h=3632$ | 0 | 1 | 2 | 3 | 6 | 7 | 8 | $\infty$ |

Each row passes the one-step bound at its own endpoint. At $8$ the largest reading through depth one is $6$, with $g(6)=10<11$. The legal two-step walk with letters $g,h$ reads $(g*h)(5)=7$, and $g(7)=\infty$. The input $5$ is itself $g(1)$. Indeed the product rule gives $(g*h)(5)=g(h(1))=g(3)=7$. Neither $1$ nor $3$ was among the probes. The obstruction comes from applying the product to a probe whose preimage is unmarked.

The [dependency-free JavaScript checker](paths.mjs) also compares the pruned maximum against direct generation for every pair of distinct clipped triple descriptors in the size-128 table, testing at both distinct endpoints if applicable. All 5,571 comparisons matched. It checks the identity laws, left distributivity and the cube preorder exhaustively on the 49-element example. These computations provide controls for the proof and do not bear on the existence of arbitrary complete arrays.

## 6. Next question

For the first implication $S\Rightarrow S_{\rm mix}$, the thinning issue remains central. Theorem 1 rules out any argument that must keep an arbitrary initial block of four marks. The exact common-cutoff formulation of [the previous note §3][S] is still available after discarding marks. A proof by transporting a whole array through one action must also contend with preservation of the comparisons on that array. If $x(y(p))\ge d$, then the transported rows on the transported input give $D(x(y(p)))\ge Dd$ whenever the marked data remain ordinary. This applies to a fixed selection and leaves reselection open.

I would also attack $W_1\Rightarrow W_2$ separately. The first concrete question is whether, for complete arrays on arbitrarily many pairs, one can avoid (5) after thinning and reselection when $f_g=c$ or $f_h=c$. The example in §5 shows exactly where a proof would need to exploit other available rows or spare marks. For an upper proof of F using thin support, Theorem 2 gives a sufficient and necessary target in terms of these walks, without a requirement on every unmarked level of the ambient algebra.

[S]: ../two-tests/README.md
[I]: ../columns-and-reflection/F-internal-C.md
[L]: ../full-domain-triples/reports/F-lower-bound-audit.md
