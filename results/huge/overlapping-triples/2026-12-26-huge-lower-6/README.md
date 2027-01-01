> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-6/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# What a later crossing reads from the earlier ones

[Problem P][P] · [Growth question][growth] · [Checker](check.py) · [Sharp chain loss and a revised growth test](overlap.md)

The [construction][dyadic] gives arbitrarily many earlier steps followed by an interval supporting just one. The [companion argument](overlap.md) shows what further crossing would rule this out and gives a conditional growth bound. Here we study how a later crossing acts on the labels in the original proof. A crossing can read a pair of labels with identical left rows at every earlier step, simultaneously. Each missed distinction forces a row to stay visible beyond its first image. The choice already appears after projecting the subalgebra of §3 to its first three levels. That projection contains at most ten labels counting the identity. If there are fewer than ten, every subsequent stage has to produce the extended rows.

This does **not** establish eventual domination of every primitive recursive function by the minimum width. The forced extra inputs can still fall short of the interval needed to compare chain lengths. Both behaviors occur even with all five marks at width 17. See the [new 1,766-element table][short] for the short-row case.

## 1. The two labels

Use the finite LD table convention $e*y=y$, $y*e=e$ with $x\le y$ iff $L_x^3(y)=e$ a total preorder, where $L_x(y)=x*y$. Write $d(x)$ for the level of $x$ and $x(i)$ for its action on levels. A mask lists the visible outputs before the terminal level $\infty$. Each action fixes levels below its own and strictly raises the others until saturation, preserving strict order wherever the outputs are ordinary. A left word $F$ is an endomorphism on labels, with
$$
F L_a=L_{F(a)}F,\qquad d(F(a))=F(d(a)).
$$

Work after [term reduction][cuts], identifying labels indistinguishable by all tests using parameters and checking equality to $e$. This retains all levels. The cut $U_i=L_a^3$ for any $d(a)=i$ clips outputs to levels below $i$. Put $A_i=U_i[A]$, $U_\infty=1$. Then $F U_i=U_{F(i)} F$, and $A_i$ is fixed pointwise by multipliers at or above $i$. The unique cut label $K_i$ at level $i$ kills $i$, with $K_\infty=e$. A nonidentity member of $A_i$ stays there under right multiplication, allowing also output $e$.

Take
$$
c:0\to1\to2,\quad b:1\to2\to s,\qquad t=(b*c)(1).
$$
An arrow gives the starting level of a row and two successive images. The levels $0,1,2$ are the bottom three. Choose $c=U_3 c$, clipping its original witness if necessary. Since $b*c:0\to2\to s$, we have $2<t<s$. Define
$$
v=(c*c)*c,\qquad z=U_t(b*c).
$$

**Both masks are $(2)$, and the whole left rows are equal.** Indeed $v$ belongs to $A_3$ and sends 0 to 2. The claim for $z$ is the definition of $t$. A label with singleton mask $(p)$ takes an argument at 0 to $K_p$, since its output starts at $p$ and kills $p$ by transport. Every other argument gives $e$. In particular no sequence of common right arguments will distinguish $v,z$ by a level reading.

These two labels suffice throughout. Suppose we have actual steps
$$
x_i:1\to u_i\to u_{i+1},\qquad 2=u_0<u_1<\cdots<u_N,
\qquad x_i=G_i(b)
$$
where the words $G_i$ fix levels 0 and 1. In §3 we take $G_0$ to be the identity. Put
$$
v_i=G_i(v),\quad z_i=G_i(z),\quad c_i=G_i(c),\quad t_i=G_i(t).
$$
Then $u_i<t_i<u_{i+1}$ and $v_i,z_i$ both have singleton mask $(u_i)$, again by transport at 0 and 1. In particular these have identical left rows on the entire reduced algebra, even on arguments outside the image of $G_i$.

## 2. A single test for all earlier pairs

Fix $0<j<N$, write $x=x_j$, $u=u_j$, and let $i<j$. Set
$$
w_i=x*c_i:0\to u\to x(u_i).
$$
For every ordinary $0\le r<u$ use the test
$$
Q_r(y)=d((x*y)*K_r).
$$
The following simultaneous equations hold.
$$
\boxed{
\begin{aligned}
Q_r(v_i)&=w_i(w_i(r)),\\
x(u_i)\ \le\ Q_r(z_i)&<x(t_i)<x(u_{i+1}).
\end{aligned}}
$$
In particular the $z$ answers are in disjoint intervals for different $i$. Each such interval contains $u$ distinct answers as $r$ varies.

**Proof.** Only the earlier steps need to be translates in this calculation. The current $x$ can be any row at 1 taking 1 to $u$ with $x(u)$ visible. The first identity uses $x*v_i=(w_i*w_i)*w_i$. The row $w_i*w_i$ starts at $u$, hence fixes $r$. Therefore
$$
((w_i*w_i)*w_i)(r)=(w_i*w_i)(w_i(r))=w_i(w_i(r)).
$$
For the second, $x*z_i=U_{x(t_i)}(x*G_i(b*c))$. Before clipping, the row in parentheses sends 0 to $x(u_i)$ and $u=x(1)$ to $x(t_i)$. All these values are visible since $t_i<u_{i+1}\le u$ and $x(u)$ is visible. This proves both bounds.

**Consequence for the domain.** Whenever the test fails to distinguish the pair, $w_i$ stays visible at input $w_i(r)\ge u+r$. If $v_i=z_i$, then $w_i$ stays visible at least through $2u-1$, with
$$
w_i(w_i(r))\in[x(u_i),x(t_i))\qquad(0\le r<u).
$$
In particular if the *original* $v,z$ agree then this holds for all $i<j$ simultaneously at every stage $j$. It gives $j$ different rows at stage $j$, since their images of $u$ are different.

**Consequence for short rows.** Suppose every $w_i$ dies immediately after input $u$. Then $Q_r(v_i)=\infty$ for every $1\le r<u$ and every $i<j$. Each of these $u-1$ tests distinguishes all $j$ pairs at once. In particular the difference between $v,z$ survives under all $G_i$ for $i<j$, even though all the corresponding pairs of left rows agree. More generally a bound $u+h$ on the last visible input gives this conclusion for $h<r<u$.

## 3. These are the chains built from the marks

Suppose $P(k)$ for $k\ge5$, so every triple of $k$ marked levels is witnessed. First generate from one witness for each consecutive triple and $e$, then reduce. The [adjacency argument][adj] puts the first three marks at $0,1,2$ and retains all marked triples. Clip the bottom generator to $c=U_3 c$, generate once more using it in place of the old generator, and reduce again. The marked trajectories still hold. The property $c=U_3 c$ still holds, even if the next level after 2 has changed, by nesting of cuts.

Write $T_0=0$, $T_{m+1}=2^{T_m}$. Section 2 applies with
$$
N=T_{k-3}.
$$
Indeed begin on the last two marks with a chain of length zero, and repeatedly drop its base one mark as in the [width argument][growth]. From a chain of length $l$ based at $p$, start a new chain at $p$ with the single step to the old first point based at the preceding mark. At each old step append the image of the current chain under that step's row, joining at the common endpoint. These are exact steps because all old endpoints were exact. The result has length $2^l$.

At the last drop the old base is 2. Start with $b$ at level 1. Every new step is obtained by applying to $b$ a composition of actions at level 2, hence fixing both 0 and 1. These are precisely the required $G_i$. In particular we have made no assumption of absorption or extra homogeneity, and have not inserted arbitrary chains into the source interval.

## 4. A test on the first three levels

In the subalgebra just specified, $t=3$ and $|A_3|\le10$. If $v\ne z$ then $|A_3|=10$. Thus any smaller prefix forces all the extended rows in §2.

Here are details of the two finite normal form arguments. Every word of left translations acts as one left translation. Replace consecutive factors $(a,b)$ by $(a*b,a)$ and delete identities. Until an identity appears the sum of level indices rises at least every two replacements for a pair, so each pair reduces. Also every term can be written $F(g)$ with $g$ its rightmost generator, by following right operands.

### The fourth level is $t$

Every label at 0 is $H(c)$ with $H$ fixing 0. If it sends $0\to1\to2$, then $H$ fixes 2 and hence $A_3$, so the label is exactly $c$.

Every label $p$ at 1 taking 1 to 2 has one of the following forms.

* $H(b)$ with $H$ fixing 2. Then $p(2)=H(s)\ge s$ and $(p*c)(1)=H(t)\ge t$.
* $H(c)$ with $H(0)=1$, $H(1)=2$. A single representative for $H$ is at 0 and must be $c$ by the preceding paragraph. Then $p=c*c$, $p(2)=\infty$ and $(p*c)(1)=\infty$.

No other rightmost generator starts low enough. It follows that every label at 0 taking 0 to 2 takes 1 to at least $t$. Indeed it is $H(c)$ where the single representative of $H$ is one of these $p$.

Induct on terms to show that their levels and their actions on $0,1,2$ avoid $(2,t)$. For $F(g)$ all factors of $F$ are shorter terms and so preserve the complement of that interval by induction and extensivity. Thus the level avoids the gap. If it is 0 the first image is $F(1)$. When this is 1 the next image is $F(2)$ and if that is 2 we have $c$ itself, which kills 2. When the first image is 2 use the previous paragraph. At level 1 the first image is $F(1)$ or $F(2)$ according to the rightmost generator, and an image of 2 invokes the two forms for $p$. At level 2 the first image is $F(1)$, $F(2)$ or $F(s)$ according to whether the generator starts at 0, 1 or 2. Any higher generator starts at or above $s$. This completes the induction, including an empty $F$. As $t$ itself is realized, $t=3$.

### Enumerating the prefix

Project the generators by $U_3$. This leaves $c$, $d=U_3 b$, a cut at 2 and the identity. Within $A_3$ a row at 2 has to be that cut. At level 1 the only possibilities are $K_1,d,c*c$ by the two forms above and projection. At level 0 write the label as $H(c)$ with a single multiplier from this prefix fixing 0. The possible multipliers are $e,K_2,K_1,d,c*c$. Their outputs are $c,U_2 c,K_0,z,v$ respectively. Counting $e$ gives at most ten. If $v\ne z$ then $c*c\ne d$ and the only two potential coincidences have been excluded, as the remaining masks are different. This proves the assertion.

## 5. Checks and limits

[check.py](check.py) tests both behaviors on the same levels. Give the directory of the [five-mark table][five] as its first argument and optionally the directory of the [dyadic construction][dyadic] as its second. The latter runs its own LD verification and needs NumPy. Run with assertions enabled. In both cases $b:1\to2\to4$, $x:1\to4\to16$. The entries are the answers at inputs 0 through 3.

| Example | $v,z$ | $Q_r(v)$ | $Q_r(z)$ | Last visible input of $x*c$ |
|---|---|---|---|---|
| Five marks | 131067, 131067 | 8, 9, 10, 11 | 8, 9, 10, 11 | 7 |
| Dyadic | 217, 223 | 8, $\infty$, $\infty$, $\infty$ | 8, 9, 10, 11 | 4 |

The subalgebra generated by the three displayed generators in each construction has a projected prefix of size 8 and 10 respectively. Here the third generator in the first example is the $2\to4\to16$ witness, and in the second it is $x$ itself. The second table has no $2\to4\to16$ witness. A [further modification of stages 3 and 4][short] supplies that missing witness. After generation and reduction it has 1,766 labels, prefix size 10, and exactly the same short readings as the second line, now with $x=r*b$ where $r:2\to4\to16$. Its verifier checks the identities on all 5,507,723,096 triples in the reduced table. This settles the five-mark case of whether short behavior can persist under a drop from a higher mark. Unbounded chains of such drops remain open.

**Width gap.** The long behavior does not yet give the logarithmic comparison in the [growth argument][growth]. For instance at the last visible input $2u-1$ forced by §2, no step based at 0 starting at $u$ can have finished yet. It would need an endpoint at least $2u$. Even the first example attains this limitation. On the short side the theorem requires simultaneous distinctions, but they may all originate from the very same two labels. Neither a bound on their number nor the old doubling estimate presently rules that out. The next issue is whether higher overlaps force one of these pairs to merge, or force visible inputs beyond the first completed step.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
[growth]: ../2026-12-26-huge-lower-5/README.md
[adj]: ../2026-12-26-huge-lower/README.md
[cuts]: ../2026-12-26-huge-lower-3/copies.md
[five]: ../2026-12-26-huge-elementary-2/README.md
[dyadic]: ../2026-12-26-huge-elementary-6/README.md
[short]: ../2026-12-26-huge-elementary-6/endpoint.md
