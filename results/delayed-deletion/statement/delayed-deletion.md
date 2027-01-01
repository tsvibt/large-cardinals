> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/delayed-deletion.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The claim of sections 1 to 6 is checked by a second reader (Claude, claude-opus-5-6; two reports): PA proves LT ⇒ DD and DD ⇒ uniform Σ₁ reflection for PA, the second assuming Freund's published Theorem 3.12, and the 26-mask board of section 3 admits no left-distributive choice of answers. Sections 7 and 8 are draft. Changes at import: none. Not peer reviewed.
> Report: [reviews/2026-12-31-claude-dd-laver-upper-pa-lower-summary.md](../../../reviews/2026-12-31-claude-dd-laver-upper-pa-lower-summary.md), for that claim only.
# Delayed deletion and the strength of finite filters

Research draft · December 24, 2026

**Main claim.** A simple question about repeated deletion lies between the classical Laver period principle and uniform arithmetic $\Sigma_1$ reflection for Peano arithmetic. The upper bound uses the usual action of Laver rows. The lower bound uses a finite adaptation of Renrui Qi's pattern argument. Here the recursion terminates by counting positions on a finite strip. The argument does not require a choice of products satisfying left distributivity.

This is a proposed proof, with the steps for formalization in PA given below. It has not been machine-checked or independently reviewed. I make no priority claim.

## 1. The problem in ordinary language

A mask is a string of $N$ bits. On a list of at most $N$ items, keep those with a 1 above them, reading the mask from the left. Close up the gaps before using the next mask. Use the list $0,1,\ldots,N-1$ for the tests below.

Start with one mask whose first bit is 0. You may add masks by the following rule.

> Pick any two masks $A,B$ already on the board, possibly the same. Find a mask $C$ such that **$A$ then $B$** keeps exactly the same items as **$C$ then $A$**. The first item deleted by $C$ must be the first item that survived $A$ and was then deleted by $B$. If there is no such item, use all ones.

Put $C$ on the board. Every new mask can be used in either role. A board is complete when every ordered pair has at least one answer on the board.

**Delayed deletion (DD).** For every $k$, can you reach a complete board on which the starting mask, used $k$ times in succession, still leaves at least one item?

All masks have the same width. The initial mask and the width may depend on $k$. Choices are allowed, and you only need one successful run. There are at most $2^N$ different masks. Equivalently, look for a finite set of masks containing the starter and closed under some answer for each pair. From such a set one can build a board by adding answers from the set until no pair is unanswered. The statement is $\Pi^0_2$. Its objects are just deletion rules.

**Example.** Start with 01101. Its successive outputs are $(1,2,4)$, $(2,4)$, $(4)$, then the empty list. For the first challenge $A=B=01101$ an answer is 10101. This keeps $(0,2,4)$, on which $A$ keeps $(2,4)$. The first deletion of 10101 is 1, the first item newly lost in the second pass. The checker finishes this board with 26 distinct masks. For these small examples it chooses the smallest legal answer when the leftmost bit has weight one and each successive bit has twice the weight. The general principle allows other choices.

The condition on the first deletion has a simple meaning. A later start for $C$ would leave the first newly lost item at its original position, where $A$ would still keep it. The rule asks for the latest possible start.

Let $w(k)$ denote the least successful width. Then

| Passes $k$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Width $w(k)$ | 1 | 2 | 3 | 5 | at least 257 |
| Without the condition on the first deletion | 1 | 2 | 3 | 4 | 5 |

Without that condition the single mask deleting just the first item answers its own challenge. No mask beginning with 0 can do better than losing one item per nonempty pass. Sections 4–6 show that requiring the latest start forces growth beyond the functions PA proves total.

## 2. The algebra behind the question

Write $a(i)$ for the position of the $i$th 1 of $A$, counting from 0, and $N$ if it is missing. Include $a(N)=N$. Such maps are strictly increasing until they reach $N$, and $a(i)\ge i$. Let $d(a)$ be the first zero of $A$, or $N$ for the identity. Equivalently, $d(a)$ is the first position moved by $a$. On indices the application of $A$ followed by $B$ is the composite $ab=a\circ b$.

The entire board rule becomes

$$
\forall a,b\ \exists c\qquad ca=ab,\qquad d(c)=a(d(b)).
\qquad (1)
$$

The first item newly lost is precisely $a(d(b))$, including the convention for $N$. For any marked trajectory of $b$, a witness $c$ acts on the copy drawn by $a$ as $b$ did on the original. The second equality says exactly where $c$ starts moving. In particular, it fixes all earlier positions, even positions omitted by $a$. That is the feature used in every copying step below.

For elementary embeddings the motivating equations are $j(k)\circ j=j\circ k$ and $\operatorname{crit}(j(k))=j(\operatorname{crit}(k))$. Here we retain just their effects on positions. The earlier simultaneous filtering puzzle had several freely chosen sequences whose later rows survived compression. The new ingredient is that **every answer must itself serve as a filter for all further challenges**. This is a different weakening of the embedding relations. It does not need the exact period-filtering conjecture from the earlier note.

### Closing under composition costs nothing

We can include the identity and all composites in a successful board while retaining (1). To move a fixed $a$ past a product $b_1 b_2$, answer separately by $c_1,c_2$ and use $c_1c_2$. This works since $d(uv)=\min(d(u),d(v))$. To move $a_1a_2$ past $b$, first solve $c_2a_2=a_2 b$, then $c a_1=a_1c_2$. The first moved positions transform correctly in both steps. These two inductions handle all words. Only $2^N$ different actions can occur.

### Upper bound from Laver tables

Let LT say that the periods of row 1 in the classical Laver tables are unbounded. At level $N$ take all actions

$$
a_r(i)=v_2(r*2^i),\qquad v_2(0)=N
$$

with table residues modulo $2^N$. These are the enumerations of the levels where row $r$ doubles its period. Their first moved positions are $v_2(r)$. Left distributivity and the valuation law give (1) with answer $a_{r*s}$ to $a_r,a_s$. Repeated identical actions may be merged. Each challenge only needs one answer, so representatives can be chosen separately. See [Hu, §3.1, equations (3.2)–(3.3)](https://hexagonmath.org/pdf/2612.03816v1#page=7).

Row 1 starts by omitting position zero. Under LT, every fixed number of 1s appears in its record at a sufficiently high level, and any already visible positions are stable under projection. Starting at 0 and successively increasing the level to see the next image therefore gives any finite number of passes, in PA. Thus $\mathrm{LT}\Rightarrow\mathrm{DD}$.

This uses only the forward transport identity. No assertion about extra matches of ranges is involved.

## 3. The rule permits behavior outside left-distributive multiplication

Two small checks distinguish the problem from asking directly for a Laver table.

1. The mask 01011 can generate a complete eight-mask board. It does not occur as a period-doubling record in the classical table of level 5.
2. The 26-mask board from 01101 admits **no** selection of its answers making a left-distributive binary operation. In fact the following obstruction can be checked among all 32 possible answer masks, and the checker verifies it by direct enumeration.

Write $A*B$ for a possible answer on the 26-mask board. The following rows list the possible values in two tests of distributivity.

| $A$ | $B$ | $D$ | $A*B$ | $A*D$ | $B*D$ | $A*(B*D)$ |
|---|---|---|---|---|---|---|
| 11100 | 10100 | 01100 | 10100 | 01100 | 00100, 00101, 00110 | 00100 |
| 11110 | 10101 | 01100 | 10100 | 01100 | 00111 | 00110 |

Left distributivity would force the single product of 10100 with 01100 to have two different values. This is an obstruction on the visible masks. It leaves room for a richer multiplication with several representatives per mask, as happens for Laver rows. It also leaves open whether DD implies LT as an arithmetic principle.

## 4. Three elementary ways to copy a diagram

The lower bound adapts [Dougherty, §§2–3](https://arxiv.org/pdf/math/9205202) and [Qi, §§2–3](https://arxiv.org/pdf/2501.06733). For clarity the needed combinatorics is proved here. A diagram in the proof is a list of marked positions on the board, with claims that particular masks take certain positions to others. No diagram is required in the statement of DD.

All displayed points in a diagram are strictly below $N$. When an action $u$ takes the last point to a visible point, it takes all earlier points to visible points in strictly increasing order. Replace each witness $b$ by any $c$ from (1) for $u,b$. All indicated arrows, and all first moved positions, transfer to their images. There is no need for the choices made in different transfers to agree.

Write $p\to q\to r$ for a single action with first moved position $p$ sending $p$ to $q$ and $q$ to $r$. Use the same convention for longer or shorter paths.

**Lines.** A line of length $M$ from $b$ to $c$ based at $a<b$ consists of

$$
b=y_0<y_1<\cdots<y_M=c
$$

and witnesses $a\to y_{i-1}\to y_i$ for $1\le i\le M$. Different steps can have different witnesses. Each step at least doubles the distance from $a$, since the witness is increasing and sends $a$ to $y_{i-1}$. Hence $c-a\ge 2^M(b-a)$.

Three operations will suffice.

1. **Stretch the endpoint.** Given a line ending at $v$ and an action with first moved position $v$ taking $v$ to $w$, transport just the last witness. The line now ends at $w$ with unchanged length. A witness $p\to q\to r$ supplies a witness $q\to r$ by transport through itself.
2. **Double a line.** Given a line from $b$ to $c$ based at $a$ and a witness $b\to c\to d$, copy the line by the witness. It fixes $a$ and produces a line from $c$ to $d$. Concatenate. In particular, given $a\to b\to c\to d$ and a line of $M$ steps from $b$ to $c$ based at $a$, transport the line by that longer arrow. This produces $M$ witnesses from $c$ to $d$ based at $b$. Use each to double the growing original line. We obtain $M2^M$ steps from $b$ to $d$ based at $a$.
3. **Double an interval.** If a block of marked points runs from $p$ to $v$ and a witness gives $p\to v\to w$, copy the entire block by it. The copy runs from $v$ to $w$ and fits after the original with just the shared endpoint. All points below $p$ stay fixed. With $M$ successive such witnesses based at $p$, each acting on the entire block accumulated so far, the result is $2^M$ copies of the original block.

For instance, if a starter survives four passes, write its orbit $a<b<c<d<e$ starting at 0. The starter gives a one-step line from $b$ to $c$ and $a\to b\to c\to d$. Operation 2 gives a two-step line from $b$ to $d$. The square of the starter takes $(a,b,c)$ to $(c,d,e)$. Transport the original one-step line by the square to get $c\to d\to e$. Copy $a\to b\to c\to d$ by this last witness to get $a\to b\to d\to e$. Operation 2 now gives $2\cdot 2^2=8$ steps from $b$ to $e$. Thus $e-a\ge256$, proving the width bound 257. For three passes the same first doubling gives 5. The lower bounds for zero through two passes are immediate and the checker supplies the four small examples.

## 5. A finite estimate for every ordinal notation below $\varepsilon_0$

The proof uses the fast-growing functions in the convention

$$
F_0(n)=n+1,\qquad F_{\beta+1}(n)=F_\beta^{\,n+1}(n),\qquad
F_\lambda(n)=F_{\lambda[n]}(n).
$$

The exponent denotes iteration. To form $\lambda[n]$ in Cantor normal form, split off the final summand $\omega^\gamma$. If $\gamma=\delta+1$ replace that summand by $n+1$ copies of $\omega^\delta$. If $\gamma$ is a limit, apply the same procedure inside its exponent. Expand finite coefficients as repeated summands. We will produce finite computation trees for these equations. We do not assume that induction along these ordinal notations is available.

### Forests and their marked positions

Draw a notation as an ordered forest. Each summand $\omega^\gamma$ is a node whose children form the forest for $\gamma$. Thus 0 has no nodes, 1 has a single root, and $\omega$ has a root with one child. Number nodes in preorder starting at 1. Let $t_i$ be the parent number, or 0 for a root. This is Qi's pattern sequence, stated as a forest.

A chart for a forest of $k$ nodes has points

$$
a<b<c<x_0<x_1<\cdots<x_k
$$

and an action $a\to b\to c\to x_0$. For each node $i$ require one action with first moved position $a$ taking the three inputs $(a,b,c)$ to

$$
(p_i,x_{i-1},x_i),\qquad
p_i=\begin{cases}
 c & t_i=0,\\
 x_{t_i-1} & t_i>0.
\end{cases}
$$

In particular every adjacent pair $x_{i-1},x_i$ admits a witness $x_{i-1}\to x_i$. Indeed we have $b\to c$ by transporting the initial action through itself, and we can transport that short arrow by the action for node $i$.

**Estimate.** Suppose a chart for $\alpha$ is equipped with a line from $b$ to $c$ based at $a$, of length $M\ge\max(2,n)$. Then the computation $F_\alpha(n)$ terminates. There is a line from $b$ to $x_k$ based at $a$ of length at least $\max(2,F_\alpha(n))$.

**Induction measure.** In the fixed board use the lexicographic pair

$$
(x_k-c,\;N-k).
$$

The first component is the available interval length. At equal interval length, more marked nodes give a smaller second component. Both are nonnegative integers bounded by $N$. This choice of measure is important because a copy can leave the right endpoint unchanged.

**Zero.** Use operation 2 with the initial action to get $M2^M\ge\max(2,n+1)$ steps.

**Successor.** The final node $k$ is a root with no children. Delete it. What remains is a chart for $\beta$ from $c$ to $x_{k-1}$, with common anchors $a,b$. The deleted action takes $(a,b,c)$ to $(c,x_{k-1},x_k)$. Transport the input line by that action. This gives $M$ successive witnesses based at $c$, starting at $x_{k-1}$ and ending at $x_k$.

Double the entire chain of charts using each of these witnesses in turn, as in operation 3. Each copy of a chart has its own input point in place of $c$, namely the previous chart's endpoint. Its inputs $a,b$ remain fixed. We obtain $2^M$ consecutive charts for $\beta$, spanning $c$ to $x_k$. Each has strictly shorter span than the parent chart.

Run the induction hypothesis on the first $n+1$ charts in order, feeding the numerical result and the line returned by one invocation into the next. There are enough charts since $2^M\ge n+1$. This computes $F_\beta^{\,n+1}(n)$. If there are unused charts, carry the line to the end by operation 1. Within any chart the first step from its input $c'$ to its $x'_0$ follows by two self-transports along the initial orbit. The remaining steps are the adjacent arrows above.

**Limit.** The final node $k$ has a parent $t>0$. Let $p=x_{t-1}$. Delete the last node. The block of nodes $t,\ldots,k-1$ is nonempty and spans the interval $p$ to $x_{k-1}$. The deleted action takes $(a,b,c)$ to $(p,x_{k-1},x_k)$. Transport the input line by that action to obtain $M$ successive witnesses based at $p$. Double the block $M$ times.

In a copy, the anchors $a,b,c$ stay fixed. A parent numbered below $t$ stays in place, and a parent within the block is copied to the corresponding parent of the new node. This follows by applying the copying action to the indicated point $x_{t_i-1}$, which is below $p$ exactly when $0<t_i<t$. A root keeps pivot $c$. Thus the result is the old prefix followed by $2^M$ copies of the block, including the correct parent pointers.

Keep the first $n+1$ copies. The resulting forest is exactly $\alpha[n]$. To check this, the last leaf is the final summand 1 in the exponent represented by the children of its parent. Removing that leaf and repeating the now shortened parent tree $n+1$ times implements the successor-exponent clause. Every ancestor above the parent is unchanged, which implements recursion through limit exponents.

If we discarded some copies, the right endpoint has strictly decreased. Otherwise $2^M\ge4$ and the number of nodes has increased from $k$ to

$$
(t-1)+2^M(k-t)>k.
$$

Either way the induction measure has decreased. Apply the hypothesis with the original input line and numerical input $n$. Stretch the returned line to $x_k$ along the unused adjacent arrows if needed. This computes $F_{\alpha[n]}(n)$ and completes the estimate.


## 6. From one surviving mask to the charts

Let the starter be $j$ and write $u_i=j^i(0)$. If it survives $L$ passes, then $u_0<\cdots<u_L<N$. Self-transport repeatedly gives actions $s_i$ that fix all positions below $u_i$ and send $u_j$ to $u_{j+1}$ for $i\le j<L$. Indeed, $s_0=j$ and an answer to $(s_i,s_i)$ acts as the required shift on the next tail.

Consequently on this orbit we can realize any prescribed strictly increasing partial map of **indices** whose displacements are nonnegative and nondecreasing, provided all target indices are at most $L$. For input indices in increasing order, shift the first specified point to its target with the appropriate tail shift, then do the same for each next point at its current index. The earlier targets remain fixed. Composition is available by §2. The distinction between orbit indices and physical positions matters here.

For any forest of $k$ nodes and any input $n$, put $M=\max(2,n)$ and take

$$
L=M+2+kM,\qquad
a=u_0,\quad b=u_1,\quad c=u_{M+1},\quad x_i=u_{M+2+iM}.
$$

All chart arrows can be realized.

- For the initial arrow, transport the starter's initial orbit segment $u_0\to u_1\to u_2\to u_3$ by $s_2^{M-1}$. This fixes $a,b$ and gives the required arrow.
- For the node actions the output indices of the last two points differ by $M$, just like the last two input indices. The first two outputs are strictly ordered. Thus the index construction applies and the first point $a=0$ is moved.
- For an input line, transport $u_0\to u_1\to u_2$ by $s_1^i$ for $0\le i<M$. This gives the successive steps from $b$ to $c$ based at $a$.

It follows from §5 and the distance bound in §4 that **any** successful board for $L$ passes has

$$
N>2^{F_\alpha(n)}
$$

whenever the forest of $\alpha$ has $k$ nodes. For $\omega_0=1$ and $\omega_{i+1}=\omega^{\omega_i}$ the forest of $\omega_i$ has $i+1$ nodes. For example, for $n\ge2$ we obtain

$$
w(n^2+2n+2)>2^{F_{\omega_n}(n)}
$$

whenever this width exists. The uniform calculation for independent $i,n$ is more useful for reflection than the diagonal inequality alone.

### Arithmetic consequence

The entire argument to this point is formalizable in PA using finite sequences. The measure in §5 can be replaced by the single integer $(N+1)(x_k-c)+N-k$. Use strong induction on this integer for all charts, all forest codes and all permitted numerical inputs on the given board. The successor case concatenates finitely many computation trees by ordinary induction. The limit case verifies a change of a finite forest by following its final branch. On finite codes the tree evaluation satisfies the usual defining equations for the fast-growing hierarchy, so the same induction certifies convergence in the standard arithmetization. There is no appeal to transfinite induction up to $\varepsilon_0$.

Thus DD yields, uniformly for all $i,n$, convergence of $F_{\omega_i}(n)$. [Anton Freund, Theorem 3.12 and the discussion on pp. 1–2](https://arxiv.org/pdf/1512.05122) gives in $I\Sigma_1$ the uniform implication from totality of $F_{\omega_i}$ to $\Sigma_1$ reflection for $I\Sigma_i$ for all $i\ge2$. Every finite PA proof translates into some such fragment by bounding its induction formulas' syntactic complexity, uniformly in its proof code. We therefore obtain the proposed implications over PA

$$
\boxed{\mathrm{LT}\ \Longrightarrow\ \mathrm{DD}\ \Longrightarrow \mathrm{RFN}_{\Sigma_1}(\mathrm{PA})\ \Longrightarrow\ \mathrm{Con}(\mathrm{PA}).}
$$

In words, if DD holds then every PA proof of an existential arithmetic assertion with a bounded numerical check has a genuine numerical witness. In particular, if PA is consistent it cannot prove DD. This is a lower bound only.

## 7. How much of the rule carries the lower bound?

There is a further weakening that preserves this proof. Ask only that $C$ start at the prescribed first deletion and that the two final lists agree at **any three ranks chosen by the challenger**. Count from zero and treat positions past a list's end as the same blank. The answer can depend on the three ranks. The proof needs a single answer for each specified triple of arrows, regardless of its values elsewhere.

Here is the detail that makes three ranks enough. In §6, for any requested set of at most three indices $j\ge i$ with $j<L$, construct a tail shift with first moved position $u_i$ that sends those $u_j$ to $u_{j+1}$. For $i=0$ use the starter. At step $i+1$ ask for the preceding shift on indices $j-1$ for the requested $j$. Transport that shift by the **original starter**, testing the equations at $u_{j-1}$. The starter acts on the entire orbit. The new shift has first moved position $u_{i+1}$ and gives exactly the requested arrows. All smaller positions are fixed. Each use of the index construction may now choose the shift for just its three current points.

The three-rank property persists on taking the monoid closure. For the right factor $b_1 b_2$, test transport of $b_2$ at the given ranks and transport of $b_1$ at their $b_2$-images. For the left factor $a_1 a_2$, first transport by $a_2$ at the given ranks, then by $a_1$ at their $a_2$-images. Ranks equal to the end marker need no test. First moved positions still transfer exactly. In copying a diagram the action doing the copying is an actual mask, and each witness being copied specifies at most three arrows. The lower bound therefore holds even in this version.

In the other direction, tests on triples cannot be replaced for free by testing every rank with the same answer. The proof gives the chain of implications from DD to the three-rank version to reflection. Whether two ranks suffice for the same strength is an interesting next question.

### One, two and three ranks

**One rank gives exactly $k+1$ positions for $k$ passes.** Take every map fixing an initial segment and shifting the remaining positions right by a constant positive amount, with truncation at $N$. Include the identity. For a test at $t$ the answer must start moving at $p=a(d(b))$. If $p=N$, use the identity. If $a(t)<p$, the equation is automatic. Otherwise, for $a(t)<N$, shift by $a(b(t))-a(t)>0$ from $p$ on. At $a(t)=N$ any positive shift works. This board contains the shift by one starting at zero.

**Two ranks already force a tower.** Put $T_0=1$ and $T_{i+1}=2^{T_i}$. For $k\ge2$ the width is at least $1+T_{k-1}$. Start with the two-arrow line $u_{k-2}\to u_{k-1}\to u_k$ of length one from the tail shifts. If we have an $m$-step line from $u_{i+1}$ to $u_k$ based at $u_i$ with $i>0$, start a new line with $u_{i-1}\to u_i\to u_{i+1}$. Use each old witness to double this new line, producing $2^m$ steps from $u_i$ to $u_k$ based at $u_{i-1}$. This only transports two arrows at once. Repeat to base $u_0$, then use the distance bound. The tower lower bound alone is compatible with PA.

**The local tests really differ for every adjacent pair of arities.** Here is a construction for each $r\ge1$ of a board passing the $r$-rank test but failing the $(r+1)$-rank test. A board in this example is a set on which all pairs are tested. It need not be generated by a particular starter.

Put $h=2r+1$ and $N=2h$. Include all initial-segment masks $P_i$ keeping $[0,i)$, for $0\le i\le N$. Also include every mask supported in $[h,N)$ except the one whose list is

$$
D=(h,h+2,\ldots,h+2r-2).
$$

For $A$ supported in the upper half and $B=P_i$, use $C=P_{a(i)}$. For two upper-half masks, the target list is empty and $P_{a(0)}$ works. For $A=P_i,B=P_j$, use $P_j$ if $j<i$ and the identity otherwise.

For $A=P_i$ and $B$ an upper-half mask, use the identity when $i=0$. Otherwise take the part of $B$ below $i$. This answer works unless that part is $D$. In that case, if one of the first $r$ ranks is untested, increase that entry of $D$ by one. Otherwise all $r$ tests are spent on those first ranks and one can append $h+2r$. The resulting masks are allowed and have the prescribed first deletion at 0. Here $i\ge r+1$ whenever the exception occurs.

Finally take $A=P_{N-1}$ and $B$ with list $D$ followed by $N-1$. Testing ranks 0 through $r$ requires exactly the $r$ entries of $D$ and then a blank. Since $N-1>r$, only the omitted mask would work. This separates the board conditions. It does not separate their uniform arithmetic strengths.


## 8. Relation to prior work and what is still missing

- [Dougherty and Jech, *Finite left-distributive algebras and embedding algebras*, especially §5](https://arxiv.org/pdf/math/9209202) study increasing functions with an actual left-distributive operation. The board has only an existence rule, with no coherence across choices. Section 3 shows why that distinction is real.
- [Dougherty, *Critical points in an algebra of elementary embeddings*](https://arxiv.org/pdf/math/9205202) is the source of the line-doubling method. [Renrui Qi, *Notes on Laver Tables*, especially Definitions 3.12 and 3.14 and Lemma 3.15](https://arxiv.org/pdf/2501.06733) supplies the decisive ordinal patterns. The forests in §5 are a presentation of those patterns. My contribution here is the proposed reduction to a finite deletion rule, including the finite descent measure, the construction from any long orbit and the three-rank variant. I have not established priority for these observations.
- [Hu, *Classical Laver tables and the Wholeness Axiom*](https://hexagonmath.org/pdf/2612.03816v1) gives the very strong calibration of LT. Applying that theorem as an upper bound says that uniform $\Sigma_1$ soundness of ZFC with each standard finite degree of hugeness suffices for DD. The reverse direction remains open here. The obstacle in trying to use Hu's proof directly is that the same transported row can be reached by different routes. His §7 uses compatibility of such transports, for instance in Lemma 7.1. Individual solutions of (1) need not have it.

**Research priority.** Try to separate the two-rank and three-rank tests, and look for a way to compare different answers using only the common positions forced by the mask rule. Recovering stronger reflection from that rule would advance the program. Adding left distributivity by hand would assume precisely the compatibility we want to understand.

The accompanying Python checker builds the small boards, verifies the two obstructions, tests small classical tables, and checks the forest-copy identity on finite examples. It is a check of finite claims and conventions. The general proof above is mathematical.

