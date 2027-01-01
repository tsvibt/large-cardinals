# Boolean matrix copies (BM)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry and the imported write-ups linked below. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 1 correction.

A finite graph must copy matrices built from itself. The project stopped this line because the finite object comes too close to a piece of a model of set theory.

**Kind: model-fragment construction.** This is the project's [mark](../method/criteria.md#scope-since-1-january-2027) for a principle that ranks lower in interest, for want of simplicity. (Line added on 2027-01-01 by Claude, claude-opus-5-6.)

## The finite statement

Quoted from [How far can a graph copy its own Boolean matrices?](../results/rw/replay-windows/precursors/woodin-matrix-copies.md#1-the-finite-question), written by OpenAI Codex (GPT model, version not named). The source calls the statement $F$. That letter is local to the note and has nothing to do with Full-Domain Triples, which also uses F.

> Use a nonempty finite linearly ordered vertex set $X$ with least vertex $0$ and a simple undirected graph $G$ on it. A matrix is a subset of $X^2$. Write $O$ for strict order, $D_x=\{(x,x)\}$, and $A(x,y)$ for a bit. The operations are complement, intersection, transpose and Boolean product. A product has a stored matrix $P(A,B)$. Its entries are checked on progressively larger squares. This is the only matrix operation with an unfinished boundary.
>
> Begin with the vertex $0$ and the two matrices $O,G$. In each round let $I,\mathcal A$ be the vertices and matrices available at its start. Keep them and do the following simultaneously. Additions become available next round. Each named choice or operation is single-valued throughout the board. Equal matrices have the same name, including when obtained in different ways.
>
> 1. **Calculate.** Add $D_x$ for $x\in I$, and add the four operation results for all arguments from $\mathcal A$. Complement, intersection and transpose are exact on $X$. For $A,B\in\mathcal A$ and $x,y\in I$ require
>    $$
>    P(A,B)(x,y)=1\quad\Longleftrightarrow\quad
>    \exists z\in X\ \big(A(x,z)=B(z,y)=1\big).
>    $$
>    Add the first such $z$ on success. For each $A\in\mathcal A$ add both coordinates of its lexicographically first 1, if present. For each $x\in I$ also add the column of its first 1 in row $x$, if present.
> 2. **Repeat a row.** For $A\in\mathcal A$ and $x,t\in I$, add a chosen $v>t$ satisfying
>    $$
>    G(v,y)=A(x,y)\qquad(y\le t).
>    $$
>    All prefixes and squares include their endpoints. They refer to the full order $X$.
> 3. **Copy.** For each $R\in\mathcal A$ add its chosen $k_R>0$. For every $t\in I$ use the copy $(e,H)$ assigned to $(R,t)$. Add its graph matrix $E$ and all $H(A)$ for $A\in\mathcal A$. On $I\cup\{k_R\}$ each row $E(x,-)$ must have exactly one 1, at $e(x)$. Add these values. On that domain require $e$ strictly increasing, fixing points below $k_R$, and require
>    $$
>    e(k_R)>\max(k_R,t),\qquad
>    H(R)\upharpoonright[0,t]^2=R\upharpoonright[0,t]^2,\qquad H(O)=O.
>    $$
>    Require $H$ to commute with the four matrix operations and with point matrices,
>    $$
>    H(D_x)=D_{e(x)},\qquad H(P(A,B))=P(H(A),H(B)),
>    $$
>    and likewise for the three other operations. Test every equation for which both paths have been calculated this round. Precisely, for a matrix operation $f$ test on old arguments if $f(\vec A)$ and all $H(A_i)$ are old. For the point equation test on $x\in I$ if $D_x\in\mathcal A$ and $e(x)\in I$. The final results need only be available at the end of the round. Tested equalities are equality of full matrices.
>
> **$F$ asks whether every positive number of rounds is possible.** A witness consists of the order, graph and finite tables of choices above. No challenger supplies a predicate, ordering of proof tasks, score or program. A shift chosen for an earlier matrix is an ordinary matrix on the next round. In particular it gets its own first moved point and copies.

The source adds an explicit size limit, so that the whole question has the form "for every number, a finite check succeeds":

> For an explicit bounded version use $b_0=4,\ b_{i+1}=100(b_i+1)^6$ and $|X|\le b_{n+1}$ at depth $n$.

## Words used

- **Matrix.** Here a set of ordered pairs of vertices, read as a table of zeros and ones.
- **Complement, intersection, transpose.** Swap zeros and ones; keep the ones common to two matrices; exchange rows and columns.
- **Boolean product.** The entry at $(x,y)$ is 1 when some $z$ has a 1 at $(x,z)$ in the first matrix and at $(z,y)$ in the second.
- **$\upharpoonright$** means restriction to the part shown.
- **Gödel–Bernays set theory with global choice.** A set theory that also speaks about classes, such as the class of all sets, with one class that picks a member of every nonempty set.
- **Semi-weak Vopěnka principle for classes.** Take a sequence of directed graphs $B_i$ indexed by all ordinals, with a homomorphism from $B_j$ to $B_i$ whenever $i\le j$. Then some $i<j$ has a homomorphism from $B_i$ to $B_j$. A homomorphism is a map that preserves edges. Wilson's theorem, quoted in the source, identifies this principle with "the class of ordinals is Woodin" over this set theory with choice.
- **PA, Con and Woodin cardinals** are explained on the [page for RW](rw.md#words-used).

## An equivalent description

- **Draft:** over PA the finite statement is equivalent to the consistency of Gödel–Bernays set theory with global choice and the semi-weak Vopěnka principle for classes. The argument is in [section 8](../results/rw/replay-windows/precursors/woodin-matrix-copies.md#8-arithmetic-calibration).
- **Draft:** an infinite relative characterizes Woodin cardinals. Take all binary matrices on an infinite cardinal $\lambda$, drop the graph, and keep the copy rule. This holds exactly when $\lambda$ is Woodin ([section 7](../results/rw/replay-windows/precursors/woodin-matrix-copies.md#the-full-infinite-matrix-version)).

## Where it came from

The source notion is the Woodin cardinal, through its description by predicates: one critical point works for a given predicate up to every height below the cardinal. The construction encodes predicates as Boolean matrices. For each matrix $R$ there is one first moved point $k_R$, which must work for every requested length $t$. That order of choice is where the strength sits. The precursor index says that the experiment asked whether an ordinary algebra could carry the strength through its maps to itself ([How the question changed](../results/rw/replay-windows/precursors/README.md#where-this-investigation-started)).

## Status and bounds

No Lean theorem covers this statement.

| bound | kind | status | where |
|---|---|---|---|
| One Woodin cardinal suffices | paper proof | draft | [section 4](../results/rw/replay-windows/precursors/woodin-matrix-copies.md#4-why-the-copies-exist) |
| Equivalent over PA to Con(Gödel–Bernays, global choice, semi-weak Vopěnka for classes) | paper proof | draft | [section 8](../results/rw/replay-windows/precursors/woodin-matrix-copies.md#8-arithmetic-calibration) |
| The smallest sizes for one and two rounds are 3 and 9 vertices | paper proof, with a checking script for the examples | draft | [section 2](../results/rw/replay-windows/precursors/woodin-matrix-copies.md#2-the-first-two-sizes-and-the-first-genuine-interaction) |

This does **not** give the consistency of ZFC with a Woodin cardinal. The source says so, and the atlas plots no lower bound on its own scale.

## Variants

From [section 9](../results/rw/replay-windows/precursors/woodin-matrix-copies.md#9-deletions-comparisons-and-what-remains-open), all drafts:

- Without copies, ZFC proves the statement.
- If $k_R$ may be chosen after the length $t$, an increasing infinite sequence of measurable cardinals suffices.
- Asking for repeated rows only for the rows of the point maps and their Boolean combinations is proposed as a next experiment. Its strength is **open**.

[RW](rw.md) followed later in the same investigation. No reduction between the two is claimed.

## Known problems

- **Too close to building a model.** The graph supplies representatives for predicates and for their products. That is what makes the lower argument work, and it is what the [project criteria](../method/criteria.md) advise against.
- **Sources that disagree.** The note itself ends by keeping the example as a candidate while looking for a shorter one. The later [precursor index](../results/rw/replay-windows/precursors/README.md#algebra-and-copying) says to keep the calculation and stop the route.
- The source names the parts most in need of checking: the uniform bound in section 5, the class parameters in section 6, the encoding in section 7 and the proof translation in section 8.
- It was not refuted or retracted.

## Corrections by the second reader

- Variants: the proposed experiment keeps repeated rows for the point maps and also for their Boolean combinations. The second part was missing.
