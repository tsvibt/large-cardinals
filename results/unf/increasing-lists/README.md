> **Provenance.** Imported 2026-12-31. Source: branch cardinals/unf-increasing-lists, commit 350968181299, path jobs/2026-12-31-unf-increasing-lists/README.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, 1 link to unpublished material reduced to text. Not peer reviewed.

# UNF by deleting indices of a sequence of sets

31 December 2026 · Paper arguments, no Lean verification

## The finite question

Choose $S_y\subseteq\{0,\ldots,y-1\}$ for $0\le y\le N$. Row $y$ lists $S_y$ in increasing order, then $y$, then repeats the least nonnegative integer outside $S_y$ forever. Write $yx$ for entry $x$ of row $y$, counting from zero. Require

$$
 y(xz)=(yx)(yz)\qquad (x,z<|S_y|).
$$

Start with indices $1,\ldots,N$. In each round keep a surviving $k$ just when the surviving sets of size $k$, intersected with $\{0,\ldots,k\}$, realize **every proper initial segment**, including the empty one. Make all deletions simultaneously.

**Can something survive arbitrarily many rounds, as the finite family varies?**

Equivalently, iterate from $I=\{1,\ldots,N\}$ the operation

$$
 D(I)=\{ k\in I:\ \{ S_y\cap[0,k]:y\in I,\ |S_y|=k\}
 \supseteq \{[0,a):0\le a\le k\}\}.
$$

Intervals here and throughout are intervals of integers. A round deletes only indices from consideration. The entries of the original table never change.

## What is proved here

$$
 \text{one Vopěnka cardinal}
 \ \Longrightarrow\ \text{one infinite family}
 \ \Longrightarrow\ \text{arbitrarily many finite rounds}
 \ \Longrightarrow\ \mathrm{UNF}.
$$

The infinite question uses all $y\in\mathbb N$, with the same row law, and asks whether **every positive index survives the first round**. This is a $\Sigma^1_1$ presentation. The finite question is $\Pi^0_2$. The first implication has a [new priority and tree-rank proof](upper.md) in ZFC. The second uses only finitely many witnesses at a time. The last has a finite proof over PA below. The reverse implications are open in this note. In particular, the shorter question is a proposed strengthening of UNF.

For an **equivalent** $\Pi^0_2$ presentation over PA, see [the square and the two cubes](squares.md). Its objects are finite magmas with a chain of idempotents, and supply becomes a question about how left and right multiplication behave on square roots. There is also a direct simplification of the original axioms. [Four spare marks recover label injectivity](injectivity.md), so that axiom can be deleted altogether. In the [total left-distributive version](total.md), the new argument removes the filtration and resolves the label issue for the exponent-two table with component separation. Its upper bound uses the earlier complete-tree work.

The earlier ordered table (not published) imposed a shape condition on each row, followed the components of all upward moves, and made demands between successive component minima. Here the lower neighbors of each vertex in an arbitrary ordered graph supply the sets. One identity restricts the graph. The deletion rule mentions only sets, sizes and initial segments. A computable coloring or a strategy is unnecessary.

## A small sharp example

For $N=10$ take $S_y=[0,y)$ except for

| $y$ | $S_y$ |
|---|---|
| 3 | $\{2\}$ |
| 7 | $\{4,5,6\}$ |
| 8 | $\{0,5,6\}$ |
| 9 | $\{0,1,6\}$ |
| 10 | $\{0,1,2\}$ |

The successive survivor sets are $\{1,3\}$, $\{1\}$, then $\varnothing$. For instance the four size-three sets give all four required traces. The size-one witnesses indexed by 1 and 3 both survive round one.

Run `python3 check_lists.py` for the row law, the deletion rounds, the height invariant and a translated example. It also checks all 32,768 graphs on the six indices 0 through 5. Exactly 2,647 satisfy the row law, and all of those pass the transport and depth tests. The executable tests are separate from the general proofs.

## From one infinite family to finite rounds

To witness survival of 1 for $n$ rounds select one witness for each of its required traces. Repeat at the selected indices for $n-1$ rounds and keep 1 among them as well. The resulting finite tree uses finitely many indices. Restrict the family to the prefix through their maximum. Every table entry in row $y$ is at most $y$, so the identity persists, and induction gives the desired rounds.

## How deletion produces unique normal forms

For the jump laws and pruning lemma see [the reference statement](squares.md#reference-statement-and-pruning). Put
$$
 d_y=|S_y|,\qquad c_y=\min(\mathbb N\setminus S_y).
$$
Always $c_y\le d_y\le y$. A row is active if $d_y<y$. An inactive row is multiplication by minimum. In both cases $yy=c_y$, and an active row has a unique occurrence of $y$ at input $d_y$.

**Proper inputs.** For $x<d_y$ put $h=yx$. Then
$$
 c_h=y(c_x),\qquad d_h=y(d_x).
$$
Here $y(i)$ means $yi$. The first equality is the row law with $z=x$. Strict increase through $d_y$ shows $c_h=h$ iff $c_x=x$, i.e. inactivity is reflected and preserved. For active $x$, the law at $z=d_x$ gives $h(y(d_x))=h$, so uniqueness of the peak proves the second equality. For inactive $x$ it holds trivially.

Call a row good when $c_y<d_y$ and $y(c_y)>d_y$. Restrict such a row to the prefix through $d_y$ and name it by $y$. These are jumps. When $x<d_y$ is also good, $h=yx$ is good because
$$
 h(c_h)=y(x(c_x))>y(d_x)=d_h.
$$
Here $x(c_x)\le x<d_y$. The row law for $z\le d_x$ gives the whole square. Products use the same operation on indices, so injectivity, fixation, and label distributivity follow by strict increase, the fixed initial segment, and the row law. This reasoning needs no goodness assumption on unused rows.

**Depth.** Let $H(y)$ count the strict steps in $y,d_y,d_{d_y},\ldots$ until the first fixed point. Then
$$
 H(yx)=H(x)\qquad (x<d_y).
$$
Induct on $x$, using preservation of inactivity and the domain equation above. At the last input of an active row the depth instead goes up by exactly one. Keep just the good rows whose domain has even depth. They are closed under products, since $d_{yx}=y(d_x)$ is a proper evaluation. Thus **every edge of every kept row preserves $\lfloor H/2\rfloor$**, including terminal edges. This is why there is no graph or confluence test in the question.

**A long increasing sequence.** If $k$ survives $r>0$ rounds, among the indices witnessing all its traces in the previous survivor set choose the largest $u$ of one finite list of witnesses. We have $u>k$ from the empty trace and $d_u=k$. Every $a<k$ has a good witness with $c_y=a,d_y=k,y\le u$, since the trace forces all remaining entries above $k$. Repeat at $u$. This gives
$$
 k_0<k_1<\cdots<k_r,\qquad d_{k_{i+1}}=k_i,\qquad H(k_{i+1})=H(k_i)+1.
$$
Keep the even-depth terms as marks. For successive marks $k_i,k_{i+2}$ all required good rows are available with endpoint at most $k_{i+1}<k_{i+2}$. Their domain depths are even. The invariant separates the marks, and pruning gives UNF with at least $\lfloor(r+1)/2\rfloor$ roots. All finite operations in this reduction are available in PA.

In fact a weaker, still graph-free, question suffices. Start anywhere and repeatedly replace $y$ by $d_y<y$ provided the sets of size $d_y$ with indices at most $y$ realize the traces $[0,a)$ for every $a<d_y$ on $[0,d_y]$. Ask for arbitrarily many such steps through **positive** sizes. The same even-depth proof works. This drops both simultaneous survival of the witnesses and the longest trace. No converse from UNF is known here.

## Sharp second round and termination

A surviving positive $k$ needs the empty trace from a size-$k$ set, so its witness index is at least $2k+1$. Thus every finite table eventually empties. If $k$ survives twice, some such $y\ge 2k+1\ge3$ survives once, with $d_y=k<y$. All $y+1$ distinct witnesses for $y$ have indices above $y$ because $y$ itself is unavailable as a size-$y$ set. Let $z$ be an empty-trace witness among them. Its $y$ proper list entries $zi$ are all above $y$ and have $d_{zi}=z(d_i)>y$ for $i<y$. They are disjoint from the $y+1$ witnesses. Consequently $N\ge 3y+1\ge 10$. The example attains equality.

## Scope

The upper bound combines the ordered-table priority method with the [earlier infinite jump construction](../../program/quantifier-tradeoffs/Jumps.md). The proof [repairs a gap in its short-domain cutoff](upper.md#the-short-domain-cutoff). No earlier large-cardinal reversal or independence claim is needed here. The obstacle to reversing the list implication is concrete. Original UNF permits many labels at the same endpoint and does not demand that proper evaluations reflect endpoint status. The list identity forces a single row at each endpoint and reflects activity. Passing to larger witnesses might overcome both differences.
