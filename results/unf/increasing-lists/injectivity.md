> **Provenance.** Imported 2026-12-31. Source: branch cardinals/unf-increasing-lists, commit 350968181299, path jobs/2026-12-31-unf-increasing-lists/injectivity.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Left cancellation is free with four spare marks

Paper proof over PA, 31 December 2026. No proof assistant verification.

**Theorem.** Delete left cancellation (injectivity in the right argument) from [UNF][N], retaining low fixation and left distributivity. This gives an equivalent principle. More generally the conversion works with arbitrary ordered marks and the same supply, preserving any separation of the retained marks in the jump graph.

The idea is to take the kernel of one long composite of copiers. If a row still fails cancellation after passing to this kernel, make a second composite killing the offending pair. The second composite has enough domain to combine both kernels. The number of spare *marks* is independent of the size of the initial system.

## Select a small algebra

Number the ambient chain from zero. Take an initial list of desired marks, ending at $M$, and reserve four more
$$
 M<b<p<q<r.
$$
For each consecutive pair of desired marks $a<a'$ select one supply generator at $a$ for each point below $a$, with endpoint below $a'$. Close just these generators under eligible products, keeping their original domains and all ambient points through $M$. Write $J$ for this closed label set. All endpoints are below $M$. There are at most $M^2$ generators. If $M<4$ there are none, since a jump with $c<A$ ends at or above 3. Hence assume $M\ge4$.

For clarity, the size of $J$ is bounded in terms of $M$ even if the ambient algebra has labels with identical actions and unbounded multiplicities. Let $N_t$ count labels in $J$ with endpoint below $t$. Then
$$
 N_0=0,\qquad N_t\le M^2(1+N_{t-1})^M\qquad (1\le t\le M).
$$
Indeed, in a shortest term for one such label, every copier on the left spine has domain below $t$. Otherwise take the high copier $f$ nearest the result. The remaining spine is
$$
 ((f*g)*z_1)\cdots*z_k .
$$
If $k=0$, a low endpoint forces $f*g=g$. Otherwise $f(A_g)<t\le A_f$, hence $A_g<c_f$. Every further spine domain is below $t$, so slide $f$ outwards by distributivity. More explicitly, whenever the current copied domain $f(A_h)$ is below $t$, the next right operand ends below $A_h<c_f$, hence is fixed by $f$. Thus $(f*h)*z=f*(h*z)$, and at the end the low endpoint erases $f$ by fixation. Both cases contradict shortest length. Consequently all right operands on the spine end below $t-1$. Every genuine product decreases endpoint from its left parent, bounding the spine length by $M$. Counting right-operand lists, padded with a blank, gives the inequality.

In particular
$$
 1+|J|\le (1+M^2)^{(M+1)^{M+1}}\le 2^{2^{(M+2)^2}} .
$$

For example, the exponents in the first inequality can be bounded using $1+N_t\le (1+M^2)(1+N_{t-1})^M$ and summing a geometric progression. For the second use $M+1\le 2^M$ and $\log_2(1+M^2)\le 2^M$.

## A supply of fresh copiers

Prepare $|J|$ successive batches. In each we can choose a jump of **any** critical point $c<M$, its domain above $M+1$ and above every endpoint in earlier batches.

Here are the details, adapting the [disjoint intervals construction][C]. We have $b\ge2M+2$ by critical-zero supply. For each $c<M$ take $g_c$ at $M$ ending below $b$. Make a list of jumps with common critical point $M$, their closed domain-to-target intervals disjoint in increasing order between $b$ and $r$. Start at critical point $b-1$ with the three supplied jumps at $b,p,q$. To lower the common critical point $i$ by one, begin a fresh list with the $i-1$ jump at $b$ ending below $p$. For each old copier after the first, append copies under it of all jumps in the fresh list so far. The old second domain is at least $p$, and the new one is too. All copied domains move and the new critical point is fixed, so the copies occupy disjoint successive intervals strictly inside that copier's interval. Thus length $m$ becomes $2^{m-1}$.

There are $b-M-1\ge M+1$ steps. With $m_0=3$ and $m_{j+1}=2^{m_j-1}$, we get $m_3=128$. Thus $m_{M-1}\ge (M+2)^2+3$ for $M\ge4$ by induction, since from 128 onward each step at least doubles. Two more steps exceed the displayed bound on $|J|$. For the $j$th list member $L_j$ use the batch of jumps $L_j*g_c$. Their domains and endpoints are strictly inside its interval, and each has critical point $c$.

## Words and their kernels

Work in the original, possibly noncancellative, ambient algebra. A word acts rightmost first, and is *defined through* $a$ if its successive point evaluations at $a$ are all defined. The empty word is the identity. Write $W\cdot y$ for successive left multiplication of a label by its letters. If $W$ is defined through $a$ and $B_y<a$, this label action is defined, by strict increase and transport of endpoints at each step. Write $W\cdot V$ for the word of copied letters in their original order when all endpoints in $V$ are below $a$.

Two facts are useful.

1. If $V$ acts through $b<a$ with all letter endpoints below $a$, then $W\cdot V$ acts through $W(b)$ and
$$
 (W\cdot V)(W(b))=W(V(b)).
$$
Indeed this is the point square, iterated over the letters of $W$ and $V$. All intermediate values under $V$ stay below $a$.
2. Under the same hypotheses, for $B_y<b$,
$$
 W\cdot (V\cdot y)=(W\cdot V)\cdot(W\cdot y).
$$
This follows by the same induction using label distributivity. Strict slack $B_y<b$ at the start persists through both point maps. Each letter of $V$ has its own endpoint below $a$, which justifies copying the letter itself.

Maintain a word $W$ defined through $M+1$, initially empty. All its letter endpoints are below the domains of every unused batch. On $J$ identify $y,z$ when $W\cdot y=W\cdot z$. This kernel preserves all three data $c,A,B$ by strict increase of $W$. It identifies only identical point maps, since
$$
 (W\cdot y)(W(i))=W(y(i))\qquad (i\le A_y).
$$
It is a congruence on eligible products by label distributivity. Thus all jumps are unchanged on passing to these label classes. The word need not take its values in $J$.

## Repair a failure of cancellation

Suppose that in the current quotient a copier $v\in J$ fails cancellation. Choose $y,z\in J$ with $B_y,B_z<A_v$ such that
$$
 W\cdot(v*y)=W\cdot(v*z),\qquad W\cdot y\ne W\cdot z.
$$
Strict increase of $Wv$ on the two endpoints gives $B_y=B_z=B$. In particular $B+1\le A_v<B_v<M$, so the required critical point occurs in every batch. The concatenation $Wv$ acts through $B+1$, because $B+1\le A_v$ and $v(B+1)\le B_v<M$.

Take $t$ of critical point $B+1$ from the next batch. Its domain exceeds $M+1$ and all letter endpoints in $Wv$. Put
$$
 U=t\cdot(Wv).
$$
Then $U$ acts through $t(B+1)>A_t>M+1$ by fact 1. Since $t*y=y$ and $t*z=z$ by low fixation, fact 2 shows that $U\cdot y=U\cdot z$. All letter endpoints of $U$ are strictly below $B_t$.

To retain **every previous identification**, put $W'=UW$. The word $U$ acts through $t(B+1)>A_t$, a point above all endpoints in $W$ and above $W(M+1)$. Indeed the latter is either $M+1$ or at most an endpoint in $W$. Thus $W'$ acts through $M+1$. All its letters are below the next unused batch in endpoint. Every old identification survives by postcomposition with $U$. The new pair is also identified, since
$$
 W'\cdot y=(U\cdot W)\cdot(U\cdot y)
           =(U\cdot W)\cdot(U\cdot z)=W'\cdot z.
$$
Here fact 2 applies with $a=t(B+1)$ and $b=M+1$. The new kernel is strictly larger. No assertion that either of the two original words extends the other is needed.

## Finish

At most $|J|-1$ repairs are needed when $J$ is nonempty. Each uses one batch, and all computations and bounds above are finite inductions available in PA. The resulting quotient has label injectivity, low fixation, the square, label distributivity and all chosen supply witnesses. Its point graph is unchanged from that of $J$.

When the original marks are separated in the graph, start with these desired marks alone. Activate the selected supply jumps only when their critical points are present. Alternate activation, product closure and evaluation on retained points until stable. All new points are evaluations, including the three data of each product. Each point therefore descends to a retained mark. No two marks are connected, so these marks are exactly the irreducible points and all reductions have a unique result. Restrict and renumber. This proves the asserted implication to UNF.

**Consequence for the total table.** The [strict endpoint cut](total.md#reading-off-unf) already gives all label laws except possibly injectivity from the original exponent-two total preorder. The theorem above supplies the missing law. Thus in that version one may omit the filtration and every extra kernel hypothesis while still implying full UNF. For the iteration without graph separation the conclusion is the corresponding fully cancellative marked copying principle. This last argument does not supply graph separation.

[N]: ../copying-jumps/Normal-forms.md
[C]: ../copying-jumps/Comparisons.md
