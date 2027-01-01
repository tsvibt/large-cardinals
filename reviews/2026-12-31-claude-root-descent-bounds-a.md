# Report: Square-root descent in Laver tables, upper bound from LT and growth of witnesses

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/laver/root-descent/large-cardinals-and-root-descent.md` at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: For every fixed h, LT proves D_h. A k-move witness needs a table level above a tower of twos of height k when h = 1. When h = 2 and k is at least 3, it needs a level above F_ω(k+1), the Ackermann diagonal value.
verdict: holds as written

Confidence: about 96 percent that the three bounds are correct and that the argument proves them.

## The claim as I understood it

The Laver table $A_n$ lives on $0,\ldots,2^n-1$, with 0 in the part of $2^n$. Write $Q(x)=x*x$, and let $p(r)=2^m$ be the period of row $r$. A move goes from a nonzero $x$ in $A_n$ to $r \bmod 2^m$ in $A_m$, for some $r$ in $A_n$ with $Q(r)=x$.

- $D_h$ says: for every $k$ there are $n$ and $x$ in $A_n$ with $Q^h(x)\ne0$ that allow $k$ moves in a row.
- LT says: the period of row 1 in $A_n$ is unbounded as $n$ grows.
- **Upper bound.** LT implies $D_h$ for each fixed $h$.
- **Growth, $h=1$.** If $x$ in $A_n$ has $Q(x)\ne0$ and allows $k$ moves, then $n>b_k$, where $b_0=1$ and $b_{i+1}=2^{b_i}$.
- **Growth, $h=2$.** If $Q^2(x)\ne0$ and $x$ allows $k$ moves, then $n>g(k+2)$, with Dougherty's function $g$. For $k\ge3$ this exceeds $F_\omega(k+1)$. Two moves need $n\ge257$.

The growth bounds concern the level $n$, not the number $2^n$ of elements. They are bounds on witness size. They are not a lower bound in consistency strength, and the source says so.

## Checked

I read §3 and §4 of the result line by line, the principle page `principles/root-descent.md`, the first part of `principles/lt.md` (through its equivalent descriptions), and the companion C++ file (read, not run). I read Dougherty's paper, arXiv math/9205202, in its TeX source: the definition of the hierarchy $F_n$, and §2 from Lemma 2 through the end of the proof of Theorem 1.

**The move (§3).**

- If $Q(r)=x\ne0$, then $r$ is not a multiple of $p(r)$, so the new state is nonzero. Also $r\ne0$, so the table shrinks.
- $L_r$ is well defined and injective and respects $*$, because reduction modulo $2^m$ is a homomorphism. It sends the new state to $r*r=x$ and sends 0 to 0. So $Q^h$ of the new state is nonzero exactly when $Q^h(x)$ is.
- The remark that $L_r(s)$ is another root of $x$ is correct.

**The table facts (§4).** I proved these directly, without using Hu's §3.

- $v_2(a*b)$ is the largest $j\le n$ for which the period of $a$ in $A_j$ divides $b$. So it depends only on $v_2(b)$, which gives $c(a*b)=J_a(c(b))$.
- Periods at most double from one level to the next, so $J_a$ increases strictly until it reaches $n$.
- Since $a\equiv0 \bmod 2^{c(a)}$, $J_a$ fixes positions below $c(a)$. For $a\ne0$ the period of $a$ at level $c(a)+1$ is $2^{c(a)}$, so $J_a$ moves $c(a)$.
- Left distributivity gives $J_{a*b}J_a=J_aJ_b$, and induction gives $c(Q^i(a))=J_a^i(c(a))$.
- All of this remains true when values reach the ceiling $n$.

**Upper bound.** $c(Q^i(1))=J_1^i(0)$. By LT each position $t$ has a level at which the period of row 1 exceeds $2^t$, and there $J_1(t)<n$. Values below the ceiling do not change at higher levels. So $k+h$ steps give a level at which $Q^{k+h}(1)\ne0$. From $Q^k(1)$ the roots $Q^{k-1}(1),\ldots,1$, reduced in turn, are legal because reduction respects $*$. The count is right: $k$ moves, with $Q^h$ of the start equal to $Q^{k+h}(1)\ne0$.

**The case $h=0$.** The recursion that gives $a*i=a+i$ for $a=2^{n-2}$ is correct, the case $n=2$ included. So is the maximum $n-1$.

**Overlapping segments.** The initial list has $h+1$ positions and each move puts one in front, so there are $k+h+1$ positions. Row $r$ carries its new position through the whole old list, which gives $h+2$ consecutive positions for each move. Positions below the ceiling of a smaller table are unchanged when the row index is read in the first table. The index range $0\le i<k$ is right.

**Growth, $h=1$.** The last triple is a chain of length 1 with base $z_{k-1}$. Each use of Lemma 3 takes the preceding triple as its $z$. The hypothesis $\beta_0=z_{i+2}$ holds at each stage, because the lemma returns $\alpha_0=\zeta'$. After $k-1$ uses the length is $b_{k-1}$ and the base is $z_0$. Lemma 2 then gives $b_k$ positions below $z_{k+1}$, and $z_{k+1}<n$.

**Growth, $h=2$.** With $m=k+2$, Corollary 8 needs quadruples for $0\le i\le m-3=k-1$. These are exactly the ones available. There are $z_m$ positions below $z_m$, so $n>z_m\ge g(m)$. I recomputed $g(3)=4$ and $g(4)=256$. I went through Dougherty's proof that $g(m)>F_\omega(m-1)$ for $m\ge5$, which is $k\ge3$, and found no fault.

**Transfer to finite tables.** I went through the proofs of Lemmas 2 to 6, Proposition 7 and Corollary 8 and asked what they use about embeddings. They use only four things: a row keeps the order of positions, a row fixes positions below its critical position, $a*b$ has critical position $J_a(c(b))$, and the orbit of $a*b$ is the image under $J_a$ of the orbit of $b$. Each was proved above for rows. In every duplication step the row that is applied sends the top of the copied piece to a listed position below $n$. By strict increase no copied position reaches the ceiling. So the transfer is sound.

**By script.** I wrote a separate Python program. It confirmed:

- left distributivity through $A_5$, and the identities for $c$ and $J$ on all pairs through $A_6$;
- the monotonicity facts and the formula $c(Q^i(a))=J_a^i(c(a))$ (for $i\le4$) through $A_{11}$;
- the example in $A_5$;
- the source's table of longest runs for levels 1 to 11, all three columns;
- the segment structure and the survival condition on every descent for $h=1,2,3$ through $A_{10}$, and for $h=0$ through $A_6$, and the bound $n>b_k$ on those with $h=1$;
- the upper-bound construction from $1,2,12,2032$ in $A_{11}$, for $k=1,2,3$.

The smallest levels found for $h=1$ are 3 (one move) and 5 (two moves). For $h=2$ one move first appears at level 5. These equal the bounds $b_1+1$, $b_2+1$ and $g(3)+1$, so neither bound is off by one in these cases.

## Not checked

- §1, §2 and §5 of the result. The claim does not use them.
- Hu's preprint. The result cites it for the table facts, which I proved myself, and for a second route to the upper bound through $E(k+h+1)$, which is not needed. I did not check that second route.
- The basic theory of Laver tables, taken on trust as standard: existence and uniqueness, each row increasing up to its first zero, periods that are powers of two and at most double.
- The source's computed table for levels 12 to 20.
- Dougherty and Jech, Theorem 4.4, mentioned in finding 1. I know it only from `principles/lt.md`.
- I did not open the other report on this claim. I saw that its file exists.

## Findings

Errors: none. Gaps: none. Minor points: three. None is needed for the verdict.

1. Place: §3, "Upper bound for every fixed $h$".
   Problem (minor): the theory in which LT proves $D_h$ is not named. The argument applies LT $k+h$ times. With $k$ a variable of the theory, this is an induction on an existential statement. PA, or PRA with $\Sigma_1$ induction, is enough.
   Repair: name PA. To claim PRA, cite Dougherty and Jech, Theorem 4.4, as listed in `principles/lt.md`. Its words $u_0=1$, $u_{i+1}=1*u_i$ have $c(u_i)=J_1^i(0)=c(Q^i(1))$, so their survival is exactly what is needed.
2. Place: §4, bullet for $h=2$.
   Problem (minor): the comparison with $F_\omega$ is not part of Corollary 8. It is proved after it, in the rest of the proof of Theorem 1. The restriction $k\ge3$ is also not needed: Dougherty notes $g(4)=256$ and $F_\omega(3)=61$, so $k=2$ works too.
   Repair: cite that passage, and allow $k\ge2$ if wanted.
3. Place: §4, paragraph "The finite transfer of the counting argument matters".
   Problem (minor): it names the transport of orbits but leaves the rest to the reader. The lemmas also need $b(\zeta)=\zeta$ for the shared base positions. They need the passage from "number of critical points below $\zeta_m$" to "$z_m$ itself", too. Both follow from facts already stated.
   Repair: one sentence that lists the four facts given above under "Transfer to finite tables".

## What the result depends on

- No other result in this repository.
- Published: Dougherty, *Critical points in an algebra of elementary embeddings*, Lemmas 2 to 6, Proposition 7, Corollary 8 and the estimate of $g$ that follows. Read here, as said above.
- Standard facts about Laver tables.

## What would change the verdict

A row in some Laver table that breaks one of the four facts under "Transfer to finite tables", or a misreading of the indices in Corollary 8. I tested the facts by script and the indices by hand and in the smallest cases. A $k$-move descent for $h=1$ at a level $n\le b_k$ would refute the bound. The script found none through level 10.

This job changed no status line. Whoever combines the reports does that.
