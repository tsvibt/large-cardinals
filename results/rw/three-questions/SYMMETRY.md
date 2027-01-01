> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-three-colors, commit 640fcc1b1ecb, path jobs/2026-12-27-rw-three-colors/SYMMETRY.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Even symmetric questions suffice

27 December 2026 · [Three questions](QUESTIONS.md) · [Matrix checkpoint](MATRIX.md) · [Feedback reduction](UNIFORM.md#from-one-coloring-back-to-feedback)

**Claim.** Require that rearranging the rows of the matrix never changes an answer. This restriction of the three-question game is still equivalent over PA to diagonal RW. The same holds for one Boolean function counting ignored rows and for the four-color matrix game. The proof below is a paper reduction.

Only the answers are symmetric. Play still proceeds one row at a time in a definite order. Asking whether the last column has a majority of ones is allowed. Asking for its top bit is excluded.

The trick is to let rows acquire their own labels. On one side we can label them ourselves. On the other, each row must repeat a bit of its predecessor, and must declare its label before its own bit is revealed. Guessing a future predecessor's bit is unsafe.

## One symmetric Boolean function

For RW parameter $k\ge1$ take $L=10(k+1)^2+1$ rows and plays. Put $D=\lceil\log_2(L-1)\rceil$, $A=D+2$, and write $N=2n$ for the width supplied. Use $I_t$ for the number of ignored rows after fixing $t$ columns. All sums below are XOR. For $N=2$ use parity of the final column. Neither side wins. Assume $N\ge4$.

If there is no **unique** row starting with 1, use parity of the final column. This gives $I_t=0$ before $N$. Otherwise write $s$ for that unique row. It contributes just $s_2$ to the XOR. Let $a$ count the other rows with second bit 1.

* If $a=1$, let $u$ be that one row. Set $\tau=3$.
* If $a=L-2$, let $u$ be the one nonspecial row with second bit zero. Let $b\ge2$ be the first index with $u_{2b}=1$, default $n$. Set $\tau=\min(2b+1,N-1)$.

In either case take
$$s_2\oplus u_{\tau}\oplus\bigoplus_{v\ne s,u} v_{\tau+1},$$
counting row occurrences. For $t\ge2$ the ignored count is 1 before $\tau$, 2 at $\tau$, and $L$ thereafter. The odd bit at $\tau$ does not enter the choice of $\tau$, and flipping the other rows' indicated bits does not change it either. If $\tau$ has been reached it is known. Thus any odd column from 3 through $N-1$ can be excluded by one such play. Every even column has odd count.

The default function is $s_2$ plus the final bits of all other rows. Use it for all remaining cases except the valid ordinary case below. Its count after column 1 is 1 until the end, when it is $L$. At column 1 all rows are essential in the unique-$s$ case too. The bit $s_2$ is free, and to see any other row matter we can complete the second bits with $a=2$ and use the default.

## The ordinary case

Require $a=0$. Bits $4,6,\ldots,2D+2$ give each nonspecial row a label. Require these to be a permutation of $1,\ldots,L-1$, using an agreed binary coding. Row $j$ has a bit $w_j$ at column $2A-1$. Its bit at $2A$ must be $w_{j-1}$ for $j>1$. Require also $m=n-A-1>k$. Any failure uses the default function. For a width too short even to read the labels the default also applies.

Index the suffix after $2A$ by its own odd and even tracks. Use the first $k+5$ labels for the feedback test, and two other labels as switches $z_1,z_2$. The target ignored count is $C_t=1$ for $2\le t\le 2A+1$. At later $t<N$ let $j=\lfloor t/2\rfloor-A$. Thus $1\le j\le m$. For an arbitrary causal RW board $F$ on words of length $m$ use the following decoding on the suffixes.

| Label | Data |
|---|---|
| 1 | First $m$ even bits give the start. |
| 2 | First odd bit gives claim A or B. |
| 3 | For A read $x_i,y_i$ at $2i-1,2i$. For B read them at $2i,2i+1$. |
| $4$ through $k+3$ | Whole words of alternating owners from A, using the first $m$ bits of their track. |
| $k+4$ | B provides $b$ by the number of leading zeros on its track. |
| $k+5$ | A chooses early or late with the first bit of its track. |

From label 4 on the claimed side owns the odd track. If the result of $F$ is $r$, put
$$E_j=[j\le b],\qquad H_j=[\,\exists i\ (b<i+1\le j\ \land\ r_i=1)\,].$$
Use $C_t=4-h$ for the following $h$.

| Claim | Early | Late |
|---|---|---|
| A | $2+E_j$ | $2-H_j$ |
| B | $1+E_j$ | $3-H_j$ |

The resulting $C_t$ is nondecreasing from 1 to at most 3 and determined by the visible columns. Causality suffices because hits at $i$ are only read at $j\ge i+1$. In particular the final bit of no row is needed. For switch $\ell=1,2$ let $c_\ell$ be the first $t\ge2$ with $t<N$ and $C_t\ge1+\ell$, using $N$ if absent. In the default XOR replace each switch's final bit by its bit at $c_\ell$.

This defines the symmetric Boolean function. Its ordinary count before $N$ is exactly $C_t$ for $t\ge2$. Before $2A$ there is always an invalid completion since the last response can still be chosen incorrectly. After validation, every nonswitch data row matters by its last bit. A switch matters precisely until its chosen bit is fixed. The choice is independent of its suffix and is already determined once reached. At $N$ the count is $L$.

## Why labels cannot be abused

Suppose the winning strategy plays Even. As its opponent choose first bits so that just the first row is special. Every completion must be ordinary and valid, since all other cases have odd count at every even column. This holds even for provisional visits. Labels have to be given in chronological order. At the first deviation, say after labels $1,\ldots,i-1$, a smaller label repeats. A larger label $j$ has already specified its response by the end of the row. When label $j-1$ appears, its identity is known before its odd bit $w_{j-1}$. Choose this bit opposite the earlier response. An omitted label is already a failure. This contradiction proves the assertion.

Follow the special row and label 1 identically on two paths. Make opposite claims on label 2. The suffixes of label 3 allow us to play the two complementary bit strategies against each other, just as in [the ordinary proof](UNIFORM.md#why-the-global-choice-must-be-odd). On the A path Even gives $y_i$ after $x_i$. On the B path fix the initial unused odd bit so Even gives $x_i$ before $y_i$. Read both strategies by provisional visits. At each later relevant label, visit the path where the needed track is even, observe it, then copy it on the other path's free odd track. Fix any unused odd header bits consistently. This costs at most $2k+10$ plays. The starts, decoded plays, markers and tests coincide. The two counts have opposite parity at every ordinary scale. The other even columns have odd count. This rules out Even.

Suppose then that the strategy plays Odd. Every completed play must have a unique special row, since otherwise the count is zero at every odd column. At the start of every row the first bit is already fixed by the published strategy. If special, complete the row canonically and skip it. Otherwise use the free even bits to give the next label in order and copy the required preceding bit. This means the special row can occur at a variable place with no effect on the simulation. Repeating a logical prefix with the same chosen representatives repeats its physical prefix by induction, including any skipped row. After a fixed header the suffix strategy is a full Odd strategy.

## Recovering feedback

Column 1 always fails. Exclude the odd columns $3,5,\ldots,2A+1$ that are present by the exceptional plays. Then exclude suffix scales $1,\ldots,k+1$ the same way, targeting $2(A+j)+1$. If $m\le k+1$ this removes all candidates. Otherwise surviving odd columns correspond exactly to scales $j\ge k+2$ subject to any further losses. Each additional scale can be removed in one exceptional play, and all ordinary plays use $a=0$.

Here is the remainder of [the feedback simulation](UNIFORM.md#simulating-feedback-online). At current cut $p$ maintain $p+1\le j$ on every surviving scale, starting at $p=k$. A new start is entered on label 1. Observe its forced claim and the bit strategy on label 3 in one provisional play. Store representatives. On a play or replay return to the chosen boundary and use the alternating ownership of the later tracks to simulate the moves. For a new B result keep B's marker and play both tests. Odd counts force $b<j$ and no hit with $b<i+1\le j$. For a new A result keep the prefix before the marker.

To advance, exclude $j=p+1$. At each older A result choose $b=p+1$ on a return visit. Early is false at every surviving $j$, forcing late and a first hit $i>p$ with $i+1\le j$. Set the new cut to the maximum of $p+1$, the recorded first hits and any newborn B bound. Its successor is at most each surviving $j$. Every older A result hits the required interval, and every older B result misses it by its recorded bound. Surviving scales are nonempty throughout since any history extends to a win.

The total cost including exclusions is at most
$$ A+(k+1)+(k+1)+k+k+k+\binom{k}{2}<L.$$
Thus a winning strategy yields RW at horizon $m>k$, uniformly in the board. This proves the reversal.

## Back to three questions and four colors

On the constructed Boolean functions the only possible counts are $0,1,2,3,L$. Thus $q_t=\min(3,I_t)$ has the right parity even at the endpoint. It is symmetric, nondecreasing and ends at 3.

Read columns modulo rearrangements of rows. A node is a multiset of row prefixes, with a unique parent by truncation. If the distinct prefixes have multiplicities $m_1,\ldots,m_e$, the number of children is $\prod_i(m_i+1)\ge L+1$. Each child can be reached from every representative of the parent. Therefore the labeling proof in [Three questions](QUESTIONS.md#why-the-reformulation-is-exact) works on this tree and gives three symmetric questions. The cyclic palette proof works too, giving a symmetric four-coloring realizing $4-q_t$. This proves both reversals for successive plays with published strategies.

For the pile game we cannot assume that padding by distinguished rows preserves symmetry. Instead use the same $L$ and extract $L-5$ plays directly without padding. This costs at most $(L-5)(L+1)\le L^2-4L$ removals, leaving the reserve in [the checkpoint](MATRIX.md#1-recovering-the-offers-from-the-score). The displayed simulation budgets fit even in $L-5$. All upper bounds follow immediately by restriction of the corresponding unrestricted games.

**Decision.** Row symmetry can be imposed for free as far as the diagonal equivalences over PA are concerned. This closes the symmetry question in the checkpoint. It leaves open the version in which *play itself* forgets row order. The proof uses order to remember earlier commitments.
