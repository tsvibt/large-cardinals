> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/filtering-and-flipping.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Simultaneous filtering and Woodin flipping

Research note · December 24, 2026

**The most promising question is about the positions where a Laver row doubles its period.** Does filtering the doubling record of a product by the record of its left factor recover the record of its right factor, up to the available length? I can prove one direction. I checked both directions through level 18. Below I reduce the problem, assuming unbounded periods, to a comparison of each row with its self-product.

I arrived at that question by extracting a rule from hugeness. For freely chosen strings I can solve the rule completely. The distinction between preserving 1s and preserving both bits changes the minimum starting width from linear to factorial. Even the factorial version has an elementary construction. On the Woodin side, a separate calculation shows exactly how far one gets by keeping the reversal of well-foundedness while discarding the measures.

These are research arguments. I make no priority claim. None gives a new consistency or soundness bound.

## 1. A finite puzzle

Choose positive integers $r,h$. Write $r$ strings of bits, one above another, with cuts

$$
0=c_0<c_1<\cdots<c_{r+h}.
$$

Number the rows and positions starting at zero. In the first $c_r$ columns, row $i$ consists of $c_i$ ones followed by zeros.

For each $t=1,\ldots,h$ and each row $i$, take the first $c_{r+t}$ columns and **keep only those where row $i$ has a 1**.

- Exactly $c_{r+t-1}$ columns must remain.
- In every row below $i$, the surviving string must equal the original first $c_{r+t-1}$ bits, in order.

How narrow can the starting block be, if we want to keep doing this?

For three rows, the following works for one round.

| Row | First four | Next six |
|---|---|---|
| 0 | 0000 | 110011 |
| 1 | 1000 | 101100 |
| 2 | 1100 | 110000 |

Filtering on row 0 keeps positions 4, 5, 8, 9. The two lower rows read 1000 and 1100. Filtering on row 1 keeps 0, 4, 6, 7. Row 2 reads 1100 again.

### Where the rule comes from

Suppose $j:V\to M$ witnesses $h$-hugeness with critical sequence $\kappa_0,\ldots,\kappa_h$ and closure under $\kappa_h$-sequences. Given finitely many partial maps on $\kappa_h$, we can find a set $X\subseteq\kappa_h$ closed under them with

$$
\operatorname{otp}(X\cap\kappa_t)=\kappa_{t-1}\quad(1\le t\le h),
\qquad X\cap\kappa_0=\delta<\kappa_0
$$

where $\delta$ exceeds any prescribed bound below $\kappa_0$. In $M$ use the pointwise image $j[\kappa_h]$. It is closed under the transported maps. Its intersection with $j(\kappa_t)$ has order type $\kappa_t$, and its intersection with $j(\kappa_0)$ is $\kappa_0$. Reflect the existence statement back. For background see [Bagaria and Lücke, *Huge reflection*, §9](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf).

Choose sets $X_i$ successively with increasing $\delta_i$. Let $e_i$ enumerate $X_i$ in increasing order. Require each later $X_j$ to be closed under both $e_i$ and its partial inverse. This gives

$$
u\in X_j\quad\Longleftrightarrow\quad e_i(u)\in X_j
\qquad(i<j,\ u<\kappa_{h-1}).
$$

Reading the bits of $X_j$ at the 1s of $X_i$ gives the original bits of $X_j$. The same operation shifts every cardinal cut down one step. Removing the common initial segment $\delta_0$ gives the normalization of row 0. The puzzle keeps these relations and discards closure under unrelated maps. Hugeness is a sufficient source of the infinite relations. This argument does not address necessity.

## 2. Exact solution for freely chosen rows

Write $d_k=c_k-c_{k-1}$. For $1\le s\le r$ and $0\le t\le h$, put

$$
E_{s,t}=\sum_{q=0}^{\min(s,t)}(-1)^q {s\choose q} d_{s+t-q}.
$$

**Theorem.** The prescribed cuts work if and only if every $E_{s,t}$ is nonnegative. For every positive number of rounds the least possible starting width is

$$
\sum_{i=0}^{r-1}i!.
$$

The first six values are 1, 2, 4, 10, 34, 154.

### Necessity

Filter on the last row and discard it. This gives a solution with one fewer row, the same number of rounds and the final cut dropped. Indeed, let $Y$ be the positions selected by the last row. In an earlier row $i$ the surviving 1s in a prefix are exactly the images under its enumeration $e_i$ of the members of $Y$ in the preceding prefix. This follows from preservation of both bits in the last row. The order and the bits in every intermediate row are therefore correct. The initial prefix shrinks to the leading 1s of the last row.

Repeat until $s$ rows remain. Block 0 is the initial prefix of length $c_s$, and block $t>0$ runs from $c_{s+t-1}$ up to $c_{s+t}$. Then $E_{s,t}$ counts the entirely zero columns in block $t$.

To see this, count the common 1s of $q$ rows $i_1<\cdots<i_q$ before $c_{s+t}$. Filtering successively on the smallest remaining row gives $c_{s+t-q}$ if $q\le t$. If $q>t$, we reach the initial prefix with nested rows, giving $c_{i_{t+1}}$. Inclusion-exclusion gives the cumulative number of empty columns as

$$
\sum_{q=0}^{\min(s,t)}(-1)^q {s\choose q}c_{s+t-q}
+(-1)^{t+1}{s-1\choose t}c_{s-1}.
$$

The optional rows after $i_{t+1}$ cancel unless $i_{t+1}=s-1$. Take out-of-range binomial coefficients as zero. Subtract the formula for $t-1$ and use Pascal's identity to obtain $E_{s,t}$. For $t=0$ the count is directly $d_s$.

### Sufficiency, including the order of the bits

For a list $L=(L_0,\ldots,L_h)$ let $\Delta L=(L_0,L_1-L_0,\ldots,L_h-L_{h-1})$. If $\Delta^p L$ is entrywise nonnegative, so are the lower differences by summation.

Under this assumption construct an auxiliary array $P(p,L)$ of $p$ rows with block lengths $L_t$. Block 0 is all zero. Filtering any later block on any row must give the length of the preceding block and reproduce its lower rows. For zero rows or just one block the construction is immediate. Otherwise split each block using the bottom row.

- In block $t>0$, write $L_{t-1}$ ones followed by $L_t-L_{t-1}$ zeros. In block 0 write only zeros.
- Over the runs of ones, put the successive blocks of $P(p-1,(L_0,\ldots,L_{h-1}))$.
- Over the runs of zeros, put the successive blocks of $P(p-1,\Delta L)$.

Filtering on a higher row reproduces the preceding block in two pieces. The first run of ones contributes nothing on the first filtering step because the array above it starts with zeros. Filtering on the bottom row gives the required length.

For the main array use induction on $r$. For one row start with zeros and in each new block put as many leading ones as the length of the previous block. For $r>1$, take the solution for $r-1$ rows with the last gap dropped. Put a bottom row of ones under the entire smaller array. Set $L=(d_r,\ldots,d_{r+h})$. After each block insert the corresponding block of $P(r-1,\Delta L)$ over a bottom row of zeros. This is allowed because $\Delta^r L$ is the list of $E_{r,t}$.

The first block now has length $c_{r-1}+d_r$. Each later block has length $d_{r+t-1}+(d_{r+t}-d_{r+t-1})$. The bottom row selects the smaller solution. For each higher row, the smaller solution and the inserted blocks reproduce the two pieces in order, including the bottom bits. In the first round the smaller solution already includes its initial prefix, and the inserted initial block contributes no selected positions.

### Size and the effect of removing inverse closure

The inequalities at $t=1$ give $d_{s+1}\ge s d_s$. Taking $d_k=(k-1)!$ attains these bounds and passes every other test. For $t\ge1$ the successive absolute terms in the alternating sum have ratio

$$
\frac{s-q}{(q+1)(s+t-q-1)}\le 1
$$

whenever a next term exists. The whole existence proof uses elementary finite recursion with explicit bounds and can be carried out in PA.

**Weaken the rule.** Still demand the right length, but only require that a 1 in the original lower row gives a 1 in the filtered string. Extra 1s may now appear. For $r\ge2$ the exact minimum becomes $2(r-1)$.

Indeed, row 0 must carry the first $c_{r-1}$ ones of the last row into the first new block. The last row has just $c_r-c_{r-1}$ new ones there. Thus $c_r\ge2c_{r-1}\ge2(r-1)$. To attain the bound take $c_i=i$ for $i<r$, and $c_r=m=2(r-1)$. Give every subsequent block length $m$. In the first new block give row $i$ exactly $m-i$ leading ones. In all further blocks write only ones. For $i\le u<m$ the selected position is $m+u-i$. If $u<j$ for a lower row $j$, then $u-i<m-j$, as needed. Smaller positions stay fixed, and those from $m$ onward move forward by $m$.

### A fixed ordering can still obstruct extension

Consider a single fresh block which must filter to a specified earlier block, without the special initial prefix. Write a column as a number with row 0 as its low bit. The block $(0,8,12,4)$ has no successor of any length. Rows 0 and 1 must select disjoint columns because the old row 1 is zero. Each needs two hits on row 2, with row 3 reading 10 on those hits. These exhaust all four hits of row 2, but two copies of 10 cannot be interleaved to start with 0 as required by 0110. Reorder the old columns to $(8,0,12,4)$ and a successor is $(9,1,13,5,10,2,14,6)$. The theorem allows us to choose the ordering when constructing the whole solution.

## 3. When the strings are generated by Laver tables

In the classical table $A_N$ use residues $0,\ldots,2^N-1$, with 0 standing for the final element. Row 0 is the identity, $a*0=0$, $a*1=a+1$ modulo $2^N$, and $a*(b+1)=(a*b)*(a+1)$. Write $S_a$ for the set of levels $i<N$ at which the period of row $a$ doubles from $A_i$ to $A_{i+1}$, reducing indices at each level. The starting table $A_0$ is trivial.

**Conjecture F.** Keep only the positions in $S_a$ in the bit string for $S_{a*b}$. What remains is exactly the first $|S_a|$ bits of the string for $S_b$.

For example, in $A_6$, row 1 has record 011010 and row $1*1=2$ has record 101010. Reading the latter at positions 1, 2, 4 gives 011, the beginning of the former.

### Proof of one inclusion

Let $f_a(i)$ be the position of the $i$th 1, counting from zero, with value $N$ for a missing position. Extend by $f_a(N)=N$. Then

$$
f_a(i)=v_2(a*2^i),\qquad v_2(0)=N
$$

for $i<N$. Indeed, $a*x$ vanishes modulo $2^m$ exactly when the row period there divides $x$. That period is the power of two whose exponent counts the jumps below $m$. Thus $v_2(a*x)=f_a(v_2(x))$. For the underlying table facts see [Hu, §3](https://hexagonmath.org/pdf/2612.03816v1) and [Dougherty and Jech](https://arxiv.org/pdf/math/9209202).

Left distributivity now gives

$$
f_{a*b}\circ f_a=f_a\circ f_b.
$$

It follows that $f_a[S_b]\setminus\{N\}\subseteq S_a\cap S_{a*b}$. Conjecture F asserts equality. Equivalently, for every $x$ with $f_{a*b}(x)<N$,

$$
f_{a*b}(x)\in S_a\quad\Longleftrightarrow\quad x\in S_a.
$$

For the reverse implication from equality of the sets to this last test, use injectivity of $f_{a*b}$ at visible outputs. If $f_{a*b}(x)=f_a(f_b(u))$, the composition law gives $x=f_a(u)$. This is precisely the two-way closure from the huge construction, now with the earlier enumeration supplied by a product and the later row supplied by its left factor.

### It suffices under LT to look at self-products

Let LT be unboundedness of the period of row 1 across the tables. Consider the following self-product test D for all $a,N$ and $x$ with $f_a(x)<N$.

$$
f_{a*a}(x)=f_a(x)\quad\Longleftrightarrow\quad x\in S_a.
$$

**Proposition.** F implies D without assumptions. Assuming LT, D implies F.

For the first direction, if $x\in S_a$ then equality follows by the composition law. Conversely a common value belongs to $S_a\cap S_{a*a}$, so F and injectivity of $f_a$ give $x\in S_a$.

For the other direction, work first with fixed terms in the generator 1. Under LT the action of 1 is total in the limit, since every jump is eventually seen and then stays fixed. If $f_a,f_b$ are total, then $f_{a*b}$ is total since the composition law gives it finite values on the unbounded range of $f_a$. All these limiting actions are strictly increasing. D passes to the limit.

Write $d=a*b$. The crucial identity is $a*d=(a*a)*d$, by left distributivity. Thus

$$
f_a(f_d(x))=f_{a*d}(f_a(x)),\qquad
f_{a*a}(f_d(x))=f_{a*d}(f_{a*a}(x)).
$$

The two left sides agree precisely when the two inner arguments on the right agree. By D this says $f_d(x)$ lies in the range of $f_a$ precisely when $x$ does. This proves F in the limit. Every pair of finite indices has term representatives, by repeated right multiplication by 1. The range below $N$ agrees with the visible finite range by projection, so F follows at every finite level.

**Where the hypothesis matters.** In a single table the common outer function can send both arguments to the end marker, where cancellation fails. The limiting argument removes that obstruction. An unconditional proof of D alone would still leave that issue for this proof of F.

### How the simultaneous arrays arise

Assume LT and F. In the limiting actions put $c_0=0$, $c_{i+1}=f_1(c_i)$, $e_0=1$, $e_{j+1}=e_j*e_j$. The cuts are strictly increasing. Row $e_j$ fixes positions below $c_j$ and sends every $c_\ell$ with $\ell\ge j$ to $c_{\ell+1}$. This follows by induction from the composition identity and the fact that the first moved position of a row $a$ is $v_2(a)$, as seen by reduction modulo powers of two.

Start the list with $e_0$. On adding $e_j$, replace every existing $p$ by $e_j*p$ and append $e_j$. When the list reaches length $r$, row $p_i$ first moves $c_i$, sends it to $c_r$, and sends $c_\ell$ to $c_{\ell+1}$ for $\ell\ge r$. Indeed $e_j$ fixes $c_i$ for $i<j$ and moves the previous shared target $c_j$ to $c_{j+1}$. The same composition identity transports the tail. Each earlier $p_i$ is of the form $p_j*b$ for every later $p_j$, since the relation survives left multiplication by distributivity.

The jump strings of these rows through $c_{r+h}$ therefore solve the puzzle. F gives two-way closure. The images of the cuts give the required counts. Arbitrarily long visible orbits of 0 under row 1 already imply LT, because $f_1(c_k)<N$ requires more than $c_k$ jumps. This explains why merely insisting on those prescribed orbits would recycle LT.

**What remains worth investigating.** D is a statement about two rows of the same finite table. It asks whether all the omitted positions can be detected by disagreement with the self-product. In the experiments the stronger inequality $f_{a*a}(x)<f_a(x)$ holds at every omitted position with visible $f_a(x)$. [Dougherty and Jech, Lemma 6.4](https://arxiv.org/pdf/math/9209202#page=22) prove a related strict inequality for a special family of arguments in embedding algebras. I have no proof that those arguments exhaust the gaps. I would study this special family before making the finite puzzle more complicated.

D and F are universal finite checks. Even a proof of both would leave the key question of finding a growth or nonstabilization assertion with independent strength. [Hu's equivalence](https://hexagonmath.org/pdf/2612.03816v1) concerns LT and uniform arithmetic $\Sigma_1$ reflection for the theory with each standard finite degree of hugeness. No such equivalence for D, F or the free arrays is asserted here.

## 4. Woodin flipping and the cost of discarding the measures

[Steel, Lemma 2.1](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf#page=4) starts with a Woodin cardinal $\delta$, a family of fewer than $\delta$ many $\delta^+$-complete measures, and $\gamma<\delta$. A map reading a tower one prefix at a time reverses well-foundedness, even on new towers after forcing of size below $\gamma$. The outputs are themselves coherent towers of $\gamma$-complete measures on a possibly different support.

Take a uniform $\delta^+$-complete ultrafilter on a cardinal as extra input, for instance from a measurable above $\delta$. For a linear order on the natural numbers, use the finite products in which the ultrafilter quantifiers follow the order of the coordinates, earliest outermost. Projections agree. If the order is ill-founded, the measure-one requirements that ordinal values strictly increase in that order cannot all hold. If it is well-ordered, assign values in that order. At each step intersect the countably many large sets of choices preserving the remaining requirements' measure one. This realizes any countable list of measure-one constraints. Thus on these inputs the tower test is exactly the well-order test. This observation does require the extra ultrafilter.

### A sharp test of the weakening

Replace the output by a well-order attached to each finite input order on the first $n$ natural numbers, with coherent order embeddings along extensions of the input prefix. Require the direct limit to be ill-founded exactly when the input on the natural numbers is well-ordered. Require this also for new inputs after any forcing of size below an uncountable regular cardinal $\gamma$. Define the width to be the cardinality of the disjoint union of all the stage orders in the ground universe.

**Proposition.** ZFC proves that the least possible width is exactly $\gamma$.

**Upper bound.** For a prefix of length $n$ take the tree of all embeddings of its first $k$ elements into the ordinal $\gamma$, for $0\le k\le n$, coded by their values in chronological order. Order the nodes by the Kleene–Brouwer order, extensions before their prefixes and first differences in increasing order. Each finite-height tree gives a well-order. The transition maps are inclusions. The union order is ill-founded precisely when there is an infinite branch. Indeed, a descending sequence in the absence of a branch would give successively stabilized coordinates, producing a branch. A branch embeds the whole input into $\gamma$. Forcing of size below $\gamma$ leaves $\gamma$ uncountable, so this works for every countable well-order in each required extension. The width is $\gamma$.

**Lower bound.** If the width were smaller, a forcing of size below $\gamma$ could make all the stage data countable, using finite partial maps from the natural numbers onto the disjoint union. In that extension, ill-foundedness of the limit is analytic in the input. A real can list witnesses in finite stages and comparisons in common later stages forming an infinite descent. This would make the well-orders analytic, contrary to the classical boundedness theorem for analytic sets of well-orders. For background on this obstruction see [Iannella et al., §2](https://iris.unito.it/bitstream/2318/2033130/2/Iannella-Motto%20Ros-Marcone-Weinstein_Convex%20embeddability%20and%20knot%20theory%20%28author%20version%29.pdf).

This calculation rules out any version with literally finite output orders at every prefix and exact reversal on all infinite inputs. It also shows that enlarging the orders enough to obtain robust reversal has an elementary set-theoretic explanation.

### What the measures add

For well-ordered input, a genuine flip has to produce an ill-founded tower. If every output measure were principal, projection would make their chosen tuples agree, giving an infinite simultaneous realization. Thus some output measure must be nonprincipal. For uncountable $\gamma$, a nonprincipal $\gamma$-complete ultrafilter already implies a measurable cardinal at least $\gamma$. Take a partition into null sets of least cardinality $\lambda$. Completeness gives $\lambda\ge\gamma$, and pushing the ultrafilter onto the parts gives a nonprincipal $\lambda$-complete ultrafilter by minimality. This observation does not improve the hypothesis on our product inputs.

A separate obstruction concerns symmetry. If arbitrary chronological subsequences induced compatible embeddings of the output limits, take an ill-founded input containing an infinite well-ordered subsequence, for example the sum of $\omega$ and its reverse. Reversal would embed an ill-founded limit into a well-order. Steel's prefix condition avoids that demand.

**Decision.** Pause the search for a flip on permutations alone. A more faithful finite question would retain how a family of choices can be large on each prefix, agree under projection, and still resist simultaneous realization. Exact finite ultrafilters collapse to single choices, so a useful finite observable would have to detect some part of that interaction before exact ultrafilter closure is imposed. I do not yet have a candidate of projective determinacy strength.

## 5. Reproduction and limits

Run **python3 check-filtering.py** with Python 3.10 or later. The optional integer argument sets the largest table exponent. The default is 18. Leave assertions enabled.

- The checker exhausts 336 small first-extension cases and verifies the order obstruction. It checks the factorial constructions and 469 other arrays including their successive last-row restrictions.
- It checks F on every ordered pair through $A_9$. For each larger $A_N$ take $b$ modulo the period $2^k$ of $a$. This determines $a*b$ and the first $k$ bits of the record of $b$ by projection. There were 8,303,421 such cases at $N=18$ alone.
- It also checks D and the stronger inequality at visible positions. These computations are finite evidence. The construction and the conditional reduction above have separate mathematical arguments.
