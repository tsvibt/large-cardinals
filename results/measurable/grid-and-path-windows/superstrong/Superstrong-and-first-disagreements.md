> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-grid-and-path-windows, commit c7341864933b, path jobs/2026-12-28-measurable-grid/superstrong/Superstrong-and-first-disagreements.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped, mention of one project criterion restated. Not peer reviewed.

# Superstrongness, binary tables and first disagreements

28 December 2026 · Paper arguments for review

**Results.** An infinite algebraic extension problem moves from measurable to superstrong when just one binary array must realize every bounded pattern. A natural finite experiment based on that array has an exact solution. The longest cycle grows by one per enlargement after two steps, but the common eventual period can stay unchanged for arbitrarily many steps. Neither finite question supplies a new independence result.

## 1. The infinite benchmark

Take an uncountable inaccessible cardinal $\kappa$. On all binary operations $\kappa^2\to\kappa$ use substitution $f[g,h](x,y)=f(g(x,y),h(x,y))$. Extend every operation to a longer ordinal $\lambda$ of uncountable cofinality, keeping its old entries. Require preservation of substitution, both projections and minimum. All extensions use the same $\lambda$.

1. Such extensions exist iff $\kappa$ is measurable.
2. They exist with one extended binary-valued table realizing every binary word of length $\alpha<\lambda$ as the first $\alpha$ entries of some row iff $\kappa$ is superstrong.

The characterization concerns existence at $\kappa$, not all target ordinals. The distinctive clause requires shattering every proper initial segment of the output order. The full substitution algebra belongs only in this infinite benchmark. Its finite analogues are poor candidates by the project's criterion on fragments of models.

### Forward

Use $j:V\to M$ with critical point $\kappa$. For a measurable use a normal ultrapower and set $\lambda=j(\kappa)$. Its cofinality is uncountable by closure under countable sequences. The maps $j(f)$ work.

For a superstrong take $V_{j(\kappa)}\subseteq M$. In $\kappa$ choose a binary-valued table $D$ listing all shorter words as row prefixes. There are only $\kappa$ many such words. Put
$$
\lambda=\sup_{f:\kappa\to\kappa}j(f)(\kappa).
$$
This exceeds $\kappa$ and has cofinality at least $\kappa$ since every family of fewer than $\kappa$ functions is strictly dominated pointwise by one function. It is closed under every $j(g)$ of binary arity. Indeed a bound for both arguments can be chosen as $j(f)(\kappa)$, and in the source the outputs of $g$ on the square below $f(\xi)$ have a strict bound below $\kappa$ at each $\xi$. Restriction to $\lambda$ therefore respects substitution. For $\alpha<\lambda$ choose such a bound above $\alpha$. In the source there is also a bound on the row numbers needed for *all* words of length at most $f(\xi)$ by inaccessibility. Transfer that bound. Every binary word of length $\alpha$ belongs to $M$, so the restricted image of $D$ realizes all the required words.

### Converse

Write bars for the extension. Constants remain constant by the two equal substitutions into both arguments of a constant. Unary functions are available by ignoring the second input. A fixed bijective pairing of $\kappa^2$ with $\kappa$ and its two decoders retain their inverse identities. Every finite tuple in $\lambda$ thus has a joint code. All finite-variable term identities transfer by first encoding the variables with one argument and its decoders.

The equality detector $e(x,y)=[x=y]$ remains exact. Its values lie in $\{0,1\}$ by minimum and its diagonal is 1. For $s(b,x,y)$ choosing $x$ at 1 and $y$ at 0, the identity $s(e(x,y),x,y)=y$ forces equality at 1. Order comparisons follow from minimum and equality. Boolean operations on truth values are unchanged. More generally every first-order formula in old operations agrees with its extended truth indicator. For the existential step use the two transferred identities saying the constituent indicator is bounded by the existential indicator and that a chosen Skolem function attains that upper bound. Arbitrary finite arities here can be represented by unary operations on pair codes.

Evaluate extended characteristic functions at the new point $\kappa$. This gives an ultrafilter on $\kappa$ containing no singleton. For any partition into $\mu<\kappa$ cells its cell-index function still takes values below $\mu$, hence some cell is selected. This proves measurability.

Now assume the extra table. Every countable sequence $a_n$ of points in $\lambda$ can be decoded from a **single** point by extended unary functions. Let $p$ be the pairing. The ordinals $\bar p(n,a_n)$ are bounded by some $\delta<\lambda$. Choose a row whose prefix through that bound has ones precisely at those positions. For each $n$ decode the $y$ with least pairing value $\bar p(n,y)$ at a one of that row. This is first-order from the operations with a default if absent, so the old unary decoders work. Uncontrolled bits beyond the prefix do not affect the minimum.

For detail on well-foundedness, for each $a<\lambda$ take $U_a$ by evaluation of extended indicators at $a$. Each is $\kappa$-complete by the partition argument. Form the directed limit of the ultrapowers by these ultrafilters. If $a=\bar f(b)$, the transition sends $[g]_{U_a}$ to $[g\circ f]_{U_b}$, by the indicator identities. Two such $f$ give the same map by exact equality detection. Pairing gives directedness. The countable decoding just proved moves any alleged infinite descending membership chain into one ultrapower, which is impossible. The limit is set-like, since all predecessors of a fixed class have representatives in the at most $|\lambda|$ common upper stages among the set-sized predecessors there. Collapse to obtain $j:V\to M$.

The ordinals below $j(\kappa)$ are exactly the values $\bar f(a)$ for unary $f:\kappa\to\kappa$, with precisely their true order by the comparison identities. All points occur via the identity. Constants fix each old ordinal, so the critical point is $\kappa$ and $j(\kappa)=\lambda$. The binary table in $M$ is exactly $\bar D$ by joint coding. Consequently all bounded subsets of $\lambda$ are in $M$ by taking the relevant row prefixes. Since $\lambda$ is inaccessible in $M$, induction gives $V_\lambda\subset M$. At a successor step enumerate the preceding rank in $M$ by an ordinal below $\lambda$ and use its subsets. This proves superstrongness.

**Prior work.** [Forti's functional extensions](https://arxiv.org/abs/1101.0548) already yield limit ultrapowers by algebraic identities. [Wilson's relation algebras, §2](https://arxiv.org/abs/1907.00284) recover embeddings via coherence, bounded projections and well-foundedness. [This earlier discussion of superstrong targets](https://math.stackexchange.com/questions/2626937/target-of-a-superstrong-embedding) uses the supremum above. The new point to check is whether the specific single-table test has been isolated before. No priority claim is intended.

## 2. A finite algebra extracted from the special table

Take $m\ge1$ distinct binary words $w_0,\ldots,w_{m-1}$ of length $m$, with coordinates numbered from zero. Multiply the indices by first difference,
$$
x*y=\min\{i:w_x(i)\ne w_y(i)\}\quad (x\ne y),\qquad x*x=x.
$$
An **enlargement** extends the old words on the right without changing their earlier bits and adds rows so that every $m$-bit prefix occurs. In a **minimal** enlargement there are exactly $2^m$ rows. This always exists. Write the missing words in any order and pad with zeros.

Can we enlarge arbitrarily many times while preserving the common eventual period of all the left translations? Can we even preserve the largest individual cycle length?

The law is natural for §1. Take distinct source rows listing the bounded subsets of $\kappa$ via their characteristic functions. The extended table retains their distinctness and shatters the whole old order. First difference is computed by the transferred first-order definition. Consequently all identities of this derived multiplication transfer even when the new arguments include the added rows. This motivates asking which behavior can survive in finite sizes.

### Two exact statistics

Let $R(A)$ be the greatest number of distinct points in a path
$$
y_0\longmapsto y_1\longmapsto\cdots\longmapsto y_{r-1}=a
$$
under $L_a(y)=a*y$, ending at the pivot itself. Count the pivot. Let $C(A)$ be the largest length of any cycle of any $L_a$. For consecutive minimal enlargements $A,B,D$,
$$
\boxed{R(B)=R(A)+1,\qquad C(B)\le R(A),\qquad C(D)=R(B).}
$$

**Path growth.** A longest path ending at $a$ with at least two points has no earlier preimage of its first point under $L_a$ anywhere in $A$. A preimage in the path would prevent it from ending at a fixed point, and one outside would extend it. Shattering gives a word first differing from $w_a$ at exactly that first index, hence a new preimage. For $m>1$ a path with two points exists. At the first coordinate $i$ splitting the whole array, some row is opposite row $i$, giving a path into $i$. At $m=1$ the first enlargement has a path of length two by the same split argument. For the other inequality every off-diagonal product of a minimal enlargement belongs to the old array. All but possibly the first point of a path of length at least two therefore form a path in the old array with its old pivot. Moreover the grown path begins with its largest point, since the new preimage is above every old index.

**Changing the pivot.** Take a cycle of length $r>1$ under $L_x$ in $B$ and write its largest element first, $y_0,\ldots,y_{r-1}$. None is $x$, since $x$ is fixed. All are old indices by minimality. Now $a=y_{r-1}$ agrees with $x$ below $y_0$. For $i<r-1$, the first difference of $x$ with $y_i$ is $y_{i+1}<y_0$, so replacing $x$ by $a$ preserves those arrows. The cycle becomes a path of $r$ points ending at $a$ in $A$.

Conversely take any such path starting at its largest point. In the next enlargement choose $x$ first differing from $a$ at $y_0$. This preserves every earlier arrow and closes the path by $a\mapsto y_0$. For $r>1$ the chosen $x$ is distinct from all path vertices because those other than $a$ differ from $a$ earlier. In particular the grown maximal path in $B$ closes in $D$. These two arguments prove all three formulas. More precisely, $C(B)$ is the maximum number of points in any pivot path of $A$ that begins at its largest point, allowing also singleton paths.

Thus along successive minimal enlargements $A_i$,
$$
C(A_i)=R(A_0)+i-1\qquad(i\ge2).
$$
For a quick example start with just the zero row and at each step list all words in increasing binary value, low bit first. At sizes $1,2,4,16$ the largest cycle lengths are $1,1,2,3$.

### The period question has a different answer

Write $P(A)$ for the least common multiple of all cycle lengths, equivalently the least positive $p$ with $L_x^{t+p}=L_x^t$ simultaneously for every $x$ and all sufficiently large $t$.

**For every $k$, some finite array admits $k$ successive minimal enlargements preserving $P$.** Choose $m\ge8$ so none of $m+1,\ldots,m+k+1$ is a prime power. For instance use the Chinese remainder theorem to make each divisible by two distinct primes with no prime used twice. Then
$$
\operatorname{lcm}(1,\ldots,m)=\operatorname{lcm}(1,\ldots,m+k+1).
$$

Use $m$ low indices as tags. Add disjoint blocks of size $r+1$ for $2\le r\le m$. Give each whole block and each individual low index a distinct prefix of length $m$, possible since $2^m\ge2m-1$. All remaining bits start zero. In the block for $r$ put a pivot $a$ and $r$ points $y_i$. For each $i$ give row $y_i$ a single additional 1 at coordinate $y_{i+1\bmod r}$. Thus $L_a$ has the required cycle. Different groups multiply into the low indices. Within a block every off-diagonal product belongs to that block. A path ending at a high pivot cannot have left its block. A path ending at a low pivot has at most one non-low point. Thus $R(A_0)\le m+1$. All cycles have length at most $m+1$ by the same block structure. The formulas give the bound $m+k+1$ throughout the next $k$ steps, while all original cycles persist. Hence $P$ stays fixed. The argument is elementary and can be carried out in PA.

**A fixed starting array behaves differently.** Its largest cycle tends to infinity, so the common period is unbounded. Even for nonminimal enlargements, at each step a current longest path can be grown by one point, and that grown path can be closed at the next step. Thus the unbounded conclusion is robust.

**Finite check.** The accompanying script is `First-disagreements-check.py`. Normalizing the first word to zero by flipping columns leaves the operation unchanged. At sizes $1,2,3,4$, respectively $1,1,8,534$ of the $1,3,42,2730$ normalized ordered arrays retained their common period after one canonical minimal enlargement. The calculations verified the path law, exact one-step cycle formula and strict increase of the transient for every one of those arrays. The proofs apply independently of the order chosen for the new words.

### Two checks against hidden strength

**Preserving all identities fails immediately.** Let $t$ be the longest number of steps before an orbit first reaches its cycle, over all left translations and starts. If $t>0$ a maximizing start has no preimage for its pivot. Any enlargement gives such a preimage and increases $t$. If $t=0$, all left translations would be permutations. On any array with two or more rows, the first splitting coordinate $i$ gives another row mapped to the fixed point $i$ by $L_i$, an impossibility. This handles even the enlargement from a single row. Hence the identity $L_x^{t+P(A)}(y)=L_x^t(y)$ is destroyed.

**Any prescribed finite term depth is too weak.** At depth $d$ the two sides of an equation between binary terms involve at most $2(2^{d+1}-1)$ subterm values combined. Make one finite core containing every realizable partial product diagram on that many or fewer points, up to increasing relabeling, in disjoint blocks. This has a finite construction. For a diagram on $s$ labels keep the input bits of its realizing rows only at its $s$ named coordinates. Every specified off-diagonal product remains correct, since its first disagreement is a named coordinate. Conversely one can test realizability by searching the $s$ by $s$ bit matrices for these constraints and checking idempotence on the diagonal. Place such a matrix on each block's own coordinates with zeros elsewhere, then append enough trailing coordinates to give all rows distinct tags. Make the trailing coordinates into additional rows too, using distinct tags for them as well. There are enough tags once $2^b$ exceeds the old size plus $b$. The tags cannot affect any specified product. Now every equation of that depth failing in any later array already fails in the core. Every enlargement retains the old failures. The argument needs no bound on the number of enlargements.

## 3. Assessment

The exact infinite criterion isolates an effect of superstrongness. One and the same table obtained by the extension must realize all bounded patterns, including at coordinates beyond the original domain. The finite first-difference operation has independent content, and the period and path laws explain why it loses the hoped-for strength. **Redirect the search.** Imposing the whole clone on a finite initial segment is impossible even before the shattering test. Its greatest constant $c$ satisfies $\min(c,x)=x$, which fails instantly on an extension. Adding successively longer lists of preselected tests is also unpromising given the finite-core argument.

A more useful test for a successor proposal is whether the *pivot itself chooses the comparison order*. For example, read the coordinates on a circle beginning at the pivot, and return the first differing coordinate. Choosing a new pivot now moves the beginning of the search, breaking the proof that opened every cycle. A fixed global permutation of the coordinates gives no such relief, since one could still open the cycle at its greatest output in that permutation. Pad old rows with zeros to preserve old products even when the search wraps around. New rows can have arbitrary tails. A concrete test is whether a fresh pivot positioned among the added coordinates can produce cycles of unbounded length in one step while the old maximum path and cycle lengths stay bounded. This is a direction to test, with no lower bound yet. A single generator with a forced cyclic successor and left distributivity should also be checked for the Laver benchmark before pursuing a lower bound.

[Earlier project obstruction for arbitrary Boolean closure](../../../laver/root-descent/large-cardinals-and-root-descent.md) · [Earlier first-match proposal](../../first-matches/first-matches.md) · [Van Name on generalized Laver tables](https://arxiv.org/abs/1812.02761).

