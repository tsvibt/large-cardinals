> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-three-colors, commit 640fcc1b1ecb, path jobs/2026-12-27-rw-three-colors/PRECISION.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Other formulations and the cost of hiding strategies

27 December 2026 · [Three questions](QUESTIONS.md) · [Symmetry](SYMMETRY.md) · [The matrix game](MATRIX.md)

## Precision

Read each row as an element of $G=\mathbb Z/4^n\mathbb Z$, low bits first. Given any $f:G^k\to\mathbb Z/8\mathbb Z$, define
$$s_t(x)=\max\{r\le3:\ \forall y\equiv x\bmod 2^t,\ f(y)\equiv f(x)\bmod 2^r\}$$
where $r\in\{0,1,2,3\}$ and the input congruence is coordinatewise. This is exactly the forced initial output length in [Three questions](QUESTIONS.md). Thus in the [matrix game](MATRIX.md) one can test a single notion of binary precision in three places.

* The input precision $t$.
* For each pair sampled, the precision $\nu_2(a-b)$ of agreement of their first unequal entries $a,b$.
* For each sample $x$, the guaranteed output precision $s_t(x)$ at input precision $t$.

Require all these numbers to have the same parity. The same equivalence holds for permutation-invariant $f$ by [the symmetric construction](SYMMETRY.md). Precision one is the single-question case, and precision two makes the endpoint automatic.

### Familiar algebra behind the available rows

Put $C=\{\sum_{i=0}^{n-1}\epsilon_i4^i:\epsilon_i\in\{0,1\}\}$ in $G$. This is a finite segment of the [Moser–de Bruijn sequence](https://oeis.org/A000695). Its relationship with homogeneous trees, tiling and spectra fits [Fan, Fan and Shi](https://arxiv.org/abs/1511.04837). Here is the elementary specialization needed in this game.

| Row strategy | Allowed row set $S$ as a tiling complement | Orthogonal basis of characters with frequencies in $S$ |
|---|---|---|
| Odd | $S\oplus C=G$ | Restricted to $C$ |
| Even | $S\oplus 2C=G$ | Restricted to $2C$ |

The symbol $\oplus$ means unique representation by a sum. The character indexed by $s$ is $u\mapsto \exp(2\pi i su/4^n)$. For distinct frequencies $s,s'$ the inner product over $C$ factors as
$$\prod_{i=0}^{n-1}(1+\exp(2\pi i(s-s')4^i/4^n)).$$
It vanishes precisely when $\nu_2(s-s')$ is odd. On $2C$ it vanishes precisely when this valuation is even. With $2^n$ frequencies these are exactly the two types of published row strategies.

For the tilings, differences in $C$ have even valuation, and differences in $2C$ have odd valuation. This proves uniqueness in the indicated direction, and size gives coverage. Conversely the generating polynomial of a tiling complement must vanish at every nonidentity $4^n$-th root where the other factor does not vanish. For complementing $C$ these include roots of order $2^h$ with $h$ even, and for $2C$ those with $h$ odd. At a primitive root of order $2^h$, the minimal polynomial $X^{2^{h-1}}+1$ forces the populations of every pair of residues modulo $2^h$ differing by $2^{h-1}$ to coincide. Indeed group exponents modulo $2^h$ and compare the two halves. So the required $n$ bit positions split at every available prefix. With only $2^n$ words all remaining bits are forced.

Even strategies admit the particularly short description $S\oplus 2S=G$ with unique ordered pairs from $S^2$. For necessity use the opposite valuation parities of differences (and injectivity of doubling on $S$). Conversely the orders $2^h$ at which the mask of $S$ vanishes must cover all indices $1,\ldots,2n$ by the pairs $h,h+1$, since the mask of $2S$ is obtained by squaring the argument. At most $n$ distinct orders can occur because their cyclotomic factors each contribute 2 on evaluation at 1 and $|S|=2^n$. The pairs must therefore start at exactly the odd indices. This forces all odd bits free as required.

These identities give alternative languages for the row choice. The elementary prefix proof suffices for the PA reductions.

## Hiding the row strategy

Suppose one plays ordinary alternating bits, with just the rule that a repeated bit history in a matrix requires the same next bit from the designated player. The published game immediately implies this weaker one. An even weaker test has the opponent submit their entire string of bits at once in each play. The reply must still respect all earlier decisions at coincident prefixes of the interleaving.

I tried to recover the published game by storing a full strategy in an earlier row. Here is a useful part that did work, followed by the obstacle.

### A doubling step

Use the four-color count formulation, assigning size 4 at column 1 and size 1 at $N=2n$. On a special branch selected by the first even bit of row 1, let $B$ be the position of the first 1 among the even bits of row 2. Let $i$ be the first 1 in row 3. Missing positions mean infinity. At interior column $t$ assign

* 3 until both positions are visible.
* For odd $i$, 3 while $t<B+i$ and 2 thereafter.
* For even $i$, 2 while $t<B+i$ and 1 thereafter.

This is nonincreasing and causal, hence realizable. If Even selects this branch, challenge with all zeros on the odd positions of row 3. No stop, or a missing marker, leaves all even columns unavailable. Otherwise the first stop $i$ is even. Even needs $t\ge\max(i,B)$ and $t\le B+i-2$. Replay with a 1 at $i-1$. All earlier responses agree. The odd stop gives size 3 throughout that range. Thus Even cannot use this branch.

If Odd is the designated player and every surviving $t$ is already at least a specified even $B\ge2$, request this branch and marker. Play all zeros on the even positions of row 3. If the first stop $i$ is odd and at most $B$, a surviving odd $t$ must be at most $B+i-2$. For $i=1$ this is impossible. Otherwise preempt at $i-1$ on a replay, forcing size 2 throughout the remaining interval. Therefore there is no stop through $B$. Replay and stop at $B$ itself. This forces $t\ge 2B$. All challenges also work with entire strings submitted at once.

This allows logarithmic scales without having to exclude exponentially many small columns. A strategy for $j$ virtual moves of one side against the other's previous bits can be read with a number of bits of order $2^j$. Doubling the physical lower bound increases the logical one by a step.

### The obstruction

Suppose the claimed side supplies its whole strategy as a code in an odd track and the even track of a later row supplies free response bits. When Odd is designated the code is now available. But when Even is designated, the two opposite claims do **not** provide two complementary coded strategies. Even can see the entire proposed strategy before replying. At logical length $m$, every proposed code has $2^m$ compatible outcomes. With fewer than $2^m$ probes Even can pick an outcome not previously used on the opposite claim at each new code, reusing old responses on repetitions. This respects the history constraint because the codes diverge before the response row. The two plays whose outcomes must match in [the earlier proof](UNIFORM.md#why-the-global-choice-must-be-odd) need never appear.

This refutes the proposed matching argument. I do not have the reversal for either version with hidden strategies.

## Local checks

The accompanying [questions-check.mjs](questions-check.mjs) checks all 1,122 monotone prescriptions on the binary tree of height 3 ending at 3, 8,192 cells in the Boolean construction, 6,275,072 triples in the doubling argument and the first 10,000 symmetry budgets. The tests use elementary loops and check local identities only. They do not decide the quantified principles.

**Decision.** Keep the published three-question game. The doubling step may help in a different attack on the hidden version. A new argument would have to address the asymmetry of who sees a code first.
