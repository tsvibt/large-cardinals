> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-candidates, commit c681631d7f77, path jobs/2026-12-26-measurable-candidates/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# How many orders can the same samples be taken in?

Measurables and Mitchell order · 26 December 2026 · Research draft

**Start with a chain of $h$ normal measures on the same cardinal.** Use them, with repetitions, to sample $n$ increasing coordinates. How many different orders of exposing those coordinates give exactly the original answers to **all** yes/no questions? The finite object is the set of these permutations. Its definition requires no auxiliary game or test language.

I get the following answer, subject to the precise convention on sampling below. The total number of compatible pairs of measure words and permutations equals the number of chains of $h-1$ successively refining partitions of an $(n+1)$-element set. Repeated partitions are allowed. For two measures this gives the ordinary Bell numbers.

## The finite rule

Write a word on $1,\ldots,h$. Uncover its positions in any order. **Whenever you uncover a letter, it must be strictly smaller than the nearest already uncovered letter to its right, if there is one.**

For example, on **121** the orders 123, 213 and 231 work. The third position cannot precede the second. On **112** the orders 123, 132 and 312 work. Here the first position must precede the second. The question counts orders of positions, including distinct positions that carry equal letters.

### Two proposals to inspect

1. **How much freedom can one word buy?** Let $N(h)$ be the longest word on $h$ letters on which at least a fraction $2^{-n}$ of the orders work, where $n$ is its length. How fast does $N(h)$ grow? Does the number of times one must take natural logarithms to reach 1 differ from $h$ by a bounded amount?
2. **How many words buy all the freedom?** Call a permutation possible if it works for some $h$-letter word of length $n$. How few words of that length suffice to cover every possible permutation? For fixed $h$ the generating function is rational, as shown below. How does the exponential growth rate (limsup of the $n$th root) behave as $h$ increases? Does it tend to 4, the Catalan upper limit for plane forests?

Both questions are about a statistic of the exact finite object. Neither is a proposed equivalence to arithmetic soundness. I would pursue the first as a growth problem and the second as a test of how much information the finite object retains. The reduction below is a serious warning for the larger [research agenda](../../program/questions-by-cardinal/README.md). Much of this structure already has elementary explanations.

## The sampling result

Let $U_1,\ldots,U_n$ be any word of normal measures on an uncountable measurable cardinal $\kappa$. Here subscripts denote slots. Write $W\triangleleft U$ for $W\in\operatorname{Ult}(V,U)$, the strict transitive Mitchell order. Write $\lim_U f$ for the bit taken by $f$ on a set in $U$. The original evaluation of a bit array $A$ is

$$
\lim_{x_1\to U_1}\cdots\lim_{x_n\to U_n} A(x_1,\ldots,x_n).
$$

The leftmost coordinate is chosen first, so the tuple is increasing almost everywhere. The same formula on any subsequence is the marginal on those slots.

**Convention.** In a different order, at the time of exposing slot $i$ use a normal measure on the nearest already exposed upper coordinate $x_j$, or on $\kappa$ if absent. Here $j$ is the least exposed index greater than $i$. The measure may depend on the whole previous history, but has to be fixed before $A$ is given. The prescription need only be valid almost everywhere, with arbitrary fallback on exceptional histories. Success means equality of evaluations for every bit array.

**Claim.** An order succeeds exactly when each such right neighbor satisfies $U_i\triangleleft U_j$. Thus on a chain the rule is precisely the one above. With one measure only left-to-right sampling succeeds. All permutations, including the reverse one, work on a word precisely when its measures form a strictly increasing Mitchell chain.

### The two-slot identity

Suppose $W\triangleleft U$. Represent $W$ by a sequence $\alpha\mapsto W_\alpha$ modulo $U$. Almost everywhere $W_\alpha$ is a normal measure on $\alpha$, since $[\mathrm{id}]_U=\kappa$ and normality holds in the transitive ultrapower. For every bit matrix on $\beta<\alpha$,

$$
\lim_{\alpha\to U}\lim_{\beta\to W_\alpha} A(\beta,\alpha)
=\lim_{\beta\to W}\lim_{\alpha\to U} A(\beta,\alpha).
$$

Indeed the left side tests membership in $W$ of the class of the columns modulo $U$. This class is a subset of $\kappa$. Membership of each fixed $\beta$ is exactly the inner vote on the right. Conversely any such disintegration already gives $W=[W_\alpha]_U$ by testing sets depending only on $\beta$. Every subset $X$ of $\kappa$ is represented by $\alpha\mapsto X\cap\alpha$.

### More slots, including the converse

Induct on the exposed slots, keeping their forward product as the invariant. With no right neighbor, append the prescribed measure. Otherwise write the previous slots as a lower prefix $a$, the neighbor $\alpha=x_j$, and a higher suffix $b$. Use the representative of $U_i$ inside the ultrapower by $U_j$ at $\alpha$. For fixed $a,\alpha$, this vote on $\beta<\alpha$ commutes past the vote on $b$. The latter is $\kappa$-complete, so all the fewer than $\kappa$ many bits indexed by $\beta$ stabilize simultaneously. Apply the two-slot identity. This inserts the new coordinate exactly where required.

Conversely, every partial law must be its correct marginal by ignoring the unexposed variables. For fixed earlier $a,\alpha$, the choice of local measure as $b$ varies is almost everywhere constant. There are at most $2^{2^{|\alpha|}}<\kappa$ possibilities by strong inaccessibility, and the suffix product is $\kappa$-complete. Discard $b$. For almost every $a$ the resulting law of $(\beta,\alpha)$ must be the fixed forward law $U_i\otimes U_j$. Otherwise choose a distinguishing set for each bad $a$, complementing if needed to distinguish in the same direction, and combine them into one test on the prefix and pair. That contradicts the marginal. Fix any good $a$ and apply the converse for two slots.

The argument uses the sampling convention essentially. Arbitrary encodings of a whole tuple by one ordinal could evade its content.

## Exact finite structure

For a word $w$, put $r_i=\min\{j>i:w_i<w_j\}$, using $n+1$ if missing. An order works iff **$i$ precedes each slot strictly between $i$ and $r_i$**. Necessity follows immediately by looking at the nearest exposed neighbor. Conversely, if that neighbor is $j$ and $w_i$ fails to be smaller, follow successive next-greater pointers from $i$. They must first cross beyond $j$, since transitivity precludes landing on $j$. The last pointer before crossing starts at a slot that must precede $j$. It cannot start at $i$ or any intervening slot. This is a contradiction.

The intervals $[i,r_i)$ nest or are disjoint. Indeed a letter inside such an interval is at most the letter at $i$, hence has a strictly larger successor no later than $r_i$ when that endpoint exists. The containment forest has subtrees of sizes $r_i-i$. The standard forest hook formula, or simply interleaving the children recursively after their parent, counts the schedules as

$$
\frac{n!}{H(w)},\qquad H(w)=\prod_i (r_i-i).
$$

### Total count

Put $Z_h(z)=\sum_{w}z^{|w|}/H(w)$ over all words on $h$ letters, with $Z_0=1$. Cut at the first occurrence of $h$. The prefix uses fewer letters, its hook lengths unaffected, and that first $h$ contributes one plus the length of the suffix. The suffix is arbitrary. Hence

$$
Z_h=Z_{h-1}\left(1+\int_0^z Z_h(t)\,dt\right).
$$

For $B_h=\int_0^z Z_h(t)\,dt$ this says $B_h=\exp(B_{h-1})-1$, starting with $B_0=z$. Thus $B_1$ counts nonempty sets and each additional level partitions into nonempty blocks with the preceding structure on each block, by the labelled exponential formula. Taking the coefficient in degree $n+1$ and multiplying by $(n+1)!$ gives the claimed count.

### One-word extremum

The same cut gives a direct recursion for $P_h(n)=\min H(w)$. Use $P_1(n)=n!$ and $P_h(0)=1$.

$$
P_h(n)=\min_{0\le a<n} (n-a)P_{h-1}(a)P_h(n-a-1).
$$

A maximum letter can be assumed present by renaming. For two measures the first twelve values starting at length one are $1,1,2,3,6,15,30,72,210,480,1296,3888$.

The threshold $N(h)$ exists. For fixed $h$, $Z_h$ is entire by the formula above, so $1/P_h(n)\le [z^n]Z_h=o(2^{-n})$. In fact $2^n/P_h(n)\le (2/3)^n Z_h(3)$. This already gives a tower-type upper bound for $N(h)$. The remaining problem is how well a single word can approach the scale suggested by this sum.

### Minimum cover

Keep the distinct vectors $r$ minimal in componentwise order. **Their number equals the cover size.** Each discarded vector admits only schedules of a retained one below it. Conversely take a minimal vector and visit each parent before its children, visiting sibling subtrees and roots from right to left. At each slot $i$, exactly the later-indexed slots inside its subtree occur after it. Thus any vector admitting this schedule has all endpoints at most those of the chosen vector. Minimality makes the vector indispensable.

| Levels | Minimum cover sizes, lengths 1 through 8 |
| --- | --- |
| 2 | 1, 1, 2, 3, 5, 8, 13, 21 |
| 3 | 1, 1, 1, 3, 6, 11, 21, 41 |
| 4 | 1, 1, 1, 1, 4, 10, 21, 42 |

For two levels this is Fibonacci. Minimal vectors are represented by concatenated blocks of one or more 1s followed by a 2, with an optional final singleton. Indeed any initial or consecutive 2 can be lowered to 1 if another 2 follows, shortening its endpoint without hurting any earlier 1. A trailing run of at least two 1s can end in 2 instead. Conversely in a block all the 1s must stay low to have finite endpoints and the final one requires the following 2, forcing every block. Compositions into parts of size at least two with an optional last singleton have the asserted count.

**Why rationality is automatic.** For two words of the same length, an automaton can guess a slot and track whether each next-greater endpoint has yet occurred, saving the two guessed letters. This tests for a witness that one vector exceeds the other somewhere. Complementation and intersection therefore recognize strict componentwise domination. Projecting away a guessed competitor and complementing gives the words with minimal vectors. Similarly exclude words with a lexicographically earlier representative of the same vector. The number accepted at each length counts the desired vectors once, so a finite transition matrix gives a rational generating function.

## Literature, checks and limits

I looked for reordering of sums and products of normal measures, disintegration, finite iterations, commuting ultrafilters, and the finite analogues under Cartesian trees, next-greater elements, Tamari intervals and extremal hook products. Relevant comparisons include

- [Jech, Chapter 19](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/19-iterated_ultrapowers_and_LU.pdf) and [Ben-Neria on the Mitchell order](https://math.huji.ac.il/~omerbn/MOII.pdf) for the standard background.
- [Goldberg on products](https://math.berkeley.edu/~goldberg/Papers/OnProductsOfUltrafilters.pdf) and [Benhamou–Goldberg on iterations and sums](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/applications-of-the-magidor-iteration-to-ultrafilter-theory/767FF701575B0092D2DEFC38AEEB7813). The two-slot calculation is a basic ultrapower identity. The finite-order question here permits history-dependent normal kernels with a specified upper coordinate.
- [Chatel–Pons on Tamari intervals](https://igm.univ-mlv.fr/~gchatel/counting_smaller_trees_in_the_tamari_order.pdf) and [the forest hook formula](https://perso.lisn.upsaclay.fr/hivert/PAPER/qthook.pdf). Tree machinery and iterated Bell numbers are classical.

I did not locate the exact sampling characterization or these two extremal questions in the targeted search. In particular I have not excluded an equivalent formulation in the iteration literature or a known enumeration of the minimal endpoint vectors.

Run [check.py](check.py) with Python 3. It tests every word on three levels against every order through length six, verifies the partition count and minimum product up to four levels through length seven, and computes the cover table. It does not check the infinitary argument.

**What the reduction costs.** Once the comparisons among the measures are known, elementary finite orders reproduce the entire schedule calculation. A route toward genuine independence would need to see more, for example how the *same local measures* act in several conditional calculations, beyond whether a schedule exists. My initial attempts with greedy games depended heavily on [earlier Friedman-style machinery](../../other/subtle-cardinals/greedy-replies.md). The present result isolates the part already finite in the measures themselves.
