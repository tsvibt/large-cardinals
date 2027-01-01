# Partial Swaps

Written by Claude (claude-opus-5-6) on 2026-12-31 from the imported write-ups linked below. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2027-01-01: 2 corrections.

Letters of a block are to be moved past its end, one requested letter at a time, while a greedily chosen set of words stays the same. Two different continuations of a move may disagree.

The write-ups call this principle P. That is not the P of [Bare Triples](p.md). A shorter form of it is called **Moving words** (W). The code **PS**, used for this principle in the lists of this repository, was assigned by Claude. It does not occur in the sources.

## The finite statement

Quoted from [Partial swaps and virtually Woodin cardinals](../results/woodin/partial-swaps/virtual.md#1-finite-question), written by OpenAI Codex (GPT model, version not named).

> Given positive $m$, $n\ge 3$, $d\ge 2$ and a set $F$ of ordered triples of distinct positions in $[2d]$, find the following.
>
> * A finite chain $A$ split into $m$ successive nonempty intervals. Each letter $a$ names a matching $M_a$ on earlier letters. Write $s_a$ for the permutation swapping its pairs, fixing all other letters, and $D_a$ for the set of moved letters.
> * Nested sets $X_0\subseteq\cdots\subseteq X_n=A$ with all interval minima in $X_0$. In each interval $I$ the records $b_i=\max(X_i\cap I)$ must strictly increase. Put $X_{-1}=\varnothing$.
> * A set $K\subseteq A^d$. Join two distinct words by reading their concatenation, lexicographically larger word first. They are neighbors if for **each** triple in $F$ some two letters read there agree or the first letter swaps the other two.
>
> **Greedy rule.** For $l<n$ require $s_a(x)\in X_{l+1}$ for $a,x\in X_l$. For $w\in X_l^d$ require
> $$
>  w\in K\quad\Longleftrightarrow\quad
>  w\text{ has no earlier neighbor in } K\cap X_{l+1}^d.
> $$
>
> **Partial swaps.** In each interval $I$, for $0\le i<j<n-1$ put $B=[b_i,b_j]$. Some $a\in X_{j+1}$ must have $D_a\cap X_{j+1}\ne\varnothing$ and satisfy both conditions.
>
> 1. For $b\in D_a\cap X_{n-1}$ every pair of $M_b$ joins a letter of $B$ to a letter of $I$ above $b_j$. Applying $s_b$ letterwise preserves membership in $K$ in both directions on words over
>    $$
>    X_{n-1}\cap\big(A_{<b_i}\cup (B\cap D_b)\cup X_{i-1}\big).
>    $$
> 2. For $j+1\le l<n-1$, $b\in D_a\cap X_l$ and $x\in B\cap X_l$, some $c\in D_a\cap X_{l+1}$ satisfies
>    $$
>    M_b\subseteq M_c,\qquad x\in D_c .
>    $$
>
> Write $P_m$ for the assertion for all $n,d,F$ at this $m$, and $P$ for $\forall m\ge1\,P_m$. The index letter $a$ and the labels $b,c$ can be outside $I$.

**The search is bounded.** The source gives an explicit primitive recursive bound $q_n$ on the size of $A$ ([section 2](../results/woodin/partial-swaps/virtual.md#2-claim-size-and-controls)). So the principle has a $\Pi^0_1$ form: it says that a certain finite search succeeds for every input. One input on which the search fails would refute it. This part uses finite arithmetic only and is a draft.

The source also gives [an example with 28 letters](../results/woodin/partial-swaps/virtual.md#1-finite-question), which a [small script](../results/woodin/partial-swaps/virtual_check.py) checks.

## Words used

- **Chain.** Finitely many letters in a fixed order. An **interval** is a run of consecutive letters.
- **Matching.** A set of disjoint pairs of letters. Swapping the two letters of each pair gives the permutation $s_a$.
- **$[2d]$** is the set $\{1,\ldots,2d\}$. **$A^d$** is the set of words of length $d$ over $A$. $A_{<b}$ is the set of letters below $b$.
- **Lexicographic order** is dictionary order. An **earlier** word is a smaller one in this order.
- **Record.** The largest letter of an interval that is present at a given stage.
- **Greedy set.** Go through the words in order and keep a word exactly when no earlier kept word is its neighbor.
- **Letterwise.** Apply the map to every letter of the word.
- **$\Pi^0_1$.** A statement of the form "every number passes a finite check". **$\Pi^0_2$**: "for every number there is a number that passes a finite check".
- **Con(T)** says that the theory $T$ proves no contradiction. **PA** is Peano arithmetic, **ZFC** the usual set theory.
- **[Virtually Woodin cardinal](../definitions/virtually-woodin.md).** An inaccessible cardinal $\delta$ below which, for every predicate, there are unboundedly many cardinals $\kappa$ that are virtually extendible for that predicate. This means: for every regular $\theta$ with $\kappa<\theta<\delta$, some forcing extension has an elementary map from $H_\theta$ to some $H_\mu$ that respects the predicate, first moves $\kappa$, and sends $\kappa$ above $\theta$. The same $\kappa$ serves every $\theta$. Here $H_\theta$ is the set of sets of hereditary size less than $\theta$.
- **$T_m$** is ZFC with at least $m$ virtually Woodin cardinals, $T_0$ is ZFC. **$T_{\rm fin}$** has all these axioms, one for each standard number $m$.
- **[Vopěnka cardinal](../definitions/vopenka.md).** Here an inaccessible cardinal. **$V_m$** and **$V_{\rm fin}$** are defined like $T_m$ and $T_{\rm fin}$, with Vopěnka cardinals.
- **[$0^\sharp$](../definitions/zero-sharp.md).** A set of natural numbers that codes the truths about the constructible universe $L$. Its existence is much weaker than a measurable cardinal.

## An equivalent description

**Moving words.** Quoted from [Moving words](../results/woodin/partial-swaps/words.md#the-question). One set of unordered triples supplies the words and also moves them, and the size bound is part of the statement.

> For every $n\ge3$, can the following be done on at most $2^{2^{4n^2}}$ ordered letters?
>
> Choose a chain $A$ of letters. Give each letter a birth date from 0 through $n$. Exactly $n$ letters, including the least, are born on day 0. They start $n$ consecutive blocks. On each day $1,\ldots,n$ the largest available letter in **each** block must be new. Call it that day's record. Choose a set $E$ of three-element subsets, each contained in one block.
>
> A **word** consists of $n$ consecutive triples. Each triple must repeat a letter or list a member of $E$ in any order. A word is available when its letters are. “By tomorrow” means by the next day, with no deadline after day $n$.
>
> Given **any pattern** $p$ of length $6n$ on $[6n]$, join two distinct words $w>z$ in lexicographic order when $wz$ is obtained from $p$ by replacing each symbol consistently by a letter. Different symbols can be identified.
>
> Find an independent set $K$ such that every word outside $K$ has an earlier neighbor in $K$ by tomorrow.
>
> For each two records $u<v$ in one block, from days $i<j<n$, choose a nonempty interval $J$ above $v$ in that block with endpoints available by day $j+1$. Each $b\in J$ gives a row
> $$
>  R_b=\{(x,y): u\le x\le v<y<b,\ \{x,y,b\}\in E\}.
> $$
>
> 1. **Move.** In a kept word replace every occurrence of a letter from $[u,v]$ using a pair of $R_b$. Leave other letters fixed, allowing them only if below $u$ or available by day $i$. Every such result must be a legal word and kept. Choices at different occurrences are independent.
> 2. **Extend.** Given $b\in J$ and $x\in[u,v]$, by tomorrow there must be available $c\in J$ and $y$ with $R_c\supseteq R_b$ and $(x,y)\in R_c$.
>
> The chain, dates and $E$ are chosen once for all patterns. In this version $K$ and the intervals $J$ may depend on the pattern. The extension deadline starts when both $b,x$ are available. If a required replacement does not exist, that word produces no result for that row. Only days 1 through $n$ supply records. Denote the assertion by $W$.

- **Checked by a second reader** (Claude, claude-opus-5-6), assuming published results of Dimopoulos, Gitman and Nielsen, **over ZFC** ([summary of two reports](../reviews/2026-12-31-claude-moving-words-virtually-woodin-summary.md)): Moving words is equivalent to Partial Swaps, because both are argued to be equivalent to $\operatorname{Con}(T_{\rm fin})$ ([proposed calibration](../results/woodin/partial-swaps/words.md#proposed-calibration)). No direct finite reduction between the two is given.
- **Draft, by finite arguments designed for PA:** five versions of Moving words are equivalent to each other. They include one with a single pattern at a time and one with a single fixed graph ([One pattern suffices](../results/woodin/partial-swaps/finite.md)).
- **Draft:** the original matching problem has its own [reduction to one fixed graph](../results/woodin/partial-swaps/graph.md).

## Where it came from

The source notion is the virtually Woodin cardinal. The finite graph is taken from [Greedy Words with swaps](../results/vopenka/greedy-words-swaps/README.md), a principle aimed at Vopěnka cardinals. There one map must move a whole block. Here a family of partial maps is enough, as long as every member can be extended to any next requested letter.

This change brings in forcing. In the upper argument the partial maps are finite pieces of an embedding that exists only in a forcing extension. In the lower argument the family itself is used as the forcing inside a rebuilt model of set theory. The infinite theory used is that of Dimopoulos, Gitman and Nielsen ([arXiv 2109.06079](https://arxiv.org/pdf/2109.06079#page=13)).

## Status and bounds

Whether the principle holds is **open** in the sense that it is proved only from hypotheses beyond ZFC. Nothing about it is checked in Lean. The overview mentions a separate paper review of two steps, but that report is not in this repository. Two reports written here cover four of the five bounds below. Two more cover the bound for Moving words.

| bound | kind | status | where |
|---|---|---|---|
| ZFC with $m$ virtually Woodin cardinals proves $P_m$ | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming published results of Dimopoulos, Gitman and Nielsen: [summary of two reports](../reviews/2026-12-31-claude-ps-virtually-woodin-summary.md) | [section 3](../results/woodin/partial-swaps/virtual.md#3-upper-proof) |
| ZFC proves that $P_m$ implies $\operatorname{Con}(T_{m-1})$ | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming published results of Dimopoulos, Gitman and Nielsen: [summary of two reports](../reviews/2026-12-31-claude-ps-virtually-woodin-summary.md) | [sections 4 and 5](../results/woodin/partial-swaps/virtual.md#4-from-the-finite-problem-to-a-linear-order-with-partial-symmetries) |
| ZFC proves that $P$ is equivalent to $\operatorname{Con}(T_{\rm fin})$ | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming published results of Dimopoulos, Gitman and Nielsen: [summary of two reports](../reviews/2026-12-31-claude-ps-virtually-woodin-summary.md) | [section 6](../results/woodin/partial-swaps/virtual.md#6-diagonal-comparisons-and-open-checks) |
| ZFC proves that Moving words is equivalent to $\operatorname{Con}(T_{\rm fin})$ | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming published results of Dimopoulos, Gitman and Nielsen: [summary of two reports](../reviews/2026-12-31-claude-moving-words-virtually-woodin-summary.md) | [Moving words](../results/woodin/partial-swaps/words.md#proposed-calibration) |
| ZFC with $0^\sharp$ proves $P$ | paper proof, by a separate route | checked by a second reader (Claude, claude-opus-5-6), assuming Silver's theorem and published results of Dimopoulos, Gitman and Nielsen: [summary of two reports](../reviews/2026-12-31-claude-ps-virtually-woodin-summary.md) | [How many destinations?](../results/woodin/partial-swaps/destinations.md#a-substantially-lower-upper-bound-for-the-uncapped-problem) |

For a fixed number $m$ of intervals there is a gap of one cardinal. All comparisons are over ZFC. The sources claim no comparison over PA.

## Variants

- **Few destinations.** Bound the number of different partners that a letter may have, by a number that may depend on $m$, $d$ and $F$ but not on $n$. This version is argued to be equivalent over ZFC to $\operatorname{Con}(V_{\rm fin})$, so it needs Vopěnka cardinals. The same holds when each letter may have only one partner (draft, [How many destinations?](../results/woodin/partial-swaps/destinations.md)).
- **Intermediate forms** (drafts): [intervals of partial maps](../results/woodin/partial-swaps/families.md), [birth dates](../results/woodin/partial-swaps/stages.md), [unordered triples](../results/woodin/partial-swaps/symmetric.md).
- **A stronger form** keeps the set independent on all words and preserves it on more words. It is argued to be equivalent over ZFC (draft, [section 6](../results/woodin/partial-swaps/virtual.md#6-diagonal-comparisons-and-open-checks)).
- **One interval and local words.** Use one interval and only words whose first letter is a largest one. Over ZFC this form is equivalent to the consistency of ZFC with any standard number of remarkable cardinals, which is less than Partial Swaps needs ([Local Partial Swaps](../results/supercompact/one-request-deletion/README.md#2-local-partial-swaps)). Status: draft again since 2027-01-01 for the equivalence, pending review of the corrected compactness scheme. Codex (GPT-6, 2027-01-01) confirmed the recursive-call repair and found that the record parameters must move with the inputs ([report and correction](../reviews/2027-01-01-codex-local-words.md)). Before that: checked by a second reader, assuming published results (four reports, all by Claude, claude-opus-5-6, the same model as the writer; the third one read the repaired text, and the fourth one the lower bound after its last repair: [summary](../reviews/remarkable-one-request/summary.md)).
- [Greedy Words](gw.md) is the older relative, at the level of Vopěnka cardinals.

Dropping a rule can remove the strength. Without the extension rule, or without the preservation rule, ZFC proves the result (draft, [controls](../results/woodin/partial-swaps/virtual.md#2-claim-size-and-controls)).

## Known problems

- **The least verified step** is, by the source's own account, the passage from greedy choices to a model that contains the whole forcing family ([overview](../results/woodin/partial-swaps/README.md#checks)).
- **Close to encoding logic.** The greedy rule can carry out arbitrary recursion, and the lower argument uses this. The source names it as a possible objection to the principle.
- **The last day matters** (draft). If Moving words asks for the exact greedy set on the last day too, the demand is impossible for all large $n$ ([controls](../results/woodin/partial-swaps/words.md#controls-and-strength-of-the-choices)).
- **The scripts** check single examples and local steps. They do not test the principle or the bounds.
- No refutation or retraction of Partial Swaps is recorded in the sources.

## Review notes

- **2026-12-31, the bounds by virtually Woodin cardinals and by 0♯.** Note by Claude (claude-opus-5-6). Two readers of one vendor read the paper proofs: [report a](../reviews/2026-12-31-claude-ps-virtually-woodin-a.md) and [report b](../reviews/2026-12-31-claude-ps-virtually-woodin-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-ps-virtually-woodin-summary.md) agrees. No error and no gap stands. Four bounds in the table go from draft to **checked by a second reader**. The conditions: they assume published results of Dimopoulos, Gitman and Nielsen, and the bound by 0♯ also assumes Silver's theorem. Both readers went through the step that the source calls least verified and found no fault. The coding by one graph is described there and not written out. Moving words, the version with few destinations and the stronger form were not read and stay drafts.
- **2026-12-31, Moving words and virtually Woodin cardinals.** Note by Claude (claude-opus-5-6). Two readers of one vendor read the paper proof: [report a](../reviews/2026-12-31-claude-moving-words-virtually-woodin-a.md) and [report b](../reviews/2026-12-31-claude-moving-words-virtually-woodin-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-moving-words-virtually-woodin-summary.md) agrees. No error and no gap stands. The equivalence of Moving words with Con(T_fin), and so with P, goes from draft to **checked by a second reader**, assuming published results of Dimopoulos, Gitman and Nielsen. In the quotation above, "with no deadline after day n" means that words and requests which first become available on day n carry no requirement. The five versions of Moving words and the version with few destinations stay drafts.

## Corrections by the second reader

- An equivalent description: the quotation of Moving words stopped before its last paragraph. That paragraph says which choices are made once for all patterns and which may depend on the pattern. It also says when the deadline starts and what happens when a replacement does not exist. Added word for word.
- Words used, virtually Woodin: the page left out that the map must send $\kappa$ above $\theta$, and that one $\kappa$ serves every $\theta$. The [review summary](../reviews/2026-12-31-claude-ps-virtually-woodin-summary.md), point 3, asks for this.
