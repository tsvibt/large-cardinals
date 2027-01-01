> **Provenance.** Imported 2026-12-31. Source: branch cardinals/greedy-words-swaps, commit 6f395a6d4be8, path jobs/2026-12-30-greedy-words-swaps/README.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. For each fixed m, the equivalence of GW_m with the swap form, with its variant with errors, with its strengthening, with the restriction to seven occurrences and with the countable version, over ZFC, and with "Half the products", over PA, is checked by a second reader (Claude, claude-opus-5-6; two reports). The bounds by Vopěnka cardinals and everything else are draft. Changes at import: 1 link remapped, internal process words restated. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-gw-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md), for that claim only.

# Greedy Words with swaps

30 December 2026 · Paper results for review · No Lean verification

**Can finitely many mistakes make the problem easier?** In the formulation below, allowing an arbitrary fixed error budget for each test gives exactly the same principle as demanding no mistakes. Both are equivalent over ZFC to the original [Greedy Words](../../unf/copying-jumps/Vopenka-greedy-words.md) for each number of intervals. The proof passes through a countable order, then comes back to finite words. It does not assume the old consistency reversal.

The two features I would retain are **the same swaps define the graph and move its independent set**, and **a move has to work in the presence of earlier letters from anywhere in the alphabet**. The statement drops the dictionary, special first and last coordinates, choice among patterns, least representative, row-copy equation and increasing-map requirement.

## Finite statement

Fix $m\ge1$. Given $n,d\ge2$ and a set $F$ of ordered triples of distinct positions in $[2d]$, find the following. **It suffices to allow only triples meeting both halves, with each position in at most seven triples.**

* A finite chain $A$ in $m$ consecutive nonempty intervals. Each $a\in A$ names a matching of earlier letters. The label itself can be in a later interval than its pairs. Write $s_a$ for the permutation that swaps its pairs and fixes everything else.
* Nested sets $X_0\subseteq\dots\subseteq X_n=A$, starting with all interval minima in $X_0$. In each interval $I$ the records $b_i=\max(X_i\cap I)$ increase strictly. Put $X_{-1}=\varnothing$.
* A set $K\subseteq A^d$.

Join two different words by concatenating them, lexicographically larger first. **In every triple in $F$, if all three letters are different, the first must swap the other two.** Join the words exactly when this test passes.

1. For $i<n$, $s_a(x)\in X_{i+1}$ whenever $a,x\in X_i$. For $w\in X_i^d$ require
   $$
   w\in K\quad\Longleftrightarrow\quad
   w\text{ has no earlier neighbor in }K\cap X_{i+1}^d.
   $$
2. In each interval, for $i<j<n$, some $a\in X_{j+1}$ has its swaps entirely in $I$, with least moved letter $b_i$ sent past $b_j$. On words over $A_{\le b_j}\cup X_{i-1}$ require
   $$
   w\in K\quad\Longleftrightarrow\quad s_a(w)\in K,
   $$
   acting letterwise.

Call this assertion for all inputs $S_m$. Rule 1 only looks one stage ahead. For example, if $7$ swaps $2$ with $5$, the triples $(7,2,5)$ and $(2,2,5)$ pass, while $(2,7,5)$ fails. A single entry of $F$ checks one such triple of the concatenation. See [a complete example on 40 letters](checks.md#an-actual-finite-witness).

**Equivalent variant with errors.** For every $d,F$ there exists $k\in\mathbb N$ such that for all $n$ the requirements can be met with at most $k$ exceptional words per displayed equivalence, separately at each stage or chosen move. The other clauses stay exact. The bound may depend on $m,d,F$. Different stages and moves may have entirely different exceptions.

**Equivalent strengthening.** Require $K$ independent on the entire finite graph and the pairs in each matching confined to one interval. Require each chosen swap to carry the entire block $[b_i,b_j]$ increasingly past $b_j$, fixing everything outside the block and its image. Even the same alphabet, stages and moves can serve any finite collection of tests, each with its own $K$.

## Results and reading order

* [Seven occurrences per position](sparse.md). A proof that the restricted triples above suffice, including in the version with errors.
* [Proof of equivalence and error removal](swaps.md). Includes the two elementary constructions encoding alternatives by one set of triples, the finite return and a primitive recursive size bound. The displayed error variant has a $\forall\exists\forall\exists$ presentation. The strengthened finite version has a bounded search and hence a $\Pi^0_1$ presentation. The equivalences here use ZFC.
* [Countable version](quantifiers.md). A countable family is closed under taking greedy independent sets on powers of a linear order. One ternary relation supplies jumps. No stages, exceptional coordinates, multiplicative laws or separate minimum principle occur in this formulation. Its displayed complexity is $\Sigma^1_1$. The first part proves the direct bridge to GW. The second part studies a separate binary relation algebra.
* [Vopěnka calibration](strength.md). A proof from the countable version, including the bounded coding needed for the reverse direction. For $T_m=\mathrm{ZFC}+$ “there are at least $m$ Vopěnka cardinals,” $T_0=\mathrm{ZFC}$ and $T_{\rm fin}=\bigcup_{m<\omega}T_m$, the paper conclusions are
  $$
  T_m\vdash S_m,\qquad
  \mathrm{ZFC}\vdash S_m\Rightarrow\operatorname{Con}(T_{m-1}),\qquad
  \mathrm{ZFC}\vdash (\forall m\ge1\ S_m)\leftrightarrow\operatorname{Con}(T_{\rm fin}).
  $$
  This leaves one cardinal of slack at fixed $m$. The diagonal is about consistency of the separate numeral axioms. No arithmetic soundness or PA equivalence of the countable argument is claimed.
* [Half the products](graphs.md). An alternative finite transformation retaining the original rows. Adjacency means exactly half of an ordinary set of product triples hold. This proof is designed to work directly in PA. The reduction can give enormous inputs.
* [Ordered graph](lower.md). A different finite question using earlier neighborhoods and binary relation algebra. It gives a separate route to the intended bounds and a useful check on what is doing the set coding. Its statement is substantially closer to a model construction.

## How far does this go?

The main improvement is in the finite rule. One list of simultaneous triple tests suffices, including with errors, and the same elementary transpositions control which triples pass and which words can be moved. There is still an arbitrary finite $F$ and a sequence of stages. The proof shows in detail how expressive even this restricted form of $F$ is. This leaves a serious version of the concern about encoding logic. In particular the calculation does not isolate a small concrete $F$ with the full diagonal lower bound.

The original construction reused its control positions heavily. The bounded-occurrence argument replaces them by local copying. I would next test degree two, where each position can relay information but has little room to branch. Simply making the graph complete or dropping its dependence on the swaps loses the mechanism for recovering named maps.

Run `python3 check_swaps.py` and `python3 graphs_check.py` here with assertions enabled. The checks are finite and local. See [checks](checks.md) for their scope and the next questions.
