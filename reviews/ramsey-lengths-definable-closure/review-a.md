# Report: Ramsey lengths with closure under definitions only: no strength is left

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/weakly-compact/ramsey-lengths/ramsey-lengths-definable-closure.md`, read as an uncommitted draft on top of commit b03643d36859 (sha256 of the file begins 04165d164f13a23e). Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), reader a, a separate instance that took no part in the writing and did not see another report on this note
other vendor: no. Reader and writer are the same model, so this is not an independent reading
claim: ZFC proves $\mathsf{DL}_m$ for every $m$, with the real algebraic numbers as one witness (Theorem A). Every countable structure on an infinite linear order has a countable elementary extension with a countable definably closed family, for which the whole order and every infinite initial segment have the homogeneity property in all arities (Theorem B). The colorings may come from a greedily closed subfamily (Corollary C). Also read: Propositions D and E
verdict: holds as written

The findings below are about wording and the header. No proof needs a repair.

## Checked

All sections were read, with the weight on the logical skeleton and the base theory.

**Section 1, $\mathsf{RL}_m\Rightarrow\mathsf{DL}_m$.** Let $\mathcal F$ be greedily closed and $\mathcal T$ its set of tests. $\mathcal T$ is countable, contains $<$, and is definably closed by step (i). A test over $\mathcal T$ is a member of $\mathcal T$. So the Ramsey clause is the same for both families. Correct.

**Theorem A.**

* Definable closure is quantifier elimination for real closed fields with parameters. Correct.
* Step 1: $Y-X$ is monic in $Y$, so division over $K[X]$ is possible. The remainder is $q_i(X,X)$, and it is zero exactly when $Y-X$ divides $q_i$. Correct.
* Step 2: finitely many points are excluded from an infinite $I$. The box may be taken inside $I$, because $x_0<h$.
* Step 3 covers the conditions $p_i=0$ too, since $p_i$ has no zero in the box above the diagonal.
* Step 4: $f$ maps all of $K$ into $(c,d)\subseteq I$. The graph of its restriction to $I$ is definable with the parameter $h$.
* Attempts to break it: $R$ that depends on equality or on $x<y$; polynomials divisible by a high power of $Y-X$; a zero curve of some $q_i$ that crosses the diagonal at a point of $K$ or at the end $h$; the case of no polynomials; the requirement of three points. None works.
* One family serves for all $m$. The order of quantifiers is as claimed.

**The graph with all arrows.** It has no kernel on an order without a least point. Checked.

**Theorem B, one step.**

* Σ is finitely satisfiable in $\mathfrak C$ itself: Ramsey's theorem is applied finitely often, in different arities, to a countably infinite set below $h$.
* The scheme in Σ has parameters from $\mathfrak C$ only, and the claim is made only for those. This limit is respected later.
* $f=c_{j(\cdot)}$ is defined on all of $\mathfrak C'_{<h}$, new points included. The values are below $h$ because Σ contains $c_q<h$.
* There is no circle: nothing is claimed at this stage for relations defined from $f$.

**Theorem B, the chain.**

* $\mathfrak A_{n+1}$ is an elementary extension of $\mathfrak A_n$ only for $\Lambda_n$, and from $n+1$ on for $\Lambda_{n+1}$. So the tail of the chain is elementary for each $\Lambda_n$, which gives (3.1).
* The choice of the $h_n$ is possible. Whether $h$ has infinitely many points below it does not change along the chain, since each finite number is expressed by a sentence. An $h$ that appears late only has to be treated at infinitely many later stages.
* Homogeneity: a relation of $\mathcal F$ may be defined from earlier functions $f_i$ and from late parameters. All of them lie in some stage $m$, and a stage $n\ge m$ with $h_n=h$ exists. The sentence moved up by (3.1) is one sentence of $\Lambda_{n+1}$ with parameters. It includes that $f_n$ is total on the points below $h$, so it also covers points that are added later. This was the step I most expected to fail, and it holds.

**Corollary C.**

* $\mathcal G$ exists in ZFC. Kernels on $\omega^d$ exist by recursion along a well-order, and they are unique, so they lie in the elementary substructure.
* For the passage to $\omega^{e+d}$: a kernel of the big graph restricted to a fixed $u$ is the kernel of the graph with parameter $u$, because arrows keep $u$ and the order inside a fibre is the lexicographic order of $\omega^d$. The displayed sentence is first-order over $\Lambda_0$, so it holds in $\mathfrak B$ for every $q\in B^e$, nonstandard ones included.
* The corollary does not say that $\mathcal F$ is greedily closed, and section 6 shows that it is not. So there is no conflict with the strength of $\mathsf{RL}_m$.
* The segments below the $c_q$ are infinite, proper and different.

**The remark after Corollary C.** The relations named there are given by recursions that are bounded by the index, so they are definable over a model of ZFC. I read section 5 of the source note for this. See finding 2.

**Proposition D.** Both cases checked. It uses only that $K$ is archimedean and that $f$ increases strictly.

**Section 6.** The families of Theorems A and B do not satisfy (LE): correct, by Lemma 1 (b) of the source note.

**Proposition E.** I reread the proofs of Lemmas 1 and 2 and the corollary on strong limits in the source note. Each use of a least point is for a set definable from members of $\mathcal F$, and there is no recursion. The function $s$ in Lemma 2 is definable without recursion. In the new argument I checked:

* $u(x)$ exists: the next point after $x$ is in $I$, so Lemma 1 (c) covers arguments $\le x$;
* the color "no" is impossible, also for $I=L$;
* $c$ exists by Lemma 1 (c), applied with $a=\omega_L\in I$;
* $n+1<\omega_L$ for $n<\omega_L$;
* the last chain of inequalities is strict where it has to be.

**Base theory.** ZFC is more than enough for everything. The steps that go beyond countable combinatorics are compactness for countable languages and the choice of $\mathcal G$.

**Scripts.** The note has none. I ran a small script of my own, which is not kept. With exact fractions, it tested the sign claim of step 3 of Theorem A, after applying $f$, for random polynomials $(y-x)^kq$ and $I=K_{<1}$, at rational points. It also tested the statement on fibres in Corollary C for 500 random graphs on a box of 6 by 6 points. No mismatch was found. This is a sanity check and proves nothing.

## Not checked

* Quantifier elimination for real closed fields, Ramsey's theorem, compactness, Löwenheim–Skolem and the theorem on elementary chains are taken as textbook facts. No source was opened.
* Steps (i) and (ii) of the note on greedy kernels were read, and I saw no error. That note and the results of the source note on strength (Corollary 3 there, used in section 7, item 1) were not refereed again.
* The guess in section 7, item 4, that a very weak theory proves Theorem A. The note says itself that it was not checked.
* Whether the results are new. The open question of section 7 was not attempted.

## Findings

None of these touches a proof.

1. Place: "In short", last sentence.
   Problem: "The strength comes only from applying the greedy rule, or at least the rule of least elements, to the homogeneous functions themselves" can be read as saying that least elements already give strength. Section 7, item 1, says that this is open.
   Repair: for example "No strength is left unless the greedy rule, or some part of it, is also applied to the homogeneous functions. Whether the rule of least elements is enough is open."
2. Place: section 4, last paragraph, "a truth predicate".
   Problem: the relation Sat of the source note gives truth in the structures $\mathfrak M_\gamma$, each on a proper initial segment. A truth predicate for the whole structure $\mathfrak A$ would not be definable over $M$ in general. The sentence is right for Sat and could be read as more.
   Repair: write "for a truth predicate for all structures on proper initial segments".
3. Place: header, "Depends on".
   Problem: the line does not say what Corollary C uses. It also omits that section 6 uses Lemma 1 (b) of the source note and step (ii) of the note on greedy kernels, and that section 7, item 1, uses Corollary 3 of the source note.
   Repair: add these. Corollary C itself needs only Theorem B and the definitions.
4. Place: section 3, "The chain", choice of the $h_n$.
   Problem: the text leaves unsaid that $h_n$ must lie in $\mathfrak A_n$.
   Repair: add "with $h_n\in\mathfrak A_n$ or $h_n=\infty$".

## What the result depends on

* Definitions in section 1 of [Two Ramsey lengths](../../results/weakly-compact/ramsey-lengths/README.md), and for Proposition E and section 6 the proofs of Lemmas 1 and 2 there. Status of that note: checked by a second reader of the same model as its writer.
* Steps (i) and (ii) of section 4 of [greedy kernels on a countable order](../../results/vopenka/greedy-kernels/README.md), only for the comparisons $\mathsf{RL}_m\Rightarrow\mathsf{DL}_m$ and $\mathsf{RL}_m\Rightarrow\mathsf{DL}^{\mathrm{LE}}_m$. Status of its main results: checked by a second reader of the same model as its writer.
* Theorems A and B, Corollary C and Proposition D depend on no result of this repository.
