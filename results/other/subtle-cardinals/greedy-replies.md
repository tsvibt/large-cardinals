> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/greedy-replies.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Greedy replies and finite shifts

*Research note, 23 December 2026*

The main result is a bounded finite test with the strength, over ZFC, of the consistency of ZFC with a $k$-subtle cardinal for each fixed positive integer $k$. The test concerns ordinary finite words, a greedy algorithm and invariance under replacing one letter by the next marked letter. Its downward moves may depend on how two words interleave, including equalities.

The reduction uses Harvey Friedman's published set-theoretic interpretation. The crucial interface is the conclusion of his Lemma 5.34. Sections 4–5 give the reduction and identify the dependency. I have not independently verified every step of Friedman's interpretation, formally verified this argument, or established priority. In particular, Friedman's Lemma 5.33 already has closely related finite towers, and his later work studies finite greedy constructions on order-invariant graphs.

## 1. The bounded test

Use the same positive integer $d$ for word length and number of rounds. Put

$$
 b_0=d+1,\qquad b_{i+1}=b_i+d b_i^d,\qquad
 V=\{0,\ldots,b_d-1\}.
$$

A **rule** specifies which moves $x\to y$ between words of length $d$ are allowed. It must satisfy two conditions.

1. The largest letter strictly decreases, $\max y<\max x$.
2. Permission depends only on the relative order and ties among the $2d$ entries of the concatenation $xy$.

Equivalently replace the smallest distinct letter in $xy$ by 0, the next by 1, and so on. A rule is any set of the resulting patterns that satisfy condition 1. Every one of these patterns uses only the numbers $0,\ldots,2d-1$.

Choose a collection $D\subseteq V^d$ of available words and $d+1$ marks $H=\{e_0<\cdots<e_d\}\subseteq V$.

**Greedy update.** Process $D$ in increasing order of largest letter. Keep a word if it has no move to a word already kept. Otherwise discard it and record the lexicographically least kept word it can move to. Call the resulting map $f$, with $f(x)=x$ for kept words. Equal maxima do not interact. Lexicographic order compares the letters in their original positions, from left to right.

In equations the entire update is

$$
 f(x)=\operatorname{lexmin}\{y\in D:x\to y,\ f(y)=y\},
 \qquad \min\varnothing\text{ here means }x.
 \tag{1}
$$

We have $f(f(x))=f(x)$. The discarded positions are the winning positions of the normal-play game. They have a move to a kept position, which is losing.

**Replay.** Set $S_0=H$. For each $i=0,\ldots,d-1$, require $S_i^d\subseteq D$, and form

$$
 S_{i+1}=S_i\cup\bigcup_{x\in S_i^d}\operatorname{letters}(f(x)).
 \tag{2}
$$

The power $S_i^d$ allows arbitrary repetitions and any order. Each round permits mixing letters from all previous replies.

**Shift.** For $x\in S_{d-1}^d$ replace all occurrences of $e_j$ by $e_{j+1}$, for any $j<d$, provided $e_{j+1}$ is absent and every letter of $x$ above $e_j$ is marked. Call the new word $x'$. Require

$$
 \boxed{\quad f(x)=x\ \longleftrightarrow\ f(x')=x'.\quad}
 \tag{3}
$$

This is the only symmetry test. It compares one bit. The full replies need not agree. The presence of arbitrary smaller letters in (3) is essential to the argument.

**Assertion G.** For every $d\ge1$ and every rule, some $D,H$ pass the test.

The choice of $D,H$ is made separately for each rule. There are no unspecified infinite objects or searches in the test for a given $d$. One may enumerate rules, available words and mark sets. In particular, G is a $\Pi^0_1$ assertion in the usual primitive recursive presentation. The purely numerical bound on the alphabet comes from the number of letters one can see during replay.

## 2. Calibration

Let

$$
 T=\mathrm{ZFC}+\{\text{there is a }k\text{-subtle cardinal}: k=1,2,\ldots\}.
$$

Use a separate axiom for each standard $k$. Let $T^+$ use one axiom universally quantifying over the integers $k\ge1$ instead.

**Claim.** With the usual effective presentations,

$$
 \mathrm{ZFC}\vdash\bigl(\mathrm G\leftrightarrow\operatorname{Con}(T)\bigr).
 \tag{4}
$$

Moreover $T^+$ proves G. Assuming $T$ consistent, $T$ itself cannot prove G, though for each fixed standard $d$ it proves the test succeeds for all rules of that length.

For perspective one could compute the number of rules at each length for which the bounded search fails. G says this finite, computable integer is always zero. The search complexity is substantial. Already at $d=2$ there are 29 possible downward patterns, hence $2^{29}$ rules, and the general alphabet bound is 903.

## 3. The positive construction

Fix $d$. Work first on an uncountable regular cardinal $\lambda$ that is $d$-ineffable, available from the existence of a $(d+1)$-subtle cardinal by [1, Theorems 2.1–2.3]. For any regressive assignment $g:[\lambda]^d\to\mathcal P(\lambda)$, meaning $g(A)\subseteq\min A$, this gives a stationary $M$ with

$$
 g(A)\cap\min(A\cup B)=g(B)\cap\min(A\cup B)
 \quad(A,B\in[M]^d).
 \tag{5}
$$

We can intersect $M$ with any fixed closed unbounded subset of $\lambda$.

### A supply of interchangeable letters

Run (1) on all of $\lambda^d$. This is well-defined by recursion on the largest letter. Lexicographic order on a fixed finite power of a well-order is a well-order. Let $B$ be the set of kept words. No two members are linked by a move.

Here is a useful form of (5). For any finite coloring $c$ of $\lambda^d$, there is an unbounded set $M$ such that the following replacement preserves the color. Keep any lower parameters fixed and replace the remaining entries, all drawn from $M$ and above the parameters, by any other entries from $M$ of the same order type above those parameters. This allows ties and arbitrary positions.

To prove it, code finite tuples of ordinals below $\lambda$, with finite tags, injectively into $\lambda$. Take a club of infinite ordinals closed under the coding functions. For $A=\{a_1<\cdots<a_d\}$ put in $g(A)$ the codes below $a_1$ of the following data. Specify $m\le d$ positive, a pattern of slots using $a_1,\ldots,a_m$ in the upper positions, the actual lower parameters below $a_1$, and the resulting color. The specification includes where the lower entries go. Apply (5) and intersect with the club. Given any two increasing lists of $m$ upper letters from the resulting set, extend each to a $d$-set by appending larger elements. Codes involving their common lower parameters and finite tags are below both minima. Hence (5) gives the stated equality.

Apply this observation to the bit of membership in $B$. Choose $d+1$ marks in $M$. All shifts (3) are now valid, even with arbitrary lower parameters throughout $\lambda$.

### Compressing an infinite calculation to a bounded one

Compute (2) on the infinite order for just $d$ rounds. Clearly $|S_i|\le b_i$. Write $Q=S_{d-1}^d$ and take the finite domain

$$
 D=Q\cup f[Q].
$$

Its letters are in $S_d$. The greedy calculation on $D$ agrees with the original one on $Q$.

Indeed, a globally kept word has no move to another globally kept word. Every globally discarded word in $D$ lies in $Q$ and has its original least kept reply in $D$. Induction on the largest letter shows that the greedy bit on $D$ is the restriction of the global bit. The least replies on $Q$ are then unchanged too. Thus the very same replay and shift tests succeed. Compress the ordered alphabet to its ranks and embed it in $V$. All comparisons and lexicographic minima are preserved.

This argument explains the cutoff $b_d$. It is possible because the extra words kept for the last round are all fixed points. They do not themselves need any further successful replies.

### Why consistency already suffices

Let $G(d)$ denote the bounded assertion at dimension $d$. The argument just given is one uniform ZFC proof that existence of a $(d+1)$-subtle cardinal implies $G(d)$. Consequently there is a primitive recursive procedure taking a numeral $d$ to a $T$-proof of $G(\bar d)$, provably so in ZFC. It instantiates that proof and uses the corresponding axiom of the scheme.

If $G(d)$ failed, a finite calculation would certify its failure. ZFC proves uniformly that such a failure gives a $T$-proof of $\neg G(\bar d)$, by the standard verification of primitive recursive computations on numerals. Combining proofs would contradict $\operatorname{Con}(T)$. This proves the right-to-left direction of (4) in ZFC. The finite bound makes this proof-verification argument possible.

## 4. From finitely many shifts to the structure in Friedman's Lemma 5.34

Assume G in ZFC. Fix $k\ge2$ and any order-invariant relation $R$ on pairs of $k$-tuples such that $R(x,y)$ implies $\max x>\max y$. This is precisely the kind of rule permitted in §1.

For arbitrarily large $d\ge k$, simulate $R$ at length $d$ by padding each $k$-tuple with copies of its last entry. Allow moves only between padded words and only when their initial $k$-tuples satisfy $R$. Padding is an order-type condition and preserves lexicographic order and maxima. Write $x^*$ for a padded word. Take a passing instance at length $d$.

On the finite alphabet define a predicate $P(x)$ on $k$-tuples and a tuple-valued map $F(x)$. Set $P(x)$ true exactly when $x^*$ is not among the kept words. When $x^*\in D$, let $F(x)$ be the first $k$ entries of $f(x^*)$. Otherwise put $F(x)=x$.

For $x\in S_{d-1}^k$ we have

$$
 P(x)\quad\longleftrightarrow\quad
 \exists y\ \big(R(x,y)\land\neg P(y)\big).
 \tag{6}
$$

When $P(x)$ holds, $F(x)$ is the lexicographically least such $y$, and otherwise $F(x)=x$. This follows directly from (1) because $\neg P(y)$ means the padded word is present and kept. In particular a winning reply is an actual kept word. For every $i<d$, $F$ sends $S_i^k$ into $S_{i+1}^k$.

### Closing under terms

Use constants $e_0,e_1,\ldots$ and $k$ coordinate functions of $F$, along with $P$ and the order. A closed term of nesting depth $j$ using available marked constants evaluates inside $S_j$ for $j\le d$. Thus every fixed finite collection of such terms is evaluable inside the replay window for all sufficiently large $d$.

Apply compactness to the following requirements, using **ground instances** for the requirements on tuples. Equivalently, pass to an ultraproduct of the finite structures and restrict to the substructure generated by the marked constants.

- The order is linear, and the marked constants strictly increase.
- If $P(x)$ holds, then $R(x,F(x))$, $\neg P(F(x))$, and $F(x)\le_{\mathrm{lex}}y$ whenever $R(x,y)$ and $\neg P(y)$.
- If $\neg P(x)$ holds, then $F(x)=x$ and no $y$ satisfies $R(x,y)$ and $\neg P(y)$.
- $P$ agrees under each replacement (3) of a single marked letter, with any fixed smaller parameters and any fixed later marked entries other than the replacement letter.

For the last clause, specify the positions containing the changed constant, the positions occupied by each later marked constant, and terms for the lower parameters. The assertion is conditional on those parameters being smaller than the changed constant. This avoids any need for a predicate for the entire infinite set of constants. All instances in a finite fragment hold in one sufficiently large passing board, by (6) and (3). Constants beyond the available marks can be interpreted arbitrarily on that board because the fragment does not mention them. Using padded words leaves these conditions unchanged.

In the generated substructure the underlying linear order $A$ is countable and the marks $E=\{e_0<e_1<\cdots\}$ are cofinal. Each function value is bounded by the maximum of its arguments, so every term is bounded by a marked constant. The ground conditions now apply to all elements. In particular existential witnesses stay inside the substructure because they are named by the coordinate functions of $F$.

### A one-letter shift gives all upper replacements

Fix any finite list of lower parameters. Consider two lists of upper entries from $E$, of the same order type, all above the fixed parameters. Choose a fresh block of marks above both lists with one mark for each distinct upper value.

Move the greatest upper value to its target by single successor steps, keeping all its occurrences together. Then move the second greatest to its target, and continue from the top down. At no step is the next mark already occupied, since the higher values have been moved past the new target. All entries above the changed one are marked. Each step is therefore allowed. Both lists move to the same list without changing $P$.

We have obtained exactly the following properties.

1. $A$ is a countable linear order with an unbounded increasing $\omega$-sequence $E$.
2. $P\subseteq A^k$ satisfies (6), and the witness set on the right, whenever nonempty, has a lexicographic minimum.
3. $P$ is invariant under all upper replacements of marked entries of the same order type above fixed smaller parameters.

These imply [1, Lemma 5.34(i)–(vi)]. That lemma requires the recursion and least-witness property only for words whose maximum is marked. We obtained them on the whole generated structure. The resulting order need not be well-founded. The argument for least witnesses therefore matters.

## 5. The external lower bound

The set-theoretic step uses the rest of Friedman's 1998 paper [1]. Here is the precise dependency, since Theorem 5.91 states a result about a different hypothesis, his Proposition A.

In §5.3 Friedman calls a structure as above $R$-good. The construction following Lemma 5.34 uses the availability of such structures for arbitrary finite arities and downward order-invariant $R$. His choice of relations builds bounded comprehension and a least-element principle, using the kernel recursion to express negated existential tests. See in particular Lemmas 5.35–5.48. The subsequent interpretation gives a model of ZFC in Lemma 5.84 and the finite orders of subtlety in Lemma 5.90. The first implication in Theorem 5.91 then yields the consistency of $T$.

Thus the use of [1] here consists of substituting §4 for the derivation of Lemma 5.34 and using the downstream argument of §§5.3–5.8. There is no inference from the converse of Theorem 5.91. The reduction to the lemma is uniform in $k,R$ and takes place in ZFC. This proves the left-to-right direction of (4) using that published argument.

As a consequence, if $T$ is consistent then G is not provable in $T$, by the second incompleteness theorem. Each fixed case has a proof in $T$ by §3. An unprovability assertion here is about the single universal statement. I make no claim that mere consistency rules out a proof of its negation by an arithmetically unsound theory.

## 6. A single complex and a Boolean recursion

There is a version with a closer connection to face maps. At each dimension all rules are evaluated simultaneously on **the same finite ordered simplicial complex**.

A simplicial complex is a family of finite sets closed under taking subsets. Let $D$ consist of all words of length $d$ whose set of distinct letters is a face. In particular, every rearrangement, repetition or omission of letters that still gives a word of length $d$ is allowed on that face. No face of size greater than $d$ is needed.

Introduce one Boolean variable $z_\tau$ for each possible downward comparison pattern $\tau$. Assign to each word $x$ a Boolean function in these variables, recursively in increasing order of maximum.

$$
 \boxed{\quad
 P_x=\bigvee_{\substack{y\in D\\\max y<\max x}}
 \big(z_{\operatorname{type}(x,y)}\land\neg P_y\big).
 \quad}
 \tag{7}
$$

The empty disjunction is false. A valuation of the variables is just a rule. The bit $P_x$ is true exactly when $x$ is discarded for that rule. For every valuation where it is true, record the first $y$ in lexicographic order making a disjunct true. Otherwise the reply is $x$. This can be implemented entirely by finite truth tables.

Ask for $d+1$ marks and run (2) for $d$ rounds, adjoining the letters of **all** recorded replies simultaneously at each round. Every queried word must be available. Require $P_x=P_{x'}$ as Boolean functions under (3). One can even require this equality whenever both words are available in $D$, including outside the replay window.

Call the assertion for all $d$ **C**. Here the alphabet size is existential, with no imposed bound.

**Lower bound.** Fix a valuation. Its separate replay is contained in the simultaneous replay. Restrict to its own queried words $Q$ and their own replies $f[Q]$ as in §3. The same restriction argument works for any finite greedy domain, and the separate replay has at most $b_d$ letters. Thus C implies G in ZFC.

**Upper bound.** Work on $\lambda^d$ as in §3. Use the whole truth table of (7) as the finite color, choosing common marks by (5). Run the simultaneous replay on the full well-order for $d$ rounds. These rounds use finitely many letters since there are finitely many valuations.

Start with all the queries from these rounds. For each included word, also include all words on its support, and all first successful replies to those words over all valuations. Repeat this closure downwards. More precisely, treat the finitely many words on one support as a single batch. All successful replies lead to supports of strictly smaller maximum than the batch maximum. There are only finitely many child batches. The resulting trees are finite by finite branching and well-foundedness. The result is a finite domain $D$ closed under taking words on each support, as required for a complex.

For each valuation, induction on the maximum shows that its kept bits and first replies are preserved throughout $D$. A discarded word retained its globally first successful reply, and a kept word cannot gain a successful reply by restriction. Thus (7) is preserved as a Boolean function. Compressing the finite support into an initial segment of the integers gives the desired common complex.

Consequently

$$
 T^+\vdash\mathrm C,\qquad
 \mathrm{ZFC}\vdash (\mathrm C\Rightarrow\mathrm G)\land
 (\mathrm G\Rightarrow\operatorname{Con}(T)).
$$

C is a $\Pi^0_2$ statement in this presentation. The proof of finiteness of the simultaneous downward closure does not supply the numerical bound of §1. The separate pruning argument may delete words that another valuation needs. I have not proved C from $\operatorname{Con}(T)$ or obtained a reflection lower bound for C.


## 7. A rule that forces new letters

For $d\ge2$ let the only permitted moves be

$$
 (z,b,\ldots,b)\longrightarrow (w,\ldots,w),
 \qquad z<w<b.
$$

For this one rule the least possible alphabet size in the bounded test, allowing the alphabet to shrink, is exactly $d^2+2$.

**Lower bound.** All available diagonal words are kept. At round $t<d$, for each $1\le i<d$ let $z$ be the last letter of $S_t$ below $e_i$. The word $(z,e_{i+1},\ldots,e_{i+1})$ has the kept diagonal of $e_i$ as a reply option. By (3) the word with $e_i$ in place of $e_{i+1}$ is also discarded. Its reply supplies a fresh letter strictly between $z$ and $e_i$, so each of the first $d-1$ gaps gets at least $d$ new letters.

For the last gap apply (3) to the first position of $(e_{d-2},e_d,\ldots,e_d)$. This word is discarded because the diagonal of $e_{d-1}$ is available. Hence $(e_{d-1},e_d,\ldots,e_d)$ must have a reply in the last gap. In total there are at least $(d+1)+d(d-1)+1=d^2+2$ letters.

**Construction.** Use the full alphabet $0,\ldots,d^2+1$, all words, and

$$
 e_i=i(d+1)\ (0\le i<d),\qquad e_d=d^2+1.
$$

The indicated special word is discarded exactly when $b\ge z+2$, and then the first reply is the diagonal of $z+1$. Other words are kept. Each of the first $d-1$ gaps fills from the left by one letter per round. The final gap fills in the first round. This follows by induction since the only new letter from a first entry $z$ can be $z+1$, and when $z$ is the rightmost available point before a nonempty gap one can use the next mark as $b$.

At the last query round $S_{d-1}$ still omits the immediate predecessor of each mark $e_1,\ldots,e_{d-1}$. Raising the upper letter of a special word therefore preserves its discarded status. Raising the lower letter requires the upper letter to be marked, and all pairs of distinct marks have a gap of at least two. The move preserves order and ties, so other word shapes cause no problem. This proves the bound.

For $d=2$ the marks are $0,3,5$ and the successive sets are

$$
 \{0,3,5\},\qquad\{0,1,3,4,5\},\qquad
 \{0,1,2,3,4,5\}.
$$

The example explains both why feedback matters and why the symmetry test for G stops at $S_{d-1}$. If one checked every word on a full finite alphabet, the immediate predecessor of an interior mark would expose the gap. The sparse domain in C permits testing all available words without requiring all words on the alphabet.

### Computational checks

The companion program `greedy_replies.py` checks individual proposed instances of G. Run `python greedy_replies.py --test` to reproduce the cases $d=2,3$ of this example, along with 648 exhaustive checks of the restriction argument on words of length two over two letters and 100 further small randomized checks. These tests check finite bookkeeping. The consistency argument in §§3–5 is a mathematical proof relying on [1].

## 8. Scope and attribution

The theorem uses a finite game on words. Its connection with the previous deletion construction is the replacement of upper entries while fixing lower parameters, and the reuse of witness coordinates as new inputs. The proof takes a different route from increasing the height of a Goodstein-style calculation. The earlier two-coordinate antichain countdown has no such set-theoretic lower bound here.

Friedman's finite towers in Lemma 5.33 and the $R$-good structures in Lemma 5.34 are close predecessors. Later finite order-invariant graph formulations also combine independent sets, reductions and shifts [2,3]. The particular presentation here uses strict descent of the maximum, a uniquely determined greedy bit, first replies, and a one-letter shift. The shared-complex version evaluates every move pattern on a single support. I have not established whether these exact variations have appeared before.

The unprovability in (4) measures the difficulty of a universal finite assertion. In particular it gives no domination theorem for a search time. The alphabet bound $b_d$ even grows within a fixed-height exponential tower as a function of $d$. The independent statement says that the bounded search **always succeeds**. Neither result identifies a canonical sequence of single multiplication tables with the strength of the Laver period assertion.

## References

1. Harvey M. Friedman, [*Finite functions and the necessary use of large cardinals*](https://annals.math.princeton.edu/articles/13028), Annals of Mathematics 148 (1998), 803–893. [Full text](https://arxiv.org/abs/math/9811187). See Theorems 2.1–2.3, Lemmas 5.33–5.34, the definition of $R$-good before Lemma 5.35, Lemmas 5.47–5.48, Lemmas 5.84 and 5.90, and Theorem 5.91.
2. Harvey M. Friedman, [*Order Invariant Graphs and Finite Incompleteness*](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf), extended abstract, 2014. Related work on finite reductions and shifts.
3. Harvey M. Friedman, [*Computational Confirmation of Consistency*](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/SeqConsGraphs070318-1rwj9yv.pdf). Related work on finite greedy constructions. The proof above does not depend on the claims in [2] or [3].
