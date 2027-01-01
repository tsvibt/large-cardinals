> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-grid-and-path-windows, commit c7341864933b, path jobs/2026-12-28-measurable-grid/Grid-measurable-reflection.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# One extra square and a measurable cardinal

28 December 2026 · Research proof draft · No Lean verification

**Proposed theorem.** Let $T$ be ZFC with a measurable cardinal and $R(S)$ uniform arithmetic $\Sigma^0_1$ reflection, using a fixed universal halting predicate. I get over PA

$$ G^+\ \Longrightarrow\ R(T)\ \Longrightarrow\ G. $$

$G$ is the finite grid principle and $G^+$ adds one optional entry after the grid. ZFC with one measurable proves $G$, and one measurable with a Ramsey cardinal above it suffices for $G^+$. Thus if $T$ is consistent, PA cannot prove $G\to G^+$. Section 1 gives a simpler equivalent rule. Section 8 gives a further strengthening independent of the main argument in §§1–7 and 9.

For a graph formulation with no witness word, see the companion note *Path Windows*. It gives two direct finite reductions.

The main source is Martin’s [*Determinacy of Infinitely Long Games*, Exercise 5.3.4, pp. 270–272](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=271). Martin uses a club in $\omega_1$ and a tail filter on a countable ordinal in a proper class construction. Here every ordinal used inside the reversal has a countable code. The first game lets the challenger specify any coded height. A second game, with the first sequence as a real parameter, produces one height that works for all axioms together. A direct Power Set argument replaces condensation. There is no appeal to a weak-base theorem about sharps.

## 1. The game

Fix $N>k\ge1$. A board is an ordered list of entries. An entry reads three $N$-bit words $x,y,z$ and produces $N$ output bits. Bit $t$ depends only on prefixes through $t$. A 1 is a flash.

* First come pairs $(i,j)$ for $0\le i,j<N$, ordered by row then column. Even columns belong to A and odd to B. Entry $(i,j)$ is dark unless $i,j<t$.
* In $G^+$ there is one extra A entry with any table of this kind and no initial darkness requirement. Omit it in $G$.
* Last is a B entry that always flashes.

A bid is an entry with a choice of $z$. Start at $p_0=k$. In each round $s=1,\ldots,k$ proceed as follows.

1. Challenger supplies a new board. Keeper designates A or B for it and publishes a binding strategy for that side in the bit play $x_1,y_1,\ldots,x_N,y_N$, A writing $x$.
2. Challenger selects any board so far, a bit play consistent with its commitment and an opposing bid.
3. Keeper disputes the bid, recording its output as quiet, or beats it with a strictly earlier bid of the designated side, recording the latter output as live.
4. Keeper chooses $p_{s-1}<p_s\le N$. In this interval, open on the left and closed on the right, every strictly older live result must flash and every strictly older quiet result must stay dark.

For each $k$ must some $N$ let Keeper win? This is $\Pi^0_2$.

### A simpler rule with the same strength

Replace steps 3 and 4 by the following.

3. Keeper pairs the bid with a strictly earlier bid of the designated side, or with silence.
4. Keeper chooses the next cut. In this window, **each older opposing bid that flashes must have a partner that flashes**. The two flashes can occur at different times in that window.

Both words of each pair are fixed when the pair is made. Silence never flashes. For example the opponent might flash at times $4,8$ and the partner at $5,10$. The windows $(3,5]$ and $(5,10]$ work for this pair. Splitting the second at 9 fails.

Write $W$ for this rule, with or without the extra entry as appropriate. For either choice of board shape, writing the round count and horizon as arguments, PA proves
$$
G(k,N)\ \Longrightarrow\ W(k,N),\qquad
W(2k,N)\ \Longrightarrow\ G(k,N).
$$
For the first implication use silence on a dispute and the live response on a beat.

For the second, simulate two rounds per original round. In the first, obtain the new commitment and the pairing for the actual challenge. Let $w$ be the opposing output. In the second, register a board whose only active optional entry is $(0,0)$, flashing exactly at the ones of $w$ regardless of inputs. Challenge it immediately.

* If Keeper chooses B, challenge the first entry. It has no earlier partner, so $w$ must stay dark in every subsequent window. Dispute the original bid.
* If Keeper chooses A, challenge with the permanent B entry. Every subsequent window must see $w$ flash since all other A entries are dark. The first pairing must therefore supply a flashing earlier partner in every such window. Use that partner to beat the original bid.

Whenever another simulated round remains, a silent partner in the second case is impossible for a winning strategy. In the last original round one can always dispute. Output the second cut of each pair of rounds. Combining consecutive windows preserves both conclusions. The first real window also covers the initial gap between $k$ and $2k$, when there is nothing to inspect. This proves equivalence for the unbounded statements, with no infinitary argument.

### The infinite play used in the proof

In the infinite bit game the first successful entry wins. Success means some infinite $z$ gives unbounded flashes. Any analytic test coded by a tree has this form. Decode witness integers by blocks of zeros ending in 1. Flash at a terminator if the decoded prefix and corresponding play prefix belong to the tree. Blanking the first $\max(i,j)$ outputs on a square does not affect success.

For $G^+$, A wins at even columns or the extra test. B wins at odd columns or by default. We call B **I** and A **II** in Martin’s game. Ignore A's first bit so I makes the first meaningful move. For a putative I strategy fix that dummy bit. For a II strategy use the dummy it supplies.

## 2. The cut and its base

Let $D_+$ denote determinacy of the infinite bit games with arbitrary real-coded sequences of analytic tests indexed by $\omega^2+1$, followed by the B default. For each fixed arithmetic $\Pi^0_2$ sentence $\psi$ I use
$$
\Pi^1_1\text{-}\mathrm{CA}_0+D_+\vdash\psi
\quad\Longrightarrow\quad
\mathrm{PA}+G^+\vdash\psi. \tag{1}
$$
These are two-sorted first-order theories on the left. Arithmetic transfinite recursion (ATR) and comparison of coded well-orders are available under $\Pi^1_1$ comprehension.

**Growth.** At cut $m$ with at least four rounds left, put one potentially flashing table at $(0,0)$ and silence the other optional entries. At $t>m$ output
$$
[x_{m+1}=[i\le t]],\qquad i=\operatorname{val}(y_1\ldots y_m).
$$
Earlier output is zero. To test A challenge with the permanent bid, forcing a live answer at $(0,0)$ since another inspection remains. To test B challenge at $(0,0)$, forcing a dispute. Use filler registrations to revisit the board.

B is impossible. Two plays differing first at $x_{m+1}$ get the same $i$ and complementary results after $m$. A must reply 1 for $i=0$. If $i>0$ is its first zero reply on the $m$-bit inputs, play $i-1$ and $i$ in the first two rounds. Both later disjoint intervals would have to contain $i-1$. Thus A replies 1 everywhere. Playing the maximum $i$ in the first round forces the second cut to reach at least $2^m-1$. This specializes the [RW jump and fair history, §§3–4](../../rw/replay-windows/numerical-finitization.md).

**Fair history.** If the right side of (1) fails, take a countable nonstandard model with a counterexample $a$ to $\psi$. Use nonstandard $k>a$ and a winning finite strategy there. Externally run standardly many rounds. Dovetail all internal registrations and at each registration every internal opponent bit word and opposing bid. Interleave jumps. Every finite portion has a winning continuation. The initial segment $I$ of numbers below some cut contains $a$, has no last point and is closed under exponentiation. Use all restrictions of internal words to $I$ as sets.

Live outputs flash unboundedly in $I$ and quiet ones have bounded flashes. A live grid answer has both indices in $I$. Public strategies restrict since bit history addresses in $I$ lie in $I$. Simulation on representatives gives the same restricted play by first disagreement. A coded list of trees in this domain gives an internal board using its representative and defaults for out-of-range addresses. Lookups on the cut have elementary bounds. Before knowing that minima exist, we already have the property that **every successful opposing bid has a strictly earlier successful bid of the chosen side** on every compatible play.

Bounded comprehension and set induction follow by internal bounded computation and minimization on representatives. To obtain any relative halting set let B announce $n$ by the position of its first 1 and let A answer on the next bit. Use just $(0,0)$. Flash while waiting, then if the answer agrees with halting by the current time for input $n$ and the given oracle. The table is computed on internal representatives. B cannot win since one can play zeros until the announcement and then the correct bit. Stalling gives A a win. Canonical A answers give the jump. This yields $\mathrm{ACA}_0$ by finite iteration with parameters.

For analytic $E(n)$ use the first three entries successively testing
$$
(\text{answer 1 and }E(n)),\qquad E(n),\qquad \text{answer 0}.
$$
Make the first also succeed if B stalls. Silence all remaining optional tests. A wins exactly on a correct answer or a stall. This gives comprehension for projections of trees, hence $\Pi^1_1$ comprehension by arithmetical normal form and complementation. Now the set of successful indices exists and successive minima give the winner. The earlier-bid property gives $D_+$. The original counterexample survives by initiality, proving (1).

## 3. Martin’s boundedness argument without an uncountable set

Work inside the left-hand theory of (1). I plays a bit $b$ and both players write bits coding orders on subsets of $\mathbb N$, one per coordinate $(n,i)$ for each player. Use fixed recursive schedules, interleaving any extra tracks. At coordinate $(n,i)$ the test at $(n,2i)$ is that I's code is not a well-order. The next test at $(n,2i+1)$ says the same of II. This includes malformed codes. The first bad coordinate loses for its author, ties lost by I.

On good codes let $\rho_n$ be the supremum of the order types in row $n$ on both sides. Here is the specific substitute for a club that we need.

**Lemma.** Against a winning strategy for either side, above any given coded bound we can produce a coded increasing family of limit ordinals, with a segment of order type $\theta$ below a member $\theta$, followed by at least $\omega$ more members. Any coded increasing $\omega$-sequence of members is realizable as row suprema. All opponent side tracks, including $b$ and any extra order when the opponent is I, are free.

**Proof.** Given a well-order $X$, consider the strategy's output at a coordinate when all earlier opponent orders embed in $X$. For a II strategy include also the current opponent order in this condition. All such outputs are well-orders or the strategy loses at the first bad coordinate. The family of outputs over all coordinates is uniformly analytic in $X$ and the strategy. A single real can give the play, coordinate and all embeddings. When the required individual order types are bounded by $X$, simultaneous initial-segment embeddings can be constructed by ATR, comparing the disjoint list of orders with $X$ in parallel. For instance, assign to each element of $X$, in increasing order, the next unused least element in each input order if it exists. Later opponent orders and auxiliary tracks are unrestricted.

A bound $B(X)$ can be produced computably from these oracles. Take a relative recursive tree representing the analytic family. Add to each node a finite descent of the same length in the proposed output, requiring comparisons and domain membership as soon as the bits are available. The combined tree is well-founded. Its Kleene–Brouwer order bounds each represented order. Along a fixed witness every finite descent extends to a node with all further descent choices as children. Induction on the last element shows that the subtree order type including its root dominates the initial segment through that element. Add a point for strictness.

Append $B(X)$ and a copy of $\omega$ to $X$, repeatedly. The supremum of a block of $\omega$ such steps is good. Whenever the required opponent orders have a common bound strictly below this supremum, they fit into some stage, so the strategy's output is strictly below the supremum. This property is independent of the presentation chosen for the ordinal.

Begin with $X_0$ above the given bound and $\omega$. Form $X_{s+1}$ by extending $X_s$ with one whole block for each element of $X_s$ in order. The end-extension union has type $\theta$. The successive block endpoints below it have order type at least $\sup_s |X_s|=\theta$ and at most $\theta$. The point $\theta$ is itself good by the same argument. Append another $\omega$ blocks.

**Coding the iteration.** No choice scheme for sequences of reals is needed. For a well-order $D$ indexing blocks, use a tagged sum of pieces indexed by $(d,l)\in D\times\omega$ lexicographically. Each piece is $B$ of the entire earlier sum followed by $\omega$. A recursive oracle program for membership and comparison answers a query about the earlier sum by the initial input or a recursive query at a strictly earlier piece. Implement self-reference by the recursion theorem. Totality follows by arithmetic transfinite induction since the tree test and order comparison are total on arbitrary oracle codes. Verify well-foundedness by $\Pi^1_1$ induction on the index, using that a descent in a sum would stabilize in one piece. Thus a uniform program maps well-order codes to well-order codes relative to the strategy. Iterate on $s$ with end-extension tags, using ordinary induction for totality and $\Pi^1_1$ induction for well-foundedness. The union is coded by the stage tags. Explicit initial embeddings suffice if presentations change.

Choose the opponent orders in row $n$ cofinal in the prescribed $\rho_n$ and strictly below it. Earlier rows have the previous supremum as a bound, and only finitely many current-row codes enter a coordinate's hypothesis. Thus each strategy output is below $\rho_n$. All choices can be made on the common coded order by enumerating its initial segments. This proves the lemma. $\square$

## 4. What the extra square buys

Write $s=(\rho_n)$ for a strictly increasing sequence above the prescribed bound and $\kappa=\sup_n\rho_n$. Say a map $f:\kappa\to\kappa$ is **bad** if $f(\rho_n)<\rho_n$ eventually but $f(\rho_n)$ is not eventually constant. A test procedure can, given the coded sequence and an optional well-order of height $\delta$ supplied by I, select a bad map or report none. We use procedures meeting these conditions.

* On well-ordered inputs their computations have real certificates checked arithmetically and give a unique answer up to recoding. They are invariant under order isomorphism and changes of finitely many initial terms, including removing or inserting a finite prefix. Here the ordinal limit and common tail are identified.
* If a bad map is selected at one height, the same map is selected at all larger heights. For a procedure without the height input this clause is automatic.

The last A test gives II the win on malformed auxiliary order, failure of the sequence requirements, no selected map, or failure of the following test for the selected $f$:
$$
(\forall n)\ f(\rho_n)<\rho_n,\qquad
f(\rho_1)> f(\rho_0)\ \longleftrightarrow\ b=1. \tag{2}
$$
Thus I wins by default exactly on success in (2) with a selected map, on plays where all order requirements hold. The last A test is analytic. Ill-foundedness has a descending-sequence certificate. Otherwise one can exhibit codes for the row suprema, common limit and the procedure's computation verifying a loss for I. Order isomorphisms onto initial segments and the least upper bound checks are arithmetic in these witnesses. One may require the union of the embedded segments to cover the proposed supremum, so good input orders cannot give spurious larger ill-founded suprema. More explicitly, the range of each embedding is downward closed and well-ordered, and every point is in such a range, precluding a descent. No verdict is needed from this test if an earlier test has already succeeded.

**Claim.** For some coded $s$ above the bound the procedure returns none at every coded height.

Suppose first that I wins. Use §3, starting the sequence at $\theta$ and continuing along the next $\omega$ members. A selected bad map must exist. In every realization obtained by inserting, removing or replacing finitely many initial terms the selected map must be the same. The height may change but any two heights are comparable and selection persists upwards. If the opening bit is 0, there must be an adjacent increase along the sequence, since an eventually nonincreasing sequence of ordinals stabilizes. Start at that increase to contradict (2). If the bit is 1, put any two increasing members from the long segment through $\theta$ at the front and continue above $\theta$ with the same tail. The map is then strictly increasing and regressive on that entire segment. Its values on the $\theta$ earlier members must be cofinal in $\theta$, contradicting $f(\theta)<\theta$. This excludes I.

For a winning II strategy take any increasing sequence from the lemma. If a map is selected at some height, discard an initial segment to get strict regression everywhere, choose the opening bit to match the first comparison, and use that same auxiliary height. All these choices are available against II, a contradiction. This proves the claim.

**A useful consequence.** For an isomorphism- and tail-invariant well-ordered family of maps computed simultaneously with the indicated certificates, select its least bad member. We get a sequence along which every map in the family that is eventually regressive is eventually constant. The family must be specified before applying the claim. One cannot include arbitrary functions of the enumerated sequence, such as the map sending each term to its immediate predecessor on that sequence.

## 5. The first game supplies a measure up to any coded height

We describe a concrete substitute for $L[U]$. For a sequence $s$ with limit $\kappa$, use the external predicate
$$
U(x)\quad\Longleftrightarrow\quad x\subseteq\kappa\ \land\
(\exists m)(\forall n\ge m)\ \rho_n\in x.
$$
Take $M_0=\varnothing$, take unions at limits, and put
$$
M_{\alpha+1}=\operatorname{Def}(M_\alpha,\in,U,\prec).
$$
Here $\prec$ is the canonical ordering of the elements already constructed. Including it in the language makes Choice easy to verify. Each old element reappears as its own membership extension. The levels are transitive, have ordinals precisely below their heights, and $M_\alpha\in M_{\alpha+1}$.

**Coding and invariance.** Work via first-birth names. A name gives its birth step $\alpha$, a formula number and a finite list of earlier names for its parameters. Compare extensions on $M_\alpha$, discard old duplicates, and choose the least name for each new element. Order by birth step, natural number coding the whole finite term shape including formula numbers, then lexicographically by the finite tuple of ordinal labels in the term. Parameter names are already canonical. This well-orders the names. Fixed-length lexicographic powers are well-orders by $\Pi^1_1$ induction on length. A descent through the shape codes eventually stabilizes. Every element of $M_\gamma$ has a finite term with all ordinal labels below $\gamma$. Existence follows by induction on stages and concatenation of finite lists. All uses of “finite” here refer to the arithmetic of the ambient two-sorted theory.

Along any coded height compute the full satisfaction relation for each level by recursion on formula depth. Then compute subsets, duplicates, the canonical order and the predicate on new names. Ordinals can be tracked by the extensions consisting of all earlier ordinals. To evaluate $U$ on a name, check that its members are ordinals below $\kappa$ and that it contains all sufficiently late terms of $s$, using the ordinal identifications. Codes for the satisfaction and construction steps have arithmetical local checks. ATR on a sum of blocks of length $\omega$ with extra successor steps suffices. Induction gives uniqueness, compatibility under end extension, and invariance under isomorphism and finite tail change. This supplies the certificates required by §4, including for nonstandard formula numbers. No model of set theory is an input to the games.

At height $\delta$ use the least bad function $\kappa\to\kappa$ whose graph belongs to $M_\delta$, or none. We may report none for $\delta\le\kappa+\omega$. A graph is recognized by its actual pairs of coded ordinals, independently of the truth of any set axioms at that level. The canonical order is by birth first, so selection is persistent. Apply §4 above $\omega$. Fix the resulting $s,\kappa,U$. We have
$$
\boxed{\text{For every coded }\delta,\quad
f:\kappa\to\kappa,\ f\in M_\delta,\ f(\rho_n)<\rho_n\text{ eventually}
\ \Longrightarrow\ f(\rho_n)\text{ eventually constant}.} \tag{3}
$$
The qualification on small heights disappears by extending the height. This statement is about one sequence and all coded heights. It does not assert a single real containing all levels.

## 6. The second game supplies a height satisfying ZFC

Use the first game's real $s$ as a fixed parameter. Apply §4 again, with bound above $\kappa+\omega$, now to a sequence $t=(\beta_m)$ with limit $\lambda$. Construct $M=M_\lambda$ from the **old** predicate $U$. The new sequence does not enter the construction of the levels. Here is the family of maps for this application, specified for every candidate $t$ in advance.

Use an auxiliary structure on the coded order $\lambda$, the natural numbers, $M$ and their finite tuples. Include arithmetic, the order, levels, canonical names with their shapes and ordinal labels, membership, $U$, $\prec$, and the satisfaction relations of $M$ and its levels in the original language. Domain elements can all be named by a natural number and a finite tuple in $\lambda$. The natural number records the sorts, shape, numerical data and tuple length. **The addresses in a particular presentation of the order are not available.** In this auxiliary language allow a quantifier
$$
D\gamma\ \varphi(\gamma)\quad\Longleftrightarrow\quad
(\exists r)(\forall m\ge r)\ \varphi(\beta_m).
$$
Thus only eventual truth is visible. In particular there is no symbol for $m\mapsto\beta_m$. For the optional strengthening in §8 include also the specific table defined there before evaluating auxiliary formulas.

Compute truth of all these auxiliary formulas by arithmetic recursion on syntactic depth, using $t$ externally at a $D$ step. The satisfaction predicates in the structure apply only to the original language. No truth predicate for this auxiliary language occurs in itself. These checks have arithmetic certificates and the results are invariant under finite changes of the prefix and under recoding, by induction on depth. Enumerate all definitions of total functions $\lambda\to\lambda$ with parameters, ordered by natural code including the shape of the parameter names and then by lexicographic ordinal labels of the specified length. Select the first bad function if any. This procedure ignores the auxiliary height. Section 4 gives one $t$ such that
$$
\boxed{f:\lambda\to\lambda\ \text{auxiliary definable with parameters},\quad
f(\beta_m)<\beta_m\text{ eventually}
\ \Longrightarrow\ f(\beta_m)\text{ eventually constant}.} \tag{4}
$$

**Stabilization.** Every such property of $\beta$ has eventually fixed truth on $t$, by its $0,1$ indicator. If a definable choice made at $\beta$ has a natural tag and a finite tuple of labels below $\beta$, these data eventually stabilize. First stabilize the tag including the length, then each coordinate, using arithmetic induction for a common tail. This applies to parameters in $M_\beta$ by the name construction. Choices can be totalized by a fixed default. The induction uses coded truth and works for internal finite lengths.

**Elementary levels.** Eventually along $t$,
$$ M_{\beta_m}\prec_{\rm el} M $$
in the original expanded language. Otherwise cofinally often there is an existential formula with parameters from $M_\beta$ true in $M$ and having no witness in $M_\beta$ as evaluated in $M$. This failure is an auxiliary property, so it holds eventually. Choose the first such formula and parameter names. Stabilization fixes both. A witness in $M$ occurs at a bounded level, a contradiction. This is the Tarski–Vaught test, applied by induction on formula depth, simultaneously for all formula numbers.

**Separation and Replacement.** Given parameters and a set $a$, choose such an elementary level containing them. Subsets defined by separation are formed at its next step. For a functional relation on $a$ in $M$, each value belongs to that elementary level by elementarity and uniqueness. The range is therefore formed at the next step as well. This works for the expanded language. Transitivity, extensionality, foundation, pairing, union and infinity follow from the hierarchy and $\lambda>\kappa+\omega$. For instance the least birth stage of a member witnesses foundation. Choice follows by taking $\prec$-least members and using expanded replacement.

**Power Set.** Fix $a\in M$. Suppose the subsets of $a$ belonging to $M$ occur at unbounded stages. For each $\beta<\lambda$ let $b_\beta$ be the $\prec$-least such subset outside $M_\beta$. Form the auxiliary predicate on $a$
$$ x\in b_* \quad\Longleftrightarrow\quad D\gamma\ (x\in b_\gamma). $$
Each bit stabilizes, by (4). We do not need $b_*$ to belong to $M$. If some $b_\beta$ equals $b_*$, that particular set belongs to a bounded level, so no sufficiently late $b_\gamma$ equals it. Consequently for all large $\beta$ choose the least $x\in a$ witnessing disagreement between $b_\beta$ and $b_*$. This is an auxiliary definition. The name of $x$ is below $\beta$ since $a$ is old. Stabilization fixes the discrepancy at a single $x$, contradicting stabilization of that bit. Thus all the subsets in question belong to some one level, and defining their collection at the next step gives the power set in $M$.

**The measure is a set.** By separation with $U$ on the internal power set of $\kappa$, $M$ contains
$$ \mu=\{x\in\mathcal P^M(\kappa):U(x)\}. $$
For $x\subseteq\kappa$ in $M$, its characteristic function belongs to $M$ and (3) makes the bit eventually constant on $s$. Thus exactly one of $x$ and its complement lies in $\mu$. The tail condition gives finite intersection closure and omits bounded sets. For a sequence of members of $\mu$ in $M$ of length $\eta<\kappa$, suppose the intersection is outside $\mu$. Its complement contains a tail. Send each missed point to the least index at which it is missed, using zero elsewhere. This is a function in $M$ and regressive on a tail, so by (3) some fixed member misses a tail, impossible. Thus $\mu$ is $\kappa$-complete. In particular in $M$ no smaller ordinal can enumerate $\kappa$, by considering complements of singletons. As $\kappa>\omega$, it is an uncountable cardinal there. The same argument using (3) on any regressive function on a measure-one set gives normality.

## 7. From a coded structure to arithmetic reflection

All the above takes place inside $\Pi^1_1$-$\mathrm{CA}_0+D_+$. The coded relation of satisfaction in $M$ covers every internal formula, and the arguments for separation and replacement apply uniformly to their codes. Therefore the structure satisfies every axiom recognized by the arithmetic axiom predicate of $T$. Induction on a coded proof with the satisfaction relation as a parameter gives soundness for every proof code in this arithmetic, even in a nonstandard cut. For logic with free variables use validity under all assignments, with the usual substitution lemma by induction on formulas.

The ordinal $\omega$ in the structure is the copy of the ambient number sort constructed in the levels. The map sending $n$ to the name for the finite ordinal $n$ is coded and onto that ordinal by construction. Addition, multiplication and the fixed computation predicate agree by arithmetic induction. Applying soundness to the fixed arithmetic assertion that a machine halts gives
$$
R(T)\ \equiv\ \forall e,p\ \exists r\
\bigl(\neg\operatorname{Proof}_{T}(p,\ulcorner\text{machine }\dot e\text{ halts}\urcorner)
\ \lor\ \operatorname{HaltBy}(e,r)\bigr).
$$
Use the usual effective translation of arithmetic into set theory. This is a single arithmetic $\Pi^0_2$ assertion, so (1) applies. This use of the two games needs neither an externally well-founded model from a nonstandard cut nor an appeal to correctness about arbitrary reals.

## 8. An extra lower bound

The proof yields more than one measurable. Here is a separate extension, with its own additional check on the second selector. Let $T^*$ add to $T$ the assertion that arbitrarily high strongly inaccessible $\beta$ satisfy
$$
\forall n\ge 1\ \forall c:[\beta]^n\to 2\
\exists H\subseteq\beta\quad
H\text{ stationary in }\beta\ \land\ c\text{ constant on }[H]^n .
$$
Here $n$ ranges over the natural numbers. The stationary set may depend on $c$ and $n$. The claim is $G^+\to R(T^*)$ over PA. The strong inaccessibility part needs no change to §6.

**Regular cardinals.** If cofinally often on $t$ an ordinal $\beta$ fails to be a regular cardinal in $M$, this happens eventually by (4). Choose canonically in $M$ a cofinal map $h_\beta:\eta_\beta\to\beta$ for some $\eta_\beta<\beta$. The ordinals on $t$ are limits. By (4) the domains stabilize at some $\eta$. For every $i<\eta$ the values $h_\beta(i)$ eventually stabilize at $g(i)$ by (4), defining $g$ by $D$. Throughout, use default values off the relevant tail. The range of $g$ is bounded below $\lambda$. Otherwise for late $\beta$ take the least $i<\eta$ with $g(i)>\beta$. This regressive choice would stabilize, an impossibility. Fix a strict bound $\nu<\lambda$. Eventually the least $i$ with $h_\beta(i)>\nu$ would also stabilize, contradicting the definition of $g$.

Failure of strong limit would likewise give a stabilizing $\alpha<\beta$ with $M$ computing $2^{|\alpha|}\ge\beta$. The single cardinal in $M$ on the left is bounded below $\lambda$. Thus eventually on $t$ the ordinals are strongly inaccessible in $M$.

**A table specified in advance.** For every candidate $t$ in §6 use the following triangular array. For each $n\ge1$ and $\delta<\lambda$, take the $\prec$-first counterexample coloring of arity $n$ on $\delta$ according to $M$ if $\delta$ is strongly inaccessible there and such a coloring exists. Use the zero coloring otherwise, including whenever a purported coloring is malformed. Denote its bit on $\vec\xi$ by $F^n_{n+1}(\vec\xi,\delta)$. For $j=n,n-1,\ldots,0$ put
$$
F^n_j(\vec\xi)=1\quad\Longleftrightarrow\quad
D\delta\ \bigl(F^n_{j+1}(\vec\xi,\delta)=1\bigr).
$$
Arguments are increasing tuples of length $j$, with a zero default off domain. The empty tuple is allowed. Codes at the top layer use original satisfaction, with finite tuples interpreted in $M$ when available. Use zero if a tuple has no internal code. In the final model all such codes exist by induction using pairing and union. This table for all $n$ is computed by arithmetic recursion on the number of steps back from the top. It is invariant under recoding and initial changes of $t$, by the same induction. Include it as one predicate in the auxiliary language before applying §4, as allowed in §6.

**Coherence.** Say that $\gamma\in H_n$ when for all $j\le n$ and all increasing $\vec\xi$ of length $j$ below $\gamma$,
$$
F^n_{j+1}(\vec\xi,\gamma)=F^n_j(\vec\xi).
$$
Eventually on $t$ this holds for every $n$ at once. Otherwise the first failing $n,j,\vec\xi$ would stabilize by (4). For that fixed tuple the bit on the left stabilizes by (4) and its eventual value is exactly the right side, a contradiction.

For such a late $\beta$ on $t$, $H_n\cap\beta$ belongs to $M$ for each $n$. Indeed, take $n+1$ later good points on $t$. For each $j\le n$ append $n+1-j$ of them in increasing order to the input tuple below $\beta$. Coherence at those points reduces evaluation of the top coloring back to $F^n_j$. Thus each restricted table is a section of an actual coloring in $M$ or a constant zero. All the finitely many colorings, points and flags needed for a fixed $n$ form a tuple in $M$ by arithmetic induction on coded finite lists. Separation in $M$ now computes $H_n\cap\beta$. Coherence at $\beta$, then at successively smaller members of any $n$-tuple from $H_n\cap\beta$, makes the chosen coloring at $\beta$ constant there, with value $F^n_0$.

**Stationarity.** Suppose cofinally often on $t$ some $H_n\cap\beta$ misses a club of $\beta$ in $M$. The least such $n$ stabilizes. Fix it. Choose the first such club $C_\beta$ in $M$ when possible and use all of $\beta$ as a default. Define
$$ C=\{\xi<\lambda:D\delta\ (\xi\in C_\delta)\}. $$
Eventually $C_\beta=C\cap\beta$ on $t$. Otherwise the least discrepancy below $\beta$ would stabilize, contrary to stabilization of its membership bit. For two sufficiently late points $\beta<\beta'$ of $t$, the club $C_{\beta'}$ therefore has unbounded intersection with $\beta$. Closure gives $\beta\in C_{\beta'}$. But $\beta\in H_n$, a contradiction. Closure and unboundedness here just quantify over ordinals in the indicated segment, so the coded and internal checks agree.

Consequently no chosen counterexample at any arity exists at late points. This proves $M\models T^*$, and §7 gives the claimed reflection. This argument uses separate finite arities. It does not give a single homogeneous set for all finite arities.

## 9. Upper bounds and strictness

In the infinite game complementary success sets are coanalytic. The parity of the first failure in this list determines the payoff. In [Martin, Theorem 5.2.32, p. 253](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=254) odd is winning, and no failure has the parity of the length. For $G$ the B payoff is represented by the grid followed by a never-successful even position, letting no failure have odd parity at length $\omega^2+1$. For A shift the parity within every row by a dummy never-successful test and force a failure at the even endpoint, awarding the default to the other player. For $G^+$ the B payoff at length $\omega^2+1$ already has the correct even extra position and odd default. For A shift within each row, put a dummy at the even endpoint and move the extra test to odd, followed by an always-successful even default. Pad after this forced failure. Thus length $\omega^2+1$ suffices for $G$ and $\omega^2\cdot2+1$ for $G^+$. One measurable and two measurables respectively suffice. For the longer representation of B in the plus case force failure at the odd position immediately after the extra entry, then pad. Both polarities are needed in this application of the theorem.

**A sharper upper bound.** A measurable $\kappa$ and a Ramsey cardinal $\theta>\kappa$ suffice for $G^+$. Use [Martin, Theorem 5.3.12, pp. 266–267](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=267) with $\alpha=1$ and the countable game tree size $\aleph_0$. Its conclusion covers all lengths below $\omega^2\cdot2$, in particular the B representation of length $\omega^2+1$ or the A representation with two further positions described above. Here is why its hypotheses hold.

Fix any real $a$. Take $V_\theta$, with constants for $a,\kappa$, and a normal measure on $\kappa$, and Skolemize using a well-order. This is a countable language. Use the usual Ramsey partition property $\theta\to(\theta)^{<\omega}_2$ and inaccessibility of a Ramsey cardinal. There is a set of $\theta$ ordinal indiscernibles for this expansion. In detail, assign every formula a different positive arity at least as large as its number of free variables, and color tuples of that arity by the truth of the formula on the required initial coordinates. Homogeneity simultaneously for all arities works since finite tuples can be extended within the homogeneous set.

Stretch this order of indiscernibles to the ordinals. Take Skolem terms on finite increasing tuples of ordinal indices. Evaluate equality, membership and formulas by realizing the finite order pattern on the original indiscernibles. This is well-defined by indiscernibility, and the Skolem functions give the existential step of the truth lemma. Representatives can be chosen by least maximum index, then term code and lexicographic indices. The structure is well-founded since a countable descent would use just countably many indices, whose order embeds into the original indiscernibles, giving a descent in $V_\theta$.

For set-likeness, fix a term $b$ and a predecessor term $d\in b$. Keep the indices of $b$ and those of $d$ up through the last index of $b$ fixed. For a constant $b$ keep no indices fixed. In an original realization, replace the remaining tuple of indices of $d$ by $\theta$ many successive disjoint tuples above the fixed part. All values belong to the same set in $V_\theta$, of size less than $\theta$. Thus two values coincide. Indiscernibility makes any two such separated tuples give equal values, and comparison with a common later tuple removes the separation condition. This transfers to the stretched order. It follows that every predecessor has a representative using only bounded indices, by replacing its tail with the first required number of indices above the fixed part. Thus the predecessor collection is a set.

Collapse to a transitive proper class model of ZFC. The indiscernibles are ordinals forming a proper class, the real $a$ is unchanged since all natural numbers are fixed, and the model has a measurable above $\omega$. This supplies the hypotheses of Theorem 5.3.12 for each $a$. The argument is an ordinary use of indiscernibles, external to the weak-base lower bound. The upper bound uses one simultaneous homogeneous set for a coloring on all finite tuples. The lower conclusion of §8 gives stationary homogeneous sets separately by arity. These are different quantifiers and no equivalence is asserted.

To get finite bounds, suppose Challenger wins at unbounded horizons for fixed $k$. Take those strategies. By repeated subsequences the first boards stabilize on every fixed finite set of entries and prefixes. Use truncations of a winning bit strategy for the limiting board. The challenges have a convergent subsequence for the chosen board, bit play and bid word. For entries either take a constant entry or indices with $\max(i,j)$ tending to infinity. In the latter case all fixed output prefixes tend to zero by the delay rule, so dispute. With a constant entry dispute a finitely flashing bid, or use an earlier successful bid and truncate its witness. Fixed earlier entries remain earlier eventually. Choose a fixed cut beyond the last flashes of all limiting quiet results including the newest, and beyond a fresh flash of every older live result. Each required inspection now holds eventually. Continue on that subsequence, also stabilizing each new board, through the fixed $k$ rounds. This contradicts the opposing finite strategies.

Since $T$ proves the fixed $\Pi^0_2$ sentence $G$, PA proves $R(T)\to G$ by building, from any $k$, a $T$-proof that search for its winning horizon halts. If $T$ is consistent it cannot prove $G^+$ by §7 and Gödel's second incompleteness theorem. So neither can $\mathrm{PA}+G$. Even the inaccessibility part of §8 gives more. $T^*$ proves $R(T)$ via a rank above the measurable cut at an inaccessible. If $T^*$ is consistent, $\mathrm{PA}+R(T)$ cannot prove $G^+$ either.

**What this settles if the arguments hold.** The extra entry has a strict effect, with all other rules fixed. Its last analytic test can inspect an entire hierarchy built after all orders have passed the grid. Its deletion still allows one measurable as an upper bound. The endpoints do not identify the precise strength of either game. The main checks worth independent scrutiny are the uniform boundedness iteration in §3 and the arithmetic certification of the selectors in §§4–6. The extension in §8 is separable from that audit. The game remains a variant of Replay Windows, and the arbitrary choice of new boards is a cost in simplicity. The set-theoretic models occur only in the lower-bound proof.
