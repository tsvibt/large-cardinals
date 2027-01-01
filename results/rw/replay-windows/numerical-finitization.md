> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/numerical-finitization.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped; working-process remarks restated or cut. Not peer reviewed.

# A numerical finitization of projective determinacy

> **Update.** This is the main mathematical reference for the registration game. The [overview](README.md) supersedes the project recommendation below. See the [proof guide](lean-handoff.md) for the formalization targets.

27 December 2026 · Research note for further investigation · Proofs in draft

**Can one finite schedule test recurrent behavior in many games, including games supplied after earlier strategies have been disclosed?** The schedule is built during play. Each new inspection has to work for every result already on the record.

The proposed answer is an arithmetic scheme. Write $T$ for full second-order arithmetic with projective determinacy (PD), allowing real parameters. The main claim for review is

$$
\operatorname{Th}_{\Pi^0_2}\bigl(\mathrm{PA}+\{Q_d:d\in\mathbb N\}\bigr)
=
\operatorname{Th}_{\Pi^0_2}(T).
\tag{1}
$$

Here $d$ counts moves made a whole word at a time. Each $Q_d$ has a primitive recursive finite test and a single numerical size bound to find for each number of rounds. Equation (1) concerns the consequences of all the fixed-depth sentences together. The strength of their universal closure is a separate question.

**Project status.** Keep this as a side result about determinacy. The opponent can request arbitrary predicates during the contest. This is a serious objection under the [project criteria](../../../method/criteria.md), even though the only score is a test for bits in an interval. The [audit, §§2–3](replay-windows-audit.md) gives a finite simulation by the original [Replay Windows](replay-windows.md) operation and explains why its output feedback does little to constrain these requests. The proof below works directly with the simpler formulation, independently of that simulation.

## 1. The finite contest

Fix $k\ge1$, $d\ge0$, $N>k$. Each word has $N$ bits, numbered from 1. A **table** $P$ takes words $x,y,z_1,\ldots,z_d$ and returns a word $r$. Its bit $r_t$ depends only on the first $t$ columns of input bits. Equivalently, label every nonroot node of the tree of height $N$ on the alphabet $\{0,1\}^{d+2}$ by one bit. Read the labels down the path specified by the inputs.

The two sides of a table are A and B. They write $x,y$ in the order $x_1,y_1,\ldots,x_N,y_N$, A writing $x$. Then they write $z_1,\ldots,z_d$ in order, one whole word per move, alternating from A. Every move is visible. Only the table itself has the column restriction.

The players in the contest are Keeper and Challenger. Begin with no tables and $t_0=k$. Round $j$ has three steps.

1. **Register.** Challenger supplies any table. Keeper publicly chooses A or B and a strategy for that side's bit moves. These choices persist for this registration. A repeated table can have a different registration.
2. **Play or replay.** Challenger selects any registration, including the new one, and supplies any bit play compatible with its strategy. On the whole-word moves Keeper plays the registered side and Challenger the other. Alternatively, Challenger can resume any previous play just before any whole-word move, keeping its registration and the entire prefix already played. Complete the remaining moves in the same roles. Every old prefix stays available. Append the output word as a row, marked A or B according to the registration played.
3. **Inspect.** Keeper chooses $t_{j-1}<t_j\le N$. On every row from a **strictly earlier** round, the interval $(t_{j-1},t_j]$ must contain at least one 1 for A, and no 1 for B.

Keeper wins by completing $k$ rounds. Denote the existence of a winning strategy by $q(d,k,N)$. Finite backward induction decides this predicate. The objects in one move have primitive recursive bounds on their codes, and the number of moves along a branch is bounded in $k,d$ when bit plays are supplied as words.

$$
 Q_d\equiv\forall k\ge1\ \exists N>k\ q(d,k,N),
 \qquad Q\equiv\forall k\ge1\ \exists N>k\ q(k,k,N).
$$

**Example.** At $k=3,N=6,d=1$ suppose the first table returns all ones when $(z_1)_1=y_1$ and all zeros otherwise. Keeper chooses A and copies $y_1$ in the word move. Register a constant-zero table next and choose B. If the two plays so far use these two tables in order, cuts 4 and 5 work. Round 3 can replay the first play before its word move. At cut 6 the first row has a 1 and the second has a 0 as required. This is an example history. A different first table giving a single 1 at position 5 defeats Keeper at these sizes, since the cuts are forced and neither label fits the two inspections.

Three features matter immediately.

* If the cuts were announced before the tables, Challenger could put the first output's sole 1 in the second interval. For $k\ge3$, neither side survives intervals two and three.
* If the newborn row were inspected immediately, a sole 1 at $k+1$ defeats both sides for $k\ge2$.
* Separate schedules for each row would lose the common time domain in §4. Replay keeps a particular witness fixed while different later choices test it.

## 2. From determinacy to a uniform finite bound

Use the two-sorted first-order axiomatization $Z_2$ with full comprehension and induction. For $T$, add determinacy of bit games for each formula payoff with number and set parameters. These are the boldface projective games. Integer games can be encoded by unary blocks with dummy moves for the inactive side, making failure to terminate one's block a loss. In the opposite direction penalize the first illegal integer move in a bit game.

**Claim.** For each standard $d$, $T\vdash Q_d$.

Temporarily allow infinite words and tables, with ordinary integer inspection times. For each new table choose a winning public bit strategy for one side of the game in which A wants

$$
 \exists z_1\ \forall z_2\ \exists z_3\ \cdots \mathcal Q_d z_d\
 \operatorname{Inf}(P(x,y,z_1,\ldots,z_d)),
 \qquad
 \operatorname{Inf}(r)\equiv \forall m\,\exists t>m\ (r_t=1).
 \tag{2}
$$

Use no word quantifiers at $d=0$. For A maintain the remaining formula, and for B its negation with quantifiers dualized. Keeper's word moves are existential in the chosen polarity. Challenger's word moves are universal. Therefore every prefix saved for replay retains a true residual formula. Every completed A row flashes unboundedly often, while every B row has bounded flashes. Choose the cut past all flashes of every B row, including the new one, and past a fresh flash on each older A row.

**Why a finite horizon exists.** The choice of a whole word above can be discontinuous. To avoid any uniform continuity assumption, evaluate the remaining finite contest separately at each horizon.

Take an infinite-coded partial history. For each $N$ above $k$ and covering the existing cuts, truncate the data to size $N$. Record whether Keeper loses the remaining finite minimax test. Include the outcomes of earlier inspections. This failure condition is clopen in the data, because only finitely many bits are used. It decreases with $N$. A winning strategy for the smaller horizon still works at the larger one by projecting Challenger's choices, extending Keeper's choices arbitrarily beyond the old horizon, matching saved occurrences by their indices, and retaining the same cuts.

Call a history bad if failure holds at every admissible horizon.

* Before a Keeper move, every fixed extension of a bad history is bad. A success at any horizon of that extension would already give a success before the move. For a cut, consider horizons covering the proposed integer.
* Before a Challenger move, some extension is bad. The failure sets for that move form nested nonempty clopen sets in a compact space. Registrations use the product space of binary tree labels. Other choices use a finite menu of occurrences and possibly a binary word. For a public play the word supplies the free opponent bits. Every finite choice extends. Weak König's lemma gives a common point.

If no $N$ worked, the empty history would be bad. Maintain badness while following the infinite prescription on Keeper moves. At the end all inspections have succeeded and some finite horizon covers them, a contradiction.

For the internal $Z_2$ argument, code a finite list of reals by columns of one real. Badness is arithmetic in a coded history. For fixed $d$ there are only $d+1$ residual formulas for each polarity. Induct on completed rounds for the existence of a coded history with badness, the prescribed winning strategies and residual formulas, and the inspection invariant. The common bound on a finite list of required times follows by induction as well. This handles nonstandard $k$ within the proof. There is no need to collect a winning strategy for every real into a single function.

## 3. Four rounds force a jump

Here is a useful finite lemma specific to the fresh-table formulation. It will ensure that the common time domain has enough room for elementary coding.

**Lemma.** At a cut $m$ with at least four rounds left, any winning Keeper strategy admits a two-round challenge after which the cut is at least $2^m-1$. This holds for every $d$, even if all word moves are ignored.

Register the table with zeros through time $m$ and, for $t>m$, output
$$
 [x_{m+1}=[i\le t]],\qquad
 i=\operatorname{val}(y_1\ldots y_m).
$$
Brackets denote Boolean values. Leading zeros are allowed. The response bit comes after the integer is fixed. At least four cuts remain, so position $m+1$ exists. In later rounds register arbitrary dummy tables as needed and keep using this one.

If Keeper chose B, supply two A words agreeing through $m$ and differing at $m+1$, one in each of the first two rounds of the block. They induce the same $i$. The rows are complementary after $m$ and cannot both be quiet in round three.

For A let $h(i)$ be its response to the $m$ digits of $i$ padded by zeros. If $h(0)=0$, that row loses its first inspection. Otherwise, if $i$ is the first zero of $h$, supply $i-1$ and $i$ in the first two rounds. Each interval checking both rows must meet $[i-1,\infty)$ and $(-\infty,i)$. Such an integer interval contains $i-1$. Rounds three and four cannot both do that.

Thus $h$ is constantly 1. Supply $2^m-1$ in the first round. The second cut must reach that value. The four-round assumption rules out the other policies, while the actual jump uses only two rounds.

In particular, with $f(m)=2^m-1$ and $s=\lfloor(k-2)/2\rfloor$ for $k\ge 2$, iteration yields
$$
 q(d,k,N)\ \Longrightarrow\ N\ge f^{\circ s}(k)+k-2s.
$$
This growth is already present at $d=0$, whose upper proof only needs Borel determinacy. Growth alone does not establish the large-cardinal lower bound.

## 4. From finite inspections back to projective games

Let $M$ be a countable nonstandard model of PA with $Q_d$ for one standard $d$. Fix any nonstandard $k$ and use $Q_d$ inside $M$ to choose $N$ and a winning strategy. A word or table called internal below is an object of $M$.

### One fair history

Externally run the strategy for standardly many rounds. Each standard finite history is internal and still has a winning continuation. Require the following tasks eventually to be performed.

* Register every internal causal table.
* At every registration run every internal opponent word through its permanent bit strategy.
* At every saved prefix just before a Challenger word move, resume with every internal next word.

Enumerate the internal objects externally. Dovetail the obligations by creation round, occurrence and index, completing each play with arbitrary remaining Challenger moves. Each task takes at most one round, with dummy registrations or plays when needed. After each task insert a two-round jump from §3. There are always at least four rounds left during this external run. Obligations created by the jumps also enter the enumeration.

Write $t_j$ for the resulting cuts and form
$$
 I=\{a\in M:\ a\le t_j\text{ for some standard }j\}.
$$
This initial segment contains $k$, lies below $N$ and has no last number. After any $a\in I$ some jump begins at $m\ge a$, reaches $2^m-1$, and is followed by another strict increase. Hence $2^a\in I$. We have closure under all elementary coding operations. Every row on this history is evaluated on the **same** $I$. An A row has unbounded hits there, by all later inspections. A B row has no hits there beyond its birth cut.

### Interpreting the saved plays

Use the arithmetic of $I$ and the set domain $\mathcal S$ of all restrictions of internal words to $I$, with position $a+1$ coding membership of $a$. Bounded arithmetic with these parameters is absolute by initiality. Bounded comprehension follows by computing on representatives, filling unused positions arbitrarily. Set induction holds because a first failure below a specified counterexample in $I$ can be found inside $M$.

The strategy bit for a history of length $n\in I$ has address bounded by a fixed exponential in $n$, hence in $I$. Restrict an internal strategy array by retaining its first $N$ addresses, with padding if needed. Running it on a representative of an opponent word gives the correct restricted play. A first disagreement below any given position of $I$ would be found by internal minimization and would violate the strategy. The same address bound works for tables of fixed arity. A table coded in $\mathcal S$ can be extended internally to height $N$ by reading its representative on the addresses that fit and assigning zero thereafter.

Every such table actually appears by fairness. At each public outcome against its strategy in the cut, take an actual play realizing that outcome. Induct back through the fixed $d$ word moves. A completed row gives the correct polarity of recurrence. At a Keeper move the next word actually played supplies a witness. At a Challenger move every possible word in $\mathcal S$ has a representative tried at that very prefix. Thus the strategy wins (2) in $(I,\mathcal S)$. The same witness preceding a universal challenge is used for all its continuations. There is no claim about witnesses chosen on unrelated occurrences.

### A finite list of formulas

For any fixed finite list of formula payoffs, one can choose a standard $d$ in advance so the preceding conclusion gives determinacy for the entire list with arbitrary parameters available in the cut. The following justification avoids assuming the comprehension we are about to obtain.

1. Expand set equality extensionally. Replace each number quantifier by a set quantifier, interpreting a set by its least element with default zero if empty. Singletons exist and least elements are available by bounded minimization below a witness. This is a surjection onto $I$.
2. Move the set quantifiers to the front. Add unused variables to obtain a common alternating prefix beginning existentially. Use an elementary arithmetic language for the remaining terms.
3. At length $t$ evaluate the matrix on the available prefixes. Decode each least element so far with default zero, and return zero on any unavailable membership probe. For a fixed tuple on $I$, all finitely many decodings and term values eventually stabilize. Every needed probe lies in $I$. Thus unbounded 1s mean precisely that the matrix is true.
4. This finite approximation defines an internal causal table on representatives of the parameters. Form its labels by elementary computation with defaults outside the available ranges. The cut need never be named in that computation.

To obtain comprehension for a chosen formula $\psi(n)$ with parameters, include one further payoff. B announces $n$ by $n$ zeros followed by a 1. A wins if B stalls or A's bit immediately after the announcement equals the truth bit of $\psi(n)$. No B strategy wins. Run it against zeros until it announces, then supply the correct bit, choosing between two possible internal continuations. Stalling already loses. Hence A has a winning strategy. Its answers to canonical announcing words yield the comprehension set by internal finite simulation. Include the comprehension instances needed for any requested induction instances, using set induction. This requires only a finite enlargement of the payoff list.

The same reasoning allows the scheme of countable choice for formulas. Given $\forall n\,\exists X\,\varphi(n,X)$ let A supply the whole stream $X$ after B's announcement, with payoff $\varphi(n,X)$. Against any B strategy one can append a witness to the dummy play after the announcement. The winning A strategy yields the sequence of witnesses by simulation on the canonical questions and elementary pairing.

### Arithmetic consequence

The forward proof gives the left-to-right inclusion in (1). Conversely suppose a $\Pi^0_2$ theorem of $T$ fails in a model of PA plus the fixed-depth scheme. Its failure has form
$$
 \exists a\,\forall b\,\neg D(a,b)
$$
with a bounded test, allowing computation records in $b$. Take a countable nonstandard such model by first-order compactness and downward Löwenheim–Skolem if necessary. Preserve a witness $a$ and take a nonstandard $k>a$.

For each finite fragment of $T$ use the preceding list construction and an appropriate standard $d$. The resulting cut model satisfies that fragment and the same failure by bounded absoluteness, since $a\in I$. The cuts may vary with the fragment. Two-sorted first-order compactness gives a model of $T$ with the failure, contradicting the purported theorem. This proves (1) by completeness in the metatheory. Preserving a possibly nonstandard witness $a$ is essential.

## 5. What this would establish

* **Scheme versus sentence.** PA proves $Q\leftrightarrow\forall d\,Q_d$. To reduce the depth, append ignored word moves and simulate them, retaining every requested replay boundary. To reduce the round count, take an initial segment of play. The first interval changes its left endpoint and tests nothing. Use a larger game with $\max(d,k)$ rounds. The scheme of standard numeral instances is a different assertion. Equation (1) alone gives neither an upper bound by $T$ for the single sentence $Q$ nor uniform reflection over $T$ from $Q$.
* **Upper bound.** In ZFC, set-theoretic projective determinacy treats all finite depths uniformly. One may define the successive projected subsets of the spaces of reals by ordinary finite recursion. Infinitely many Woodin cardinals suffice by [Martin–Steel, as presented by Martin, chapter 8](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=420).
* **Lower bound.** [Koellner and Woodin, Theorem 7.10, printed p. 186](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=186) give a model of $W=\mathrm{ZFC}+$ “there is a Woodin cardinal” inside second-order arithmetic with boldface $\boldsymbol{\Delta}^1_2$ determinacy. Using this internal coded-model conclusion, soundness for coded proofs gives $T\vdash\mathrm{Con}(W)$. Equation (1) transfers this numerical consequence to PA plus the scheme. A finite proof uses finitely many instances, each implied by the largest depth among them. Thus some fixed standard $d$ should already give $\mathrm{PA}+Q_d\vdash\mathrm{Con}(W)$. This application relies on the published theorem's formalization. No explicit such $d$ has been obtained here. If $W$ is consistent, its second incompleteness theorem therefore rules out a ZFC proof of $Q$ under the proposed transfer. The [audit, §5](replay-windows-audit.md) explains the conditional strict separation below LT from the upper bound alone.

## 6. Comparison and next checks

The closest precedent located is [Dmytro Taranovsky, *Finitistic Properties of High Complexity*, §6](https://taranovsky.github.io/FinitismPaper.html). Theorem 6.6 uses an exponentially closed cut to justify estimators of truth. Theorem 6.7 relates finite games to lightface PD in (a) and handles real parameters in (b). The finite games use estimators whose adequacy is specified by quantifying over families of tests. A subsequent discussion proposes an axiomatization and conjectures equiconsistency results. The earlier [project window games, §5](../../woodin/window-games/woodin-window-games.md) also use an external notion of largeness.

The specific possible contribution here is the replacement of that external adequacy condition by a game with one numerical horizon. Section 3 derives the necessary growth from the contest itself. Section 4 extracts an adequate common cut from a single schedule that also tries all the relevant continuations. Priority remains open. Neither a reduction to Taranovsky's conjectured axioms nor a proof of those conjectures follows from (1).

**Checks worth doing.**

1. Formalize the nested failure argument at fixed $d$, including restriction of a history midway through a replay. Check the uniform complexity of the resulting proof generator as $d$ varies.
2. Determine whether the diagonal sentence $Q$ gives uniform arithmetic reflection for $T$. The finite-fragment argument above only handles a separately fixed standard proof at a time.
3. The [one-game investigation](one-game-investigation.md) answers the question from the audit by giving a uniform ZFC proof. Check which constraints on introducing a new table allow the same argument. See [the comparison for feedback](section-count-boundary.md).

**Decision.** Preserve this numerical transfer for further investigation. The single-game restriction is settled in ZFC. Any new candidate for the main project must escape that argument without restoring arbitrary table requests.
