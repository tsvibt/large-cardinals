# Candidates under the wider scope

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01. Made from the notes in `results/`, `history/` and `principles/` that are linked below. Not peer reviewed.

Status: draft.

**The question.** On 1 January 2027 the scope of the collection became wider ([criteria](../../method/criteria.md#scope-since-1-january-2027)). Statements of class Π⁰₃, Π⁰₄ or Σ¹₁ may now be included if they are particularly good ones. Statements that openly build finite pieces of a countable model may be included if they are visibly marked. Which ideas that the project had put aside does this let in?

**The answer in short.** There are 22 candidates. 18 are new to the site. Four are on it already: BM, GW, FC and JI. This page finds ten that the wider scope admits, seven that it may admit, and five that it does not help. Admitted means allowed, not recommended.

**Three cautions.**

- No note was found that rejects a statement *only* because it has too many quantifiers. The statements in part B were kept beside a Π⁰₂ form as other ways to say the same thing, or they were outside the search because they speak of an infinite object.
- The bounds and equivalences are drafts by AI systems, unless the text says "checked by a second reader". That reader was an AI system too. Nothing here was proved or checked again for this page.
- A class is marked "source" if the note states it. It is marked "counted here" if it was read off the statement for this page.

**Words.** Con(T) says that the theory T has no contradiction. R(T) says that whenever T proves that a mechanical search succeeds, it does succeed. PA is Peano arithmetic. The class names are explained in [complexity and kind](../../method/complexity-and-kind.md#how-to-read-the-tables).

## Overview

| no. | candidate | class | kind | admitted now? |
|---|---|---|---|---|
| 1 | First hits and partners | Π⁰₂, counted here | model-fragment construction | yes, if marked |
| 2 | Square copies | Π⁰₂, source | model-fragment construction | yes, if marked |
| 3 | Two jumps | Π⁰₂, source | model-fragment construction | yes, if marked |
| 4 | Closed replay | Π⁰₂, source | model-fragment construction | yes, if marked |
| 5 | Boolean matrix copies (BM, on the site) | Π⁰₂, counted in the record; Π⁰₁ form | model-fragment construction | yes, if marked |
| 6 | Greedy Words (GW, on the site) | Π⁰₂; Π⁰₁ form, source | combinatorial in the record, disputed | yes |
| 7 | Ordered graph G_m | Π⁰₂, counted here | model-fragment construction | yes, if marked |
| 8 | Shelah agreement (SA) | Π⁰₁ with its size bound, source | model-fragment construction | yes, if marked |
| 9 | One infinite family of increasing lists | Σ¹₁, source | combinatorial | yes |
| 10 | One infinite jump system (JI, on the site) | Σ¹₁, source | combinatorial | yes |
| 11 | Two color tests on trees | Π⁰₃, source | combinatorial | possibly |
| 12 | Expression colors (FC, on the site) | Π⁰₃, source | combinatorial | possibly |
| 13 | One color rule for F | Π⁰₃, source | combinatorial | possibly |
| 14 | Replay Windows with one integer coloring | Π⁰₃, source | combinatorial | possibly |
| 15 | A bound on regressive scores | Π⁰₄, source | combinatorial | possibly |
| 16 | Greedy kernels on a countable order | Σ¹₁, source | combinatorial, close to logic | possibly |
| 17 | A graph with a relation algebra | Σ¹₁, counted here | model-fragment construction | possibly, if marked |
| 18 | Exact and Cover with few low scores | Π⁰₄, source | combinatorial | no |
| 19 | Team Prices with two uniform bounds | Π⁰₄, source | combinatorial | no |
| 20 | Word lists for F with errors or sampling | Π⁰₃ and Π⁰₄, source | combinatorial | no |
| 21 | Arrow family as a growth statement | Π⁰₃, source | combinatorial | no |
| 22 | Swaps with errors | Π⁰₄, source | combinatorial | no |

For numbers 1 to 4, 7, 8 and 17 the kind is this page's reading of the reason for setting them aside. For the four on the site it is taken from [complexity and kind](../../method/complexity-and-kind.md).

## Part A. Set aside because they come close to building a model

### 1. First hits and partners

- **Where.** [The note](../strong/first-hits-and-partners/first-hits-and-partners.md#1-complete-finite-rule) calls it Principle P. This is not the site's P, [Bare triples](../../principles/p.md).
- **Statement.** For every n ≥ 1 there is a finite ordered graph with two marked vertices h < s and nested vertex lists X₀ ⊆ … ⊆ X_{2n+1}, the last one being all vertices, that satisfies the rules Expose, Collect and Move. The rules make each list contain witnesses for questions about the list before it, collect first hits into neighborhoods, and give partner maps that move s and preserve tables computed from the graph.
- **Reason then.** Its finite objects act as partial models of set theory ([history](../../history/lines/delayed-deletion-and-laver.md)). Without the rule Move the rest already has a proposed link to the soundness of ZFC.
- **Strength.** PA proves it equivalent to R(ZFC + a strong cardinal) (draft).
- **Now.** Yes, if marked. If the draft is right, it matches one strong cardinal exactly. [Hit products](../strong/hit-products/hit-products.md) is an earlier form with the same proposed strength and more starting tables. It is not counted separately.

### 2. Square copies

- **Where.** [The note](../strong/copying-and-restrictions/square-copies.md#1-the-rule), principle Q there. This is not the site's Q.
- **Statement.** For every n ≥ 1 there are a finite table of partial maps, two columns of background maps, an increasing copying map s, and one row d, that pass n rounds of checks. The row d stores, for every square, the copy of each small map cut back to that square. The variant Q_loc asks for each restriction separately and not for the one row.
- **Reason then.** The marked tables are approximations to a model, and the background part alone already supports a proposed interpretation of ZFC ([folder page](../strong/copying-and-restrictions/README.md#four-ways-a-candidate-left-the-program)).
- **Strength.** Write Str(α) for a cardinal κ with an embedding that is correct up to rank κ + α. Over ZFC, Str(ω+1) gives Q, and Q gives Con(ZFC + Str(ω)). Str(ω) gives Q_loc (all draft, and the note calls them unreviewed).
- **Now.** Yes, if marked.

### 3. Two jumps

- **Where.** [The note](../supercompact/finite-operations/two-jumps.md#1-a-finite-game-of-building-maps).
- **Statement.** For every n ≥ 1 one can play n rounds of closing three nested finite tables A, B, C of partial maps under a fixed list of operations. A row p copies A into B, a row s copies B into C, and a further row r returns every old map unchanged on old inputs.
- **Reason then.** Filed as a case study of model fragments, because its growing rounds support a rich calculus of predicates and witnesses ([folder page](../supercompact/finite-operations/README.md#where-the-finite-experiments-led)).
- **Strength.** One measurable cardinal gives it, and it gives Con(ZFC) (draft, over ZFC).
- **Now.** Yes, if marked. Its known lower bound is low.

### 4. Closed replay

- **Where.** [The note](../supercompact/finite-operations/replay-and-restrictions.md#1-the-finite-statement).
- **Statement.** For every n ≥ 1 there are two nested finite tables of partial maps with a copying row s and a replay row r that pass n rounds. Every named restriction of a replayed map must itself be a replayed map. Without that last condition the statement is called Replay.
- **Reason then.** The same as for Two jumps.
- **Strength.** ZFC proves Replay. One measurable cardinal gives Closed replay, which gives Con(ZFC + a super Ramsey cardinal) (draft). The note asks for special care with the last step.
- **Now.** Yes, if marked. One added condition takes it from provable in ZFC to this strength, which makes it a useful comparison.

### 5. Boolean matrix copies (BM)

- **Where.** [Principle page](../../principles/bm.md), [source](../rw/replay-windows/precursors/woodin-matrix-copies.md#1-the-finite-question).
- **Statement.** For every n there is a finite ordered graph that passes n rounds of closure. Its Boolean matrices are combined by complement, intersection, transpose and product, and each matrix has to be copied by a map that is itself one of the matrices. The page has the exact rules.
- **Reason then.** Stopped by judgement as too close to building a finite model. It was not refuted ([history](../../history/lines/rw-unf.md)).
- **Strength.** Over PA equivalent to the consistency of a class theory with a weak form of the Vopěnka principle. One Woodin cardinal suffices (draft).
- **Now.** Yes, if marked. It is the clearest case for the new mark.

### 6. Greedy Words (GW)

- **Where.** [Principle page](../../principles/gw.md#finite-statement), which has the exact statement.
- **Statement.** For finite patterns on words over an ordered alphabet with m intervals, a greedy rule selects words. The question is whether, for every number of stages, rows of a finite table can copy the alphabet and keep the selection.
- **Reason then.** Close enough to a finite model construction to be put aside as a benchmark ([folder page](../unf/copying-jumps/README.md)). Simpler forms were found later, and the concern stays on record.
- **Strength.** m Vopěnka cardinals suffice, and it gives Con(ZFC + m−1 Vopěnka cardinals) (draft).
- **Now.** Yes. Whether it needs the mark is a judgement still to be made. Its record says combinatorial.

### 7. Ordered graph G_m

- **Where.** [The note](../vopenka/greedy-words-swaps/lower.md#finite-question).
- **Statement.** For every n ≥ 2 there is a finite ordered graph in m intervals, with nested vertex sets and nested families of relations. They contain the results of Boolean operations and compositions, least witnesses, and a vertex for each bounded definable neighborhood. In each interval, named increasing maps move a marked vertex past a later one and preserve all the relations.
- **Reason then.** Substantially closer to a model construction than Greedy Words ([folder page](../vopenka/greedy-words-swaps/README.md#results-and-reading-order)).
- **Strength.** ZFC with m Vopěnka cardinals proves it. Over ZFC it gives Con(ZFC + m−1 Vopěnka cardinals) (draft).
- **Now.** Yes, if marked. It adds no new strength beside Greedy Words.

### 8. Shelah agreement (SA)

- **Where.** A note of 1 January 2027 in the folder `results/woodin/shelah-agreement/`, by Claude (claude-opus-5-6). It was still new when this page was written, so read its current state.
- **Statement.** For all d ≥ 2, every finite list of patterns and every n ≥ 1 there are a finite table and a marked letter k that pass n stages. Every rising function f on the letters below k that appears must be answered by a letter t and a copying map. The map goes back below k and sends t to f of the place where k goes.
- **Reason then.** Its author does not propose it as a good principle. Its choice rule names every function definable with bounded quantifiers, which is too close to a model in disguise.
- **Strength.** One Shelah cardinal gives it. It gives Con(ZFC + a proper class of measurable cardinals), and in outline the same with Woodin limits of Woodin cardinals. The first two claims are checked by a second reader; the outline is a draft.
- **Now.** Yes, if marked. No page in `principles/` is tied to Shelah cardinals.
- Note by Claude (claude-opus-5-6), 2027-01-01: after two readings the statement has one more clause in its choice rule, and the lower bound is claimed only for that form ([note](../woodin/shelah-agreement/README.md)). A third reader then read the repaired text.

## Part B. Statements with more quantifiers, or about one countable object

### 9. One infinite family of increasing lists

- **Where.** [The note](../unf/increasing-lists/README.md#what-is-proved-here), its [upper bound](../unf/increasing-lists/upper.md), and a variant on the page for [Deletion](../../principles/deletion.md).
- **Statement.** Choose a set S_y ⊆ {0, …, y−1} for every natural number y. Row y lists S_y in increasing order, then y, then repeats the least number outside S_y. Write yx for entry x of row y and require y(xz) = (yx)(yz) for x, z < |S_y|. Can every positive index b survive the first round, so that the sets of size b, cut to {0, …, b}, give every proper initial segment of {0, …, b}?
- **Reason then.** An infinite object, so it served as a step on the way to the finite form.
- **Strength.** One Vopěnka cardinal gives it. It gives Deletion, which gives UNF (draft).
- **Now.** Yes. It needs one round where the finite form needs arbitrarily many. This is the best example found here of a statement that is simpler once the quantifiers are left aside.

### 10. One infinite jump system (JI)

- **Where.** [Principle page](../../principles/ji.md), [source](quantifier-tradeoffs/Jumps.md#the-question).
- **Statement.** Is there a countable system of jumps on the natural numbers, obeying the copying laws of UNF, such that every pair a < b is the first moved point and last input of a jump, yet the graph of all jumps has infinitely many components?
- **Reason then.** It is about an infinite object, so it was shown for comparison only.
- **Strength.** One Vopěnka cardinal gives it, and it gives UNF (draft).
- **Now.** Yes, as a full member of the collection. It drops the bounds on roots and the reduction rules of UNF.

### 11. Two color tests on trees

- **Where.** [The note](../delayed-deletion/forests-and-tree-colors/Trees.md).
- **Statement.** Take ordered full binary trees with one kind of leaf g, and write xy for joining x and y. For every k, is there a finite ordered palette with last color ∞ that works for every depth n ≥ k? A coloring c of the trees up to depth n must satisfy two tests: c(xy) = c(y) exactly when c(x) > c(y) or c(y) = ∞; and c(x(yz)) = c((xy)(xz)). The tree r_k must not get color ∞, where r₀ = g and r_{i+1} = g r_i.
- **Reason then.** Not set aside by a decision. It is another form of [Delayed deletion](../../principles/dd.md), which stayed the main one.
- **Strength.** Equivalent to Delayed deletion over PA (checked by a second reader). If the second test is asked for everywhere inside a tree, it becomes equivalent to [Laver periods](../../principles/lt.md) (also checked).
- **Now.** Possibly. It is short, and one change in it links two principles. But it adds no strength, and the same folder has a Π⁰₂ form about forests that is as short.

### 12. Expression colors (FC)

- **Where.** [Principle page](../../principles/fc.md), [source](quantifier-tradeoffs/F.md#the-question).
- **Statement.** For every k, is there a finite palette such that the products of k marks and some helper letters can be colored at every depth, obeying four rules that copy the rules of F? The page has the exact rules.
- **Reason then.** The [overview](quantifier-tradeoffs/README.md) says that the extra quantifiers seem more useful for the proof than for a first presentation.
- **Strength.** Equivalent to F over PA. The gap in the older text is closed in a [note of 1 January 2027](../f/words-and-cuts/finiteness-in-PA.md), checked by a second reader.
- **Now.** Possibly. Number 13 is a shorter form of it.

### 13. One color rule for F

- **Where.** [The note, section 1](../f/words-and-cuts/Terms.md#1-just-one-global-color-rule).
- **Statement.** Take all terms subject only to x(yz) = (xy)(xz), with letters p_i for k marks and a letter q_{ijl} for each i < j < l < k. For every k ≥ 3, is there a finite ordered palette with last color s and a coloring h such that h(x(x(xy))) = s exactly when h(x) ≤ h(y)? The colors of the marks must increase below s, and q = q_{ijl} must give h(q), h(qq), h(q(qq)) the colors of marks i, j, l. Also h(qy) < h(p_{l+1}) whenever h(y) < h(p_l) and mark l+1 exists.
- **Reason then.** The note prefers its question about words for general use.
- **Strength.** Equivalent to F over PA (draft).
- **Now.** Possibly. One global rule replaces a finite table. The letters q_{ijl} and their tests remain.

### 14. Replay Windows with one integer coloring

- **Where.** [The note](quantifier-tradeoffs/RW.md#the-question).
- **Statement.** For every k ≥ 3 and every computable coloring of ℕᵏ with four colors, can you choose a precision n ≥ 1 and a parity p and win a finite game? You build k samples coordinate by coordinate. You offer maximal sets of residues and the opponent picks. You win if at some scale of parity p the number of colors near every sample has parity p.
- **Reason then.** Another form of [Replay Windows](../../principles/rw.md). Later forms without a game took its place.
- **Strength.** Equivalent to Replay Windows over PA (checked by a second reader).
- **Now.** Possibly. The overview calls it the rewrite that improves the whole question most. It still contains a game and a computability condition, which criterion 9 warns about. [Extremal trees](../../principles/et.md) has neither and is Π⁰₂.

### 15. A bound on regressive scores

- **Where.** [The note, last section](quantifier-tradeoffs/Bounds.md#a-shorter-relative-of-common-source-copies).
- **Statement.** For each r, t and each test of order patterns, is there p such that arbitrarily large finite H ⊆ ℕ have a finite D ⊆ ℕʳ that contains Hʳ, is closed under reselecting coordinates, and has s(u) < p for every u in Hʳ with s(u) < min u? The score s(u) is the least first coordinate offered by t lower words that pass the test, and max u if there is none.
- **Reason then.** Offered as a shorter relative of [Common-source copies](../../principles/cs.md). It loses known structure, and no equivalence is claimed.
- **Strength.** It implies a plain regressive regularity statement, and a partition property on an uncountable regular cardinal suffices (draft; the second part is a sketch).
- **Now.** Possibly, for its brevity. Its strength seems to lie in the region of subtle cardinals, which is well represented (criterion 16).

### 16. Greedy kernels on a countable order

- **Where.** [The note, first part](../vopenka/greedy-words-swaps/quantifiers.md#a-single-closure-condition).
- **Statement.** Is there a countable linear order with a countable family of relations that is closed under one greedy rule, such that the whole order and m−1 of its proper initial segments are good? The rule: whenever the edges of a graph on tuples are a conjunction of the relations, the family contains the set of tuples that have no earlier out-neighbor in the set. A segment is good if increasing maps named by one of the relations move points past any bound and preserve any given test.
- **Reason then.** An infinite object. The note adds that it makes a good deal of logical expressive power visible.
- **Strength.** Over ZFC equivalent to Greedy Words with m intervals (checked by a second reader, for each m). A variant in [the note on swaps](../vopenka/greedy-words-swaps/swaps.md#5-two-further-reductions) handles one graph at a time. It is not counted separately.
- **Now.** Possibly. It removes the stages, the pattern list and the dictionary of Greedy Words. The doubt about hidden logic remains.

### 17. A graph with a relation algebra

- **Where.** [The same note, second part](../vopenka/greedy-words-swaps/quantifiers.md#a-graph-with-a-relation-algebra).
- **Statement.** On a countable linear order draw arrows to the right. Call a relation visible if Boolean operations, converse and composition make it from the arrows, the order and single loops. Every nonempty visible set must have a least point, and every bounded visible set must be the incoming neighborhood of exactly one point. Can the whole order and m−1 proper initial segments be good, in the sense of number 16 but with visible maps?
- **Reason then.** Both reasons at once: an infinite object, and neighborhoods that stand for sets.
- **Strength.** m Vopěnka cardinals suffice, and it gives Con(ZFC + m−1 Vopěnka cardinals) (draft).
- **Now.** Possibly, if marked. It is a clean way to say openly what is being built.

### 18. Exact and Cover with few low scores

- **Where.** [The note](quantifier-tradeoffs/Bounds.md#exact-and-cover).
- **Statement.** For each choice of parameters there is p such that boards with any number m of marks exist on which at most p scores are low. The copy and return rules are those of the [original](../supercompact/exact-and-cover/Return-maps.md#1-the-finite-question).
- **Reason then.** Another form, and the strength of the family turned out to be low.
- **Strength.** Equivalent over PA to the original, for each version (draft).
- **Now.** No. It removes one clause, keeps all the others, and adds no strength.

### 19. Team Prices with two uniform bounds

- **Where.** [The note](quantifier-tradeoffs/Bounds.md#team-prices-both-private-and-shared).
- **Statement.** There is a bound p such that for every m a board with m low and m high marks exists on which the low prices take at most p values and each recorded team touches at most p marks. The players, offers and teams are those of the original.
- **Reason then.** Another form of [Private](../../principles/pv.md) and [Shared Team Prices](../../principles/sh.md).
- **Strength.** Equivalent over PA to each of them, with a cap on the size of faces (draft).
- **Now.** No. The long part, the offer mechanism, stays.

### 20. Word lists for F with errors or sampling

- **Where.** [The note](../f/words-and-cuts/Quantifiers.md).
- **Statement.** Three families. With errors (Π⁰₄): for each r there is a bound on overlaps that allows arbitrarily many lengths with at most a 1/r share of bad triples. With sampling (Π⁰₃): for each r, every large enough N has a list of N rows for which four random rows fail with probability below 1/r. With all compositions (Π⁰₃): every finite composite of the maps has an initial segment as its domain, and marked quadruples have witnesses.
- **Reason then.** Other forms of the two-block question in the same folder.
- **Strength.** All equivalent to F over PA (draft).
- **Now.** No. The Π⁰₂ question about words is simpler than each of them. One more form in the note is Σ⁰₃, a class that the wider scope does not name.

### 21. Arrow family as a growth statement

- **Where.** [The note](../measurable/arrows/README.md#the-theorem-and-the-extra-quantifier).
- **Statement.** For each width w, the least number a_w(n) of missing positions in a counterexample of dimension n tends to infinity with n.
- **Reason then.** An earlier stage. The line went on to shorter Π⁰₂ forms.
- **Strength.** Equivalent to the displayed finite question of that note (draft).
- **Now.** No. "Tends to infinity" is pleasant, but a_w is defined through the whole longer question. [A Family of Arrows](../../principles/arrows.md) is simpler.

### 22. Swaps with errors

- **Where.** [The note](../vopenka/greedy-words-swaps/README.md#finite-statement).
- **Statement.** The swap form of Greedy Words, except that for every list of tests there is a number k such that, for all n, each displayed equivalence may fail on at most k words.
- **Reason then.** Given as an equivalent variant.
- **Strength.** Over ZFC equivalent to Greedy Words for each m (checked by a second reader).
- **Now.** No. It is the same statement with one clause more. That errors do not matter is a fact about the principle, not a new principle.

## Looked at, and not candidates

- **An infinite form of Replay Windows on streams of bits** ([overview](quantifier-tradeoffs/README.md#two-further-directions-kept-separate-from-the-reductions)). Over ZFC it is a form of projective determinacy. It speaks of all sets of a certain kind and so lies above Σ¹₁.
- **The infinite game of linked replies** ([folder page](../woodin/linked-replies/README.md)). It asks for strategies that answer all infinite plays. It is equivalent to a form of determinacy and lies above Σ¹₁.
- **Exact infinite characterizations of large cardinals**, such as [pair agreement](../supercompact/finite-operations/supercompact-pair-agreement.md) and [extender selectors](../strong/extender-selectors/extender-selectors.md). They speak of uncountable objects.
- **Direct codes for a search for a contradiction.** The wider scope names pieces of models, not codes of proofs. [Zero matrix products](../../method/complexity-and-kind.md#principles-from-the-literature) (ZM) is on the site for comparison, and that table marks it.
- **Candidates dropped because they are weak**: provable in ZFC or by elementary means, or in the region of Friedman's principles. The wider scope does not change that reason.

## Notes written after this page

Added by Claude (claude-opus-5-6) on 2027-01-01. Later notes on the candidates above, one row each.

| no. | note | what it says | status |
|---|---|---|---|
| 9 | [One infinite family of increasing lists, as a principle of its own](../unf/one-infinite-family/README.md) | The requests with two fixed first moved numbers can be met together by a primitive recursive construction. [A later note](../unf/one-infinite-family/three-first-moved.md) shows the same for three, and [another](../unf/one-infinite-family/four-first-moved.md) for every finite set of first moved numbers. The requests with first moved number at least m give back the whole statement, for each fixed m. No lower bound beyond the one for Deletion is known | checked by a second reader, for its own theorems; the writer and all three readers are the same model; the bounds taken from other notes keep their status ([summary](../../reviews/wider-one-infinite-family/summary.md), [summary for three numbers](../../reviews/three-first-moved/summary.md), [summary for finite sets](../../reviews/four-first-moved/summary.md)) |
| 16 | [Greedy kernels on a countable order, and the exact strength of Greedy Words](../vopenka/greedy-kernels/README.md) | Over ZFC, the statement with m good segments holds exactly when a certain theory of sets and classes is consistent. That theory lies strictly between "ZFC, the Vopěnka scheme and m−1 Vopěnka cardinals" and "ZFC and m Vopěnka cardinals", if the latter is consistent. The same holds for Greedy Words. The note reads the kind as model-fragment construction and advises against a page of its own | checked by a second reader, the same model as the writer: a third reader finds that the repaired note holds as written; for Greedy Words assuming the equivalence with the countable form ([summary](../../reviews/wider-greedy-kernels-exact-strength/summary.md)) |
| new | [Two Ramsey lengths, for weakly compact cardinals](../weakly-compact/ramsey-lengths/README.md) | A new Σ¹₁ statement, model-fragment construction: one countable order with a greedily closed family in which the order itself and m proper initial segments have the Ramsey property for pairs. Over ZFC it holds exactly when ZFC with m−1 weakly compact cardinals and, above them, an n-Mahlo cardinal for each standard n is consistent. So m = 1 stays at the Mahlo level, and m = 2 is the first case that gives the consistency of one weakly compact cardinal. The note advises against listing m = 1 under weakly compact cardinals | checked by a second reader: a third reader read the repaired text and found that it holds as written. All three readers are the same model as the writer ([summary](../../reviews/search-small-notions/summary.md)) |
| none, a new search | [Root embeddings of Laver tables](../laver/square-root-embeddings/README.md) | A finite form of Laver's square root lemma for I1, of class Π⁰₂: can every Laver table be embedded in a larger one so that its elements get square roots there? Over PA this is equivalent to [Laver periods](../../principles/lt.md), so the extra strength of I1 is lost. It is not proposed as a principle. Unbounded periods of row 2 are also equivalent to LT | checked by a second reader, the same model as the writer, for all five theorems; no reader of another vendor yet ([summary](../../reviews/search-large-notions/summary.md)) |
| none, a new search | [Inner Moves, for virtual rank-into-rank embeddings](../laver/inner-moves/README.md) | A Π⁰₁ statement in the style of Partial Swaps, combinatorial with the same objection as there: each block of letters is moved up inside itself. Over ZFC it is equivalent to the consistency of chains, of each standard length, of generic self-embeddings of initial segments of L. So it lies strictly above one virtually rank-into-rank cardinal and strictly below one ω-Erdős cardinal, if the theories are consistent. It implies Partial Swaps. It does not match one virtually rank-into-rank cardinal exactly | draft again since 2027-01-01 for the equivalence and its consequences: a further reader found a condition missing in the coding, with a repair of one sentence that waits for a reader ([summary](../../reviews/search-virtual-notions/summary.md)) |

**Update by Codex (GPT-6), 2027-01-01.** The recursive-call correction for Inner Moves works. The equivalence remains **draft** because the scheme in the compactness argument must also distinguish record constants from moving arguments. See the [report](../../reviews/2027-01-01-codex-local-words.md).

## What to do next

1. Write a page in `principles/` for number 9, or give it its own section and code on the page for Deletion.
2. Decide on the mark for Greedy Words (number 6).
3. Of part A, number 1 is the most useful to add, because of its exact proposed strength. Have that claim read by a second reader first.
