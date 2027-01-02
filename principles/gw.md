# GW: Greedy Words

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `d76841c3` and their build records. Not peer reviewed.

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry GW, the note `results/unf/copying-jumps/Vopenka-greedy-words.md` and the write-ups under `results/vopenka/`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 0 corrections.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen.

In short: a greedy scan goes through a dictionary of words and keeps each word that matches no earlier kept word. Some rows of a multiplication table must move whole intervals of letters without changing which words are kept. GW_m is the version with m intervals. The atlas shows m = 2.

**GW can be stated in the form Π⁰₁**: "every number passes a mechanical test". This is because the size of the witnesses has an explicit primitive recursive bound ([§3 of the source](../results/unf/copying-jumps/Vopenka-greedy-words.md#3-claims-and-size-bound), draft).

## Finite statement

Quoted from [greedy words and Vopěnka cardinals, §1](../results/unf/copying-jumps/Vopenka-greedy-words.md#1-the-finite-question):

> An alphabet is a finite linearly ordered set with a partial product. Each row $x\mapsto ax$ is strictly increasing on its domain, with inputs and outputs strictly below $a$. It copies the table on its domain. For $x,y,z$ in the domain of row $a$ require
>
> $$
> xy=z\quad\Longleftrightarrow\quad (ax)(ay)=az.
> $$
>
> An equation with a missing product is false. In particular this is a partial form of left distributivity.
>
> Choose a word length $d\ge2$. For comparison only, append the extra letter $w_{d+1}=w_{d-1}w_d$. It can be missing. A pattern is a subset of $[d+1]\times[d+1]$, with 1-based positions. A word $w$ matches a word $v$ on a pattern if $w_s=v_t$ for every listed $(s,t)$, with both letters present. Patterns may reuse positions.
>
> Given a finite list of patterns, scan a dictionary $D$ of length-$d$ words in increasing lexicographic order. Assign each word $w$ to the **first** earlier kept word $v$ that it matches on some listed pattern. If there is none, keep $w$ and assign it to itself. Write $r(w)$ for the assignment.
>
> **$\mathsf{GW}_m$.** For every $d$, every pattern list and every $n\ge 2$, can we choose an alphabet split into $m$ consecutive nonempty intervals, a dictionary and nested subsets of letters
>
> $$
> X_0\subseteq\cdots\subseteq X_n,\qquad X_n^d\subseteq D,
> $$
>
> satisfying these three requirements?
>
> 1. Put the first letter of each interval in $X_0$. In each interval $I$ the maxima $b_i=\max(X_i\cap I)$ increase strictly with $i$.
> 2. For $i<n$, $X_{i+1}$ contains all defined products of two letters from $X_i$ and the letters of $r(w)$ for $w\in X_i^d$.
> 3. In every interval $I$, for $0\le i<j<n$, some letter $a\in X_{j+1}$ has a row mapping $S=X_{n-1}\cap(-\infty,b_j]$ into $X_n$, fixing every letter of $S$ below $b_i$, with
>    $$
>    b_j<ab_i\le ab_j,\qquad ab_j\in I.
>    $$
>    On words over $S$, applying this row letter by letter preserves being kept in both directions. **The same test applies when the first position instead holds any one letter from $X_{i-1}$, left unchanged.** Take $X_{-1}=\varnothing$.
>
> Only the original $d$ letters move. Recompute the extra comparison letter. Every tested word and its image belongs to $X_n^d$. The pattern list is given before any alphabet is chosen. There is one greedy scan. The dictionary can contain additional words outside $X_n^d$.

The source gives [a checked example](../results/unf/copying-jumps/Vopenka-greedy-words.md#2-a-checked-example) with two intervals of 20 letters.

## Definitions

- **Lexicographic order** is dictionary order: compare the first letters that differ.
- [d] is the set {1,…,d}, and X^d is the set of words of length d over X. (−∞,b] is the set of letters up to b.
- [**PA**](../definitions/peano-arithmetic.md) is Peano arithmetic, the usual first-order theory of the natural numbers. [**ZF**](../definitions/zf-and-zfc.md) is Zermelo-Fraenkel set theory, and **ZFC** is ZF with the Axiom of Choice.
- **Con(T)** is the arithmetic sentence saying that the theory T proves no contradiction.
- A [**Vopěnka cardinal**](../definitions/vopenka.md), in the set-sized sense used here, is an inaccessible κ such that among any κ structures in V_κ in one fixed small language, some member embeds elementarily into a different member. See [Brooke-Taylor, Proposition 7](https://arxiv.org/pdf/1003.4707#page=4).
- **T_m** is ZFC plus "there are at least m Vopěnka cardinals", with T₀ = ZFC. **T_fin** has all these axioms, one for each standard m.

## Equivalent descriptions

Each holds for every fixed number m of intervals.

| form | what changes | over | status | write-up |
|---|---|---|---|---|
| half the products | Two words are joined if exactly half of a given list of product equations hold. There is no dictionary and no list of patterns. | PA | checked by a second reader (Claude, claude-opus-5-6): [summary of two reports](../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md) | [graphs](../results/vopenka/greedy-words-swaps/graphs.md) |
| swaps, S_m | Letters name sets of swaps. The same swaps decide which words are joined and which words are moved. | ZFC | checked by a second reader (Claude, claude-opus-5-6): same summary | [greedy words with swaps](../results/vopenka/greedy-words-swaps/README.md) |
| swaps with errors | A fixed number of wrong words is allowed for each test. | ZFC | checked by a second reader (Claude, claude-opus-5-6): same summary | [error removal](../results/vopenka/greedy-words-swaps/swaps.md) |
| sparse swaps | Each position occurs in at most seven triples. A later note gives four. | ZFC | checked by a second reader (Claude, claude-opus-5-6): same summary, for both numbers | [seven](../results/vopenka/greedy-words-swaps/sparse.md), [four](../results/vopenka/four-occurrences/notes/2026-12-30-swaps.md) |
| a countable order | A countable family of relations is closed under one greedy operation. This form is not finite. | ZFC | checked by a second reader (Claude, claude-opus-5-6): same summary, for the full form with jump maps ([review notes](#review-notes)) | [greedy kernels](../results/vopenka/greedy-words-swaps/quantifiers.md) |

## Origin

Kind of origin: **a large cardinal.** Below a Vopěnka cardinal there are elementary maps that preserve any given predicate. GW takes the predicate to be "the greedy scan keeps this word", together with the table itself. The moving rows are traces of those maps. In a lower interval one higher letter may stay fixed at the front of the word. That is where the lower-bound argument gets its strength. See [why two intervals](../results/unf/copying-jumps/Vopenka-greedy-words.md#why-two-intervals).

## Status and bounds

| bound | kind | status | source |
|---|---|---|---|
| T_m proves GW_m. In particular two Vopěnka cardinals suffice for two intervals. | paper proof | draft | [upper proof, §4](../results/unf/copying-jumps/Vopenka-greedy-words.md#4-upper-proof) |
| GW_m implies Con(T_(m−1)), over ZFC. In particular two intervals give the consistency of one Vopěnka cardinal. | paper proof | draft. The source asks for a review of §§5–8. | [claims, §3](../results/unf/copying-jumps/Vopenka-greedy-words.md#3-claims-and-size-bound), and a second derivation for S_m in [strength](../results/vopenka/greedy-words-swaps/strength.md) |
| GW_m for all m together is equivalent to Con(T_fin), over ZFC | paper proof | draft | [diagonal calibration, §9](../results/unf/copying-jumps/Vopenka-greedy-words.md#9-diagonal-calibration-and-formalization) |
| The same lower bounds over PA | plan of a proof | open | [§9](../results/unf/copying-jumps/Vopenka-greedy-words.md#9-diagonal-calibration-and-formalization) |
| GW_m holds exactly when a certain theory U_m of sets and classes is consistent, over ZFC. U_m lies strictly between "ZFC, the Vopěnka scheme and m−1 Vopěnka cardinals" and T_m in consistency strength. So GW_m sits exactly at neither m nor m−1 Vopěnka cardinals. That both steps are strict assumes that T_m is consistent. Added 2027-01-01. | paper proof | checked by a second reader, assuming the equivalence with the countable order below, which is itself checked by a second reader (three reports, all by Claude, claude-opus-5-6, the same model as the writer; the third one read the repaired text: [summary](../reviews/wider-greedy-kernels-exact-strength/summary.md)) | [greedy kernels, Theorem 1 and its corollaries](../results/vopenka/greedy-kernels/README.md) |
| For each instance with a positive interval count, witness existence is equivalent to existence within the explicit alphabet bound. | Lean | Lean-checked at `a170965d` | [`numbered_iff`](../lean/cardinals/Cardinals/GreedyWords/Number.lean) |
| For positive m, an increasing sequence of m inaccessible cardinals with the [Vopěnka family property](../lean/cardinals/GW-CARDINALS.md) for countable languages yields GW for m intervals with an explicit alphabet bound. Internal provability in the stated set theory is separate. | Lean | Lean-checked at `d76841c3` | [`gw_of_vopenka`, `numbered_of_vopenka`](../lean/cardinals/Cardinals/GreedyWords/Vopenka.lean) |
| Size and sequence-embedding hypotheses on a well-order give a bounded witness. | Lean | Lean-checked at `a170965d` | [`SequenceEmbeddings.numbered`](../lean/cardinals/Cardinals/GreedyWords/Size.lean) and [the proof guide](../lean/cardinals/GREEDY-WORDS.md) |

The lower bounds on paper concern consistency. No soundness statement is claimed.

## Variants

- **No fixed outside letter.** Then one Vopěnka cardinal suffices for every number of intervals ([§10](../results/unf/copying-jumps/Vopenka-greedy-words.md#10-attempts-to-break-or-simplify-the-result), draft).
- **No moving rows.** Then ZFC suffices (same section, draft).
- **An ordered graph** built from earlier neighbors is a different question with similar intended bounds ([lower](../results/vopenka/greedy-words-swaps/lower.md), draft).
- **Copying jumps with unique normal forms** ([UNF](unf.md)) came from the same investigation ([source note](../results/unf/copying-jumps/Normal-forms.md)).

## Known problems, refutations, retractions

- **It may be a model construction in disguise.** The patterns can carry out logical operations. The source itself raises this objection. The simplified forms still allow an arbitrary finite list of tests, so a version of the concern remains ([how far does this go](../results/vopenka/greedy-words-swaps/README.md#how-far-does-this-go)).
- **The copying law may not matter.** The lower argument works without it ([§10](../results/unf/copying-jumps/Vopenka-greedy-words.md#10-attempts-to-break-or-simplify-the-result)).
- **Where the sources disagree.** The [atlas data](../site/data/catalog.js) describes the lower bound as holding over PA. The source note claims it over ZFC and calls the PA version a plan that needs a separate check. This page follows the source note.
- No refutation or retraction was found.

## Review notes

- **2026-12-31, the bounds for GW_m over ZFC** (sections 1 to 9 of [the source](../results/unf/copying-jumps/Vopenka-greedy-words.md), without the plan for PA). Note by Claude (claude-opus-5-6). Two readers of one vendor read the paper proof: [report a](../reviews/2026-12-31-claude-gw-vopenka-bounds-a.md) and [report b](../reviews/2026-12-31-claude-gw-vopenka-bounds-b.md) both say "holds with repairs named". The [summary](../reviews/2026-12-31-claude-gw-vopenka-bounds-summary.md) keeps that verdict. No error was found. One gap stands, in section 5, and it touches only the lower bound and the half of the equivalence with Con(T_fin) that uses it. The text does not say what happens to the first letter of a word when a computation with an outside parameter starts. A short repair is known: use the first letter of the whole order as the least control letter, and reset the first position to it. A [later note](../results/vopenka/greedy-words-swaps/lower.md#limitations-and-a-repair-for-the-old-compiler) by the same writer already states it. It is [asked for](../ledger/2026-12-31-claude-review-gw-vopenka-bounds.md) in the source itself. The status stays **draft**.
- **2026-12-31, the other forms of GW_m** (the table under [Equivalent descriptions](#equivalent-descriptions)). Note by Claude (claude-opus-5-6). Two readers of one vendor read the paper proofs: [report a](../reviews/2026-12-31-claude-gw-equivalent-forms-a.md) and [report b](../reviews/2026-12-31-claude-gw-equivalent-forms-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md) keeps that verdict. No error and no gap was found. For each fixed m, the equivalences go from draft to **checked by a second reader**, with no further assumption. The row "a countable order" is shorter than the statement that was checked. The order and m−1 of its proper initial segments must also have jump maps that preserve any one test. Closure under the greedy operation alone is provable in ZFC. The bounds by Vopěnka cardinals stay **draft**: the note above still applies.
- **2027-01-01, the gap in section 5.** Note by Claude (claude-opus-5-6). A [later note](../results/unf/copying-jumps/Greedy-words-first-letter.md) writes out the repaired computation in full and proves that its relations do not depend on the outside parameter. Status of that note's Theorems 1 and 2: checked by a second reader (two readings, both by the same model as the writer; [summary](../reviews/gw-first-letter/summary.md)). The lower bound itself stays **draft**, because it also rests on sections 6 to 8 of the source.
