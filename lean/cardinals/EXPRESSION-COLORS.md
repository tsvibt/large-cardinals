# Expression Colors and finite tables

> Provenance: imported 2027-01-02 into the public repository.
> Source: the project's private working repository, branch codex/fc-finite-20270102-results, commit 13959d32c95b, path jobs/2026-12-27-cardinals-lean/EXPRESSION-COLORS.md
> Written: 2027-01-02 by OpenAI Codex (GPT-6).
> Status: draft. Verification in the original text is reported by the source.
> Changes at import: provenance header added and references adapted to this repository by Codex (GPT-6). Not peer reviewed.
> Depends on: the package pins and the modules named below.

2 January 2027 · OpenAI Codex (GPT-6) · Standard natural numbers in Lean.
Base revision `75cf085049f1f792d66141293d82e6530f0766d9`.
All names below are relative to `Cardinals.ExpressionColors` unless qualified.

## Result

[Reduction.lean](Cardinals/ExpressionColors/Reduction.lean) proves

```lean
theorem fc_iff_f : (∀ k, FC k) ↔ ∀ k, F k
```

Here `F k` asks for some `n`, a `T : Cardinals.Triples.Table (Fin n) 3`
and `m : Fin k → Fin n` with `T.IsF m`. Both rules and the strict marked
levels are those in [Triples/Basic.lean](Cardinals/Triples/Basic.lean).
The parameter `n` counts table elements, while `k` counts marks.
`BoundedF k b` also requires `n ≤ b`.

The precise implications are in [Forward.lean](Cardinals/ExpressionColors/Forward.lean)
and [Reverse.lean](Cardinals/ExpressionColors/Reverse.lean).

* `bounded_reduction` assumes `3 ≤ k`, an exhaustive `L : Listing (k+1)`,
  `M : Marks (k+1) s` and `∀ N, Stage L M N`. It gives
  `BoundedF k (B s ((k+1).choose 4))`.
* `bounded_small` uses four marks and gives `BoundedF k (B s (Nat.choose 4 4))`
  for every `k ≤ 3`. The corresponding implications without size data are
  `FC.toF` and `FC.small`.
* `F.global` gives `∃ s, ∃ M : Marks k s, Global M` from `F k`.
  `F.toFC` gives `FC k` for every `k`, including the empty alphabet cases.
* `finite_cutoff` proves Corollary 4. Given `3 ≤ k`, `s` and the listing,
  there is one `N` such that **any** marks admitting that stage suffice for
  the bounded conclusion. A choice of marks occurring at arbitrarily large
  stages works for every stage by `Stage.restrict`. The proof supplies no
  numerical cutoff algorithm.

This proves equivalence for arbitrarily many marks. It leaves open the truth
of either universal principle and makes no claim of equivalence at equal
fixed mark counts.

## Finite tests and the global coloring

[Marks.lean](Cardinals/ExpressionColors/Marks.lean) uses a four-element subset
of `Fin k` as a letter. `idx` enumerates it in increasing order.
`quad_exists` and `card_quad` give all required letters and their exact count.
There are `s` colors below the top color `s`. Marks are strictly increasing
and below `s`. Realization of a mark by an expression is **not** assumed.

[Encoding.lean](Cardinals/ExpressionColors/Encoding.lean) encodes raw terms
in postfix order, contexts by a list of sides and siblings, and constraints
by a tag and operands. The inverses give `Encodable` instances.
[Stages.lean](Cardinals/ExpressionColors/Stages.lean) decodes at each natural
index with a harmless diagonal test for missing codes. The round trip proves
`Listing.onto`. For each single rewrite (C0) and each instance of (C1)–(C3),
`probe` uses at most five terms. `Probe.agree` proves locality.

`fc_iff_tests` gives the following quantifier order for `FC k`.

```lean
∃ s, ∃ M : Marks k s, ∀ N, stageTest M N = true
```

`stageTest` decides `Stage (listing k) M N` by finite search. The existential
assignment inside each stage maps just the terms mentioned in the first
`N` constraints into `Fin (s+1)`. It may depend on `N`. Extension by zero
only simplifies evaluation. No coherence condition is imposed.

`Global M` separately asks for one coloring of all terms satisfying
`Rules` and `LetterRule`. For every exhaustive listing,
`stages_iff_global` follows from `Global.stage` and `compact`. The latter
uses an ultrafilter refining the tail filter on ℕ. Each term has a color
on a large set of stages, and each constraint involves finitely many terms,
so its colors occur together at some sufficiently late stage.

## Proof of finiteness

1. [Terms.lean](Cardinals/ExpressionColors/Terms.lean) defines `Same h x y`
   by equal colors after filling **every** one-hole context. Adding a node
   next to the hole gives `Same.mul`. The empty context gives `Same.color`.
   [Contexts.lean](Cardinals/ExpressionColors/Contexts.lean) proves
   `Rules.erase_color` by bounding both increasing and decreasing orbits in
   the palette. `Rules.erase_context` erases a top multiplier in all contexts,
   including two applications of the induction hypothesis in the left case.
   `Rules.top_same` identifies all top terms.
2. [Quotient.lean](Cardinals/ExpressionColors/Quotient.lean) uses
   `Quotient (contextSetoid h)`. `Rules.top_iff`, `Rules.algebra` and
   `Rules.generated` give (H1)–(H4). There is no assumption that the two
   input colors determine the output color.
3. [Levels.lean](Cardinals/ExpressionColors/Levels.lean) and
   [Projection.lean](Cardinals/ExpressionColors/Projection.lean) work in
   one `Ranked α s` with an arbitrary product-closed domain containing
   `e`. A row image is again such a domain. A shorter proof suffices for
   §§4–5. If `p x = e`, the cube test gives `level p ≤ level x`.
   If an ordinary row fails to kill a highest ordinary vertex, its output
   has at most the input level. Weak monotonicity keeps the cube at most
   that high, contradicting the test. Thus `Ranked.Domain.kill_highest`
   and `Ranked.Domain.highest_of_killed` give both facts used in the split.
   `Ranked.Domain.drop` bounds the projected levels by the image of the old
   levels with the maximum erased. This needs neither a finite carrier nor
   the full strictness and extensivity lemmas.
4. [Path.lean](Cardinals/ExpressionColors/Path.lean) proves Lemma 1 as
   `Ranked.Domain.Path.length_le`. A path with `n` edges has
   `n+1 ≤ 2^r - 1` vertices for at most `r` ordinary levels. The empty
   path has length zero trivially. `Ranked.Domain.Path.split` projects
   the surviving prefix and puts the suffix after the first killed vertex
   `t` in the image of its row. For a later ordinary vertex `z`, replace
   the multiplier `y` by `t y` since `z (t y) = (z t) (z y) = z y`.
5. [Size.lean](Cardinals/ExpressionColors/Size.lean) assumes generation by
   `g : ι → α` with `[Fintype ι]`. In `Ranked.Domain.Generates`,
   `project` transports generation and `reach` gives a path from a generator.
   `cover` bounds the layer at edge depth `j` by `m * B r m ^ j` for
   `m = Fintype.card ι` at the successor step. This counts endpoints by
   finite unions of row covers. `distinct_bound` proves Lemma 2 for every
   duplicate-free list in the domain. The recursion is
   `B 0 m = 1` and `B (r+1) m = 1 + m * ∑ j < 2^(r+1), (B r m)^j`.
   [Estimate.lean](Cardinals/ExpressionColors/Estimate.lean) proves
   `closed_bound`, namely `B r m ≤ (2*m+1) ^ (2 ^ (r*(r+1)/2) - 1)`.
6. `Ranked.finite_table` numbers the whole generated carrier by an
   equivalence with `Fin n`. [Transport.lean](Cardinals/ExpressionColors/Transport.lean)
   transports the operation and levels. Theorem 3 for the coloring is
   `Rules.extract`, giving a ranked finite table and a surjective map from
   terms preserving colors, multiplication and the constant, with
   `n ≤ B s (Fintype.card ι)`.

`Global.rows` transfers the letter constraints, using surjectivity for the
full domain of the live rule. `Rows.realized` realizes every retained mark
in one of the first three positions. `Rows.isF` uses the discarded largest
index as a fourth index for each triple. That largest mark need not have
a representative. In reverse, `Ranking.le` orders elements by the cardinality
of their lower sets. `Ranking.top` uses the identity action of the cube at
`e` to prove uniqueness at the top, as needed for (C1).
[Evaluation.lean](Cardinals/ExpressionColors/Evaluation.lean) proves
`eval_context` and `evaluation` for arbitrary generator assignments.

## Sources and scope

The following paths refer to the public
`large-cardinals` notes at `69f38ab`.

* [principles/fc.md](../../principles/fc.md), “Finite statement” and
  “Review notes”, and [results/program/quantifier-tradeoffs/F.md](../../results/program/quantifier-tradeoffs/F.md),
  “The question”, “Why a coloring gives a table” and “A finiteness lemma”.
* [results/f/words-and-cuts/finiteness-in-PA.md](../../results/f/words-and-cuts/finiteness-in-PA.md),
  §0 Theorem A and Part A §§1–7, especially §§3–6 for the quotient,
  projected images, Lemmas 1 and 2, Theorem 3 and the closed bound.
* [reviews/fc-to-f-in-pa/summary.md](../../reviews/fc-to-f-in-pa/summary.md),
  “The repairs” item 5, and [review-c.md](../../reviews/fc-to-f-in-pa/review-c.md),
  “Checked: part A” and “The gaps named by reports a and b”.
* [results/f/words-and-cuts/Terms.md](../../results/f/words-and-cuts/Terms.md),
  §1 “Just one global color rule”, for comparison with the different
  constant-free presentation.

The standard-naturals FC reduction is complete. A derivation in PA would
still require internal syntax, coding, the arithmetical branch selection
of §2 and internal inductions over coded images and paths. This proof uses
classical compactness and quantifies over closed domains of a fixed algebra.
It does not establish PA formalizability, primitive recursiveness of the
coding, the constant-free variant of Corollary 5 or Part B.

## Reproduction

Verified Lean and check sources at
`b38b1d6363a1387280f83d0b54f004934dbcda68`. The following documentation
commit changes only this guide. From this package with the pinned toolchain
on PATH, run

```bash
bash check-expression-colors.sh --replay
```

This is an independent build rooted in the new modules. No change to
`Cardinals.lean`, the manifest or the other checks is required. See
[README.md](README.md#run-it) for setup and [REFLECTION.md](REFLECTION.md#building)
for the existing wrapper. The run used the SHA-256-verified Linux release
from the setup portion of `check.sh`, Lean 4.37.1, Mathlib
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and the pinned source build
through `reflection-lake.sh`, without relying on a binary cache. Foundation
remains pinned at `b06643305a1cda8dd449c35a9fc52301b16970ca`. No Foundation
proof modules or internal arithmetic files are imported by this development.

* `bash reflection-lake.sh --wfail build` with the script's explicit
  module targets passed (1,842 Lake jobs).
* `bash reflection-lake.sh env lean -DwarningAsError=true ExpressionAudit.lean`
  checked 525 declarations in the imported `Cardinals` namespace. All
  printed axiom sets used only `propext`, `Classical.choice` and `Quot.sound`.
* The optional `leanchecker -v` step passed all 16 Expression Colors modules.
  These checks cover the focused development. The unrelated full package
  was outside the run.

For a small executable check, this Lean snippet gives `true`, `true` and
`199623130729`. Small prefixes give no evidence of global satisfiability.

```lean
import Cardinals.ExpressionColors.Reduction
open Cardinals.ExpressionColors

def four : Marks 4 4 := ⟨Fin.val, fun _ _ h => h, Fin.isLt⟩
#eval stageTest four 5
#eval stageTest four 10
#eval B 3 1
```
