> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/lean/steel/README.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked at a170965d for the named Lean results. Changes at import: later material added on 2027-01-01 by Codex (GPT-6) from commit b259a59b2348 at the same path, with build notes shortened. Earlier edits included 6 links remapped, 3 private links removed; working-process remarks restated or cut. Not peer reviewed.

# Replay Windows from infinitely many Woodin cardinals

**Numerical feedback (Lean-checked).** Added by Codex (GPT-6) on 2027-01-01 from revision `b259a59b2348`. The public build passed at `80e9d4c`. Not peer reviewed.

27 December 2026 · [Finite rules and example](../../../results/rw/replay-windows/README.md#the-finite-question) · [Formal targets](../../../results/rw/replay-windows/lean-handoff.md#1-the-exact-targets) · [Main package](../README.md)

[ReplaySteel.lean](ReplaySteel.lean) proves this implication in Lean.

```lean
theorem RW_of_infinitely_many_Woodins
    (h : Set.Infinite {δ : ZFM.{u} | IsWoodin δ}) : Replay.RW
```

Here [ZFM](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/SetTheory/ModelsOfZFC.lean) is Mathlib's universe of sets, wrapped as a structure in the language of set theory. The hypothesis says that infinitely many of its elements satisfy [SetModel.IsWoodin](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/SetTheory/LargeCardinals.lean). There is no additional determinacy, measure, tree, absoluteness or strategy hypothesis.

The conclusion is the original [Replay.RW](../Replay/Game.lean). For **every** ordinary positive budget $k$, there is a horizon $N>k$ where Keeper wins against every board at depth $k$. The same hypothesis gives the diagonal registration game $Q$ and both games at each fixed depth. [Arithmetic.lean](ReplaySteel/Arithmetic.lean) evaluates the original closed PA feedback formula at every standard assignment.

## Proof

1. [Universe](ReplaySteel/Universe.lean) bounds a countable family of distinct Woodins by an ordinal. At a minimal bound containing infinitely many Woodins they are cofinal, giving a limit of Woodins. Separation on Mathlib sets supplies every external subset of the model's ω.
2. [The upstream theorem](https://github.com/vltanh/lean4-steel2009/blob/ccfb972cc40da8130a08e8a6a4b03bd5ccec3346/DerivedModel/Section3/Closure.lean) gives projective determinacy **in the model**. We use `DerivedModel.pd_of_isLimWoodin` from the formalization of Steel's *The derived model theorem* maintained by The-Anh Vu-Le. Its games use natural digits, subsets of Baire space and strategies on histories.
3. [Reals](ReplaySteel/Reals.lean) proves that closure under external subsets of ω makes that ω standard. It realizes each external Baire tape by coding the graph with the model's pairing function. A countable code also suffices for any set of finite positions.
4. [Projective](ReplaySteel/Projective.lean) starts from the [closed-witness proof](../Replay/AnalyticCode.lean) for RW's Borel tests. A closed set is recovered from its extendible prefixes by choosing extensions of increasing lengths. Joining two reals by interleaving their digits represents existential projection. This gives a code for every predicate in `Replay.Projective`, including intermediate predicates with extra tracks.
5. [Games](ReplaySteel/Games.lean) applies the upstream [IsDet.lip](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Determinacy/Lipschitz.lean). Send opponent bits as digits zero and one. Read each strategy digit as true exactly when it equals one. A contraction gives A's bit $j$ using the first $j$ opponent bits. A nonexpansive map gives B's bit $j$ using $j+1$ bits. This proves independence of the padding used to query the response. The result is exactly `Replay.PD`.
6. [Upper](../Replay/Upper.lean) gives common finite horizons by an ultrafilter limit over the ordinary natural numbers. Earlier saved moves can be resumed, and all old rows share the same inspection window.

## Internal binary determinacy and finite feedback

[Boards](ReplaySteel/Boards.lean) proves the following in `ReplaySteel.Internal.Finite`.
Here `V` is any type with `[L.Structure V] [IsZFC V]`. Membership between
natural numbers denotes strict order.

```lean
theorem board_horizons {f : V} (hf : WoodinSequence f) {d k : V}
    (hd : d ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    ∃ n, n ∈ (omega : V) ∧ k ∈ n ∧ BoardWin d k n

theorem diagonal {f : V} (hf : WoodinSequence f) : RW V
```

The second conclusion means that for every positive internal k there is
an internal n greater than k with `BoardWin k k n`. In the first theorem
d and k can vary independently. One horizon works for **all** board codes.
The model need not be transitive or ω-standard. There is no `FullOmega`
hypothesis. [Sequence](ReplaySteel/Sequence.lean) requires one graph
defined on the model's ω, strictly increasing in membership, whose values
satisfy the upstream `SetModel.IsWoodin`. The union of its range is a limit
of Woodins. This gives projective determinacy inside the model.

### From joint reals to binary tables

[Internal](ReplaySteel/Internal.lean) proves projectivity for recurrence
of marked prefixes followed by a coded string of real quantifiers.
`Internal.causal` gives a contraction for A or a nonexpansive response for B.
The following steps all take place on the model's own sets.

1. [Columns](ReplaySteel/Columns.lean) represents a word by its true
   positions. A real gives a one exactly at digits equal to one.
   `read_write` realizes every internal subset of ω with digits zero and
   one. At index j the key of `start a b` is the ordered pair of their
   cuts of length j+1. Each `push` pairs the old key on the left with the
   next word cut to j+1 on the right. P contains exactly the positive
   entries (j, key) on legal inputs. Unused entries have no effect.
2. `unpack_zero` splits the two public columns and `unpack_join` converts
   another right join to a push. `prefix_key` proves by internal induction
   that agreement through length 2^(d+1)·(j+1) suffices for equality of
   the entire key at j. Extra visible digits are discarded. `mark_iff`
   characterizes all marked lengths and `mark_at` gives the exact bit
   there. [Binary](ReplaySteel/Binary.lean) proves `recurrence` in both
   directions using strict growth and cofinality of these lengths.
3. `binary_zero` and `binary_step` specify a separate minimax recursion
   over the power set of ω. With k tail columns already played and i+1
   left, the next tail is number k+1. It is existential when k is even.
   `polarity` proves that i belongs to `pattern d` exactly in this case
   when k+(i+1)=d. `correspondence` proves the equivalence with
   `levels (marks P d) (pattern d) i` at every split k+i=d. Its induction
   predicate is definable in the model. `joint_payoff` specializes to k=0.
4. [Policy](ReplaySteel/Policy.lean) codes a policy by its positive
   (index, observed word) pairs. Side 0 is A, side 1 is B. In
   `binary_causal`, either A has one policy making the binary payoff
   true for every B stream, or B has one making it false for every A
   stream. `decode_reply` uses the allowed j or j+1 bits and proves
   equality with the decoded causal response. `restrict_reply` proves
   that restricting the policy and the input commutes with reply.

### From binary policies to internal finite horizons

The proof follows feedback directly. The [original Replay game](../Replay/Game.lean)
and its theorems are unchanged.

* [Free](ReplaySteel/Free.lean) constructs a free ultrafilter on the
  model's ω. It enumerates the internal subsets in ordinal order and
  enlarges a directed base starting with all final segments.
  [Limits](ReplaySteel/Limits.lean) proves that the limit of a family of
  finite words can be any internal stream. Internal finite intersection
  gives agreement on any fixed internal prefix. `reply_limit` and
  `output_limit` handle the restricted policies and clipped outputs.
  [Families](ReplaySteel/Families.lean) proves `family_iff` by induction
  over the remaining tail moves and `ready` for arbitrary table families.
  No coherence between horizons is required.
* [Windows](ReplaySteel/Windows.lean) chooses a single right endpoint for
  an internally finite history. A row on side A has unbounded hits in
  its limit. A settled B row has no limit hit at or beyond the old cut.
  The check concerns all old rows on the half-open window. The fresh row
  settles by the new cut and is first inspected on a later round.
* [Finite](ReplaySteel/Finite.lean) codes a position by remaining budget,
  cut, indexed registrations, indexed saves and indexed rows. With l rows
  there are l+1 registrations. A job stores its side, table, played and
  remaining tail counts, and column keys. `Closed n d F W` says W is a
  set of losing nodes whose claims obey the move rules, written
  contrapositively. `Wins` and `WinsTail` exclude membership in every such
  internal set. This formulation avoids an external recursion on possibly
  nonstandard budgets.
* [Histories](ReplaySteel/Histories.lean) uses internal choice to combine
  horizon-dependent challenges. Projection commutes with appending a
  registration, save or row. [Tails](ReplaySteel/Tails.lean) treats new
  public plays and saved jobs, saving before **every** move including
  replays. [Horizons](ReplaySteel/Horizons.lean) inducts on remaining
  budget. The actual output determines the next table, with a fresh
  policy even on a repeated designation. `many` gives a large set of
  horizons against all boards and refutations simultaneously.
* [Minimax](ReplaySteel/Minimax.lean) proves the positive recursion
  equations `win_zero`, `win_step`, `tail_zero` and `tail_step`. The
  `cover` lemma combines refutations over a set of options so that
  existential moves are independent of the refutation. In particular
  `feedback_iff` gives the quantifier order in `RWin`. For every map from
  starts to tables there is a legal opening policy winning against all
  refutations. [Boards](ReplaySteel/Boards.lean) specializes this to the
  original board rule. `board_output` checks the positive entry
  ((j, key), start cut to j+1) at exactly j<n. The initial start is the
  empty set of one positions. `dBoardWin` verifies definability.

## Numerical feedback on the model's omega

Status: Lean-checked at a170965d. The finite game, arithmetic formulas and library pins are unchanged.

The results below are in `ReplaySteel.Internal.Numerals` unless marked
otherwise. The host interface takes a small model `V : Type` with
`[L.Structure V] [IsZFC V]`. Its numbers `NatObj V` are elements of V
belonging to its omega, ordered by membership. There is no standardness
or external well-foundedness hypothesis.

* [Numerals](ReplaySteel/Numerals.lean) proves `encode`, `onto`,
  `bit_ext`, `bit_lt` and `key_spec`. Internal induction handles
  arbitrary lengths. The least significant digit is at zero.
  `word n x` ignores higher positions. A key has a delimiter at n
  and no higher digit. [Powers](ReplaySteel/Powers.lean) proves
  `single`, `below_pow` and `interval`.
* [Addresses](ReplaySteel/Addresses.lean) proves `addresses` for
  (a+b)²+a using SetModel addition and recursively defined multiplication.
  [Sections](ReplaySteel/Sections.lean) proves `Finite.section_exists`
  for graphs with the required bounds and left injectivity. The suffix Y
  ranges over the entire internal omega. [OmegaBinary](ReplaySteel/OmegaBinary.lean)
  constructs `probe V` and `binary V : Replay.Host.Binary (probe V)`.
  `section_number` supplies a literal `Host.Relay.sectionCode` witness
  for every n, G and u. The decoder chooses the first set bit through t,
  defaulting to zero. This constructs a semantic host. An interpretation
  of the full PA language and proof calculus is separate.
* [TupleSection](ReplaySteel/TupleSection.lean) proves `pack_start`,
  `pack_push` and `section_entry`. At internal depth d, `stack` peels
  the last column from each left-nested pair and prepends its prefix
  key to the numerical suffix. For every r in `states d.val`, j < n and
  section p at u, the actual board at `word n.val u.val` contains
  (j,r(j)) exactly when p has the bit at the pair of j with the packed
  tuple. The start prefix has length j+1. `board_opening` uses zero.
* [PolicyNumber](ReplaySteel/PolicyNumber.lean) proves `policy_number`
  and `PolicyCode.reply_eq`. One number works for all opposing words.
  Set side zero (A) sets the policy low bit to one and observes j bits.
  B clears that bit and observes j+1. `Finite.numerical_tail` and
  `PolicyCode.parity` give the existential move at unequal numerical bits.
* [FeedbackNumbers](ReplaySteel/FeedbackNumbers.lean) uses
  `Arith.Relay.eval_sectionCode` in `section_formula`.
  For positive internal k, `opening_numbers` turns `BoardWin k.val k.val n.val`
  into `OpeningNumbers k n G` for every numerical board G. Under
  `WoodinSequence f`, `numerical_horizons` gives a common n > k for all G.
  The opening supplies a numerical section and policy, with `WinsTail`
  for every numerical opponent and reply satisfying the move equations.
  `PolicyCode.reply_number` shows such replies exist. `output_iff`
  identifies the output digits with the true output cut. `finish_numbers`
  takes a winning completed tail, with its state and section, to the next
  section, policy, inspection and winning internal record for every
  representative of the output.
* [ColumnView](ReplaySteel/ColumnView.lean) proves `public_start`
  and `public_push` for the public pair under tail packing.
  `uniform_output_iff` uses the public pair and `Reads U Z r`, which
  says exactly what the H table reads on this tail. Under this view
  condition, the corresponding public pair, a valid policy and section,
  state membership and a winning completed tail, `finish_uniform`
  gives existence of a `Host.Uniform.output` and a continuation for
  every such output. Its inspection and next record are still sets.

### Uniform certificates and opening books

[Restrict](ReplaySteel/Restrict.lean) proves `cancel_restrict` and
`restrict_suffix` by internal induction. Equal full codes at equal
lengths force equal accumulators and equal restricted codes with any
common accumulator. This also proves that appending a word depends only
on the code. [Bounds](ReplaySteel/Bounds.lean) bounds every suffix and
proves cancellation and bounds for the four-field addresses.

[ViewTable](ReplaySteel/ViewTable.lean) proves `shared_view`, constructing
one number H covering every internal length through d and every legal
tuple at a positive horizon. [Prepend](ReplaySteel/Prepend.lean) proves
`prepend`, the change of direction between actual pushes and prepending
in the closure formula. [AppendTable](ReplaySteel/AppendTable.lean)
constructs L and J by Separation and binary encoding.
[TableRead](ReplaySteel/TableRead.lean) proves `Tables.rep_iff`,
`Tables.add_iff`, `Tables.view_iff`, `Tables.append_exact` and
`Tables.reads`. Thus the view hypothesis of `finish_uniform` is available
for the full suffix of an internal state at the given depth.
[TableClosed](ReplaySteel/TableClosed.lean) proves `uniform_tables`.
For any positive internal n and any internal d, the same L, J and H
satisfy the original `Host.Uniform.closed` for every capacity.

[Capacity](ReplaySteel/Capacity.lean) gives `capacity n d`.
`pack_bound` and `strategy_bound` cover every queried position.
`output_congr` and `policy_congr` allow a ticket to use truncated keys
even when the original section has higher bits. A ticket alias need
only agree on the output test. It need not itself satisfy every
unrestricted suffix query in `sectionCode`.

[Ledger](ReplaySteel/Ledger.lean) gives `insert_digit`, `insert_ticket`,
`Rows.insert` and `Rows.inspect`. The last theorem transfers inspection
from the actual earlier record to all numerical row representatives.

* **From a board win.** `board_numbers` assumes exactly positive k, k<n
  and `BoardWin k.val k.val n.val`. It gives L, J, H satisfying
  `Tables` and `Uniform.closed` at capacity `capacity n k`, and
  `BookOpening k n G` for every G. The latter supplies a literal
  zero-word section, a policy, and a numerical book. Every ticket in
  that book preserves the output test and gives the correct policy
  and winning internal tail for all numerical opponents and replies.
* **From the sequence.** `book_horizons` assumes `WoodinSequence f`
  and a positive internal k. It produces n>k with all these properties
  at once. It uses `board_horizons` with d=k.

[SavedNumber](ReplaySteel/SavedNumber.lean) proves `insert_saved` and
`saved_aliases`. A newly admitted representative has the same index and
suffix, preserves the policy and output tests and gives the same opponent
word. `Tables.append_word` reads the exact next code after pushing a
horizon-length word. `saved_step` takes `Tables`, a legal internal
state at i < D, side agreement and a winning nonterminal tail. It
extends the numerical saves before the move, then supplies both
conditional move obligations with an internal `Continue` and the correct
next suffix. This local theorem does not require a global correspondence
between the numerical and internal histories.

## What remains for target U

Updated by Codex (GPT-6) on 2027-01-02 from [the transfer proof](WOODIN-TRANSFER.md). Status of the new Lean results: Lean-checked at `a170965d`. Not peer reviewed.

The [internal arithmetic proof](OMEGA-PA.md) now covers whole saved histories. [WoodinTransfer](ReplaySteel/WoodinTransfer.lean) proves the required direction of the Woodin comparison. Its theorem `feedback_of_replay` gives satisfaction of `PA.feedback` on the internal numbers of any nonempty small model of the Replay axioms for a Woodin sequence. [`ReplaySteel.Interpret.derivation`](ReplaySteel/Derivation.lean) now gives that translation a finite proof in Replay’s calculus for ZFC with a Woodin sequence. `proof_tape` shows that proof lines passing the Boolean test exist. See [the proof guide](DERIVATION.md) and run `bash check-derivation.sh`. These results are Lean-checked at `d76841c3`. Update by Codex (GPT-6) on 2027-01-02 from the Lean statements. No second reader has checked this comparison. The reverse Woodin comparison is open.

### Earlier account before the two transfers

The [proof guide](../../../results/rw/replay-windows/lean-handoff.md#1-the-exact-targets) asks for a
derivation in the chosen presentation of Wω on its arithmetic. The new
theorems are semantic results about internal set codes. Two bridges remain.

1. First prove preservation of a **definable correspondence for all
   saved jobs** when extending both histories. Require every numerical
   saved job at i < D with a represented suffix to point to an actual
   entry in the internal save list, with matching policy, public pair,
   output digits, remaining depth and suffix. Use `insert_saved`,
   `saved_aliases`, `old` and `last` for the induction step. Also
   require a bound on the support of the save number so that a single
   number can store all nodes. Combine this invariant with arbitrary
   books and rows, then construct bounded
   numerical sets of tail nodes and marked records closed under the
   positive recursion equations. The full goal
   `BoardWin k.val k.val n.val → Host.Relay.Full.win (binary V) k k n`
   for k<n is open. In particular the initial book still leads to
   set-coded `WinsTail`. Passing through `Arith.Relay.eval_every` and the
   [PA translation](../Replay/RelayLower.lean) remains open.
   The existing `PA.feedback_standard` and [Arithmetic](ReplaySteel/Arithmetic.lean)
   evaluate ordinary natural numbers only.
2. Compare the Woodin presentations within the base theory. The
   [project sentence](../Replay/WWoodin.lean) asks for witnesses from
   arbitrarily high rank segments and agreement for A. The upstream
   definition assumes inaccessibility, uses a domain below δ and compares
   the image of A restricted to the critical rank. Derive the required
   internal sequence from the chosen Wω axioms and supply the interpretation
   and proof-theoretic passage to the requested derivation. No equivalence
   of the Woodin presentations is claimed here.

The older compiler needs one list inclusion in [RefLines](../Replay/RefLines.lean) written out. [prepare.sh](prepare.sh) generates that copy for Steel alone. The build script runs it automatically.

## Reproduction

This isolated package pins Lean 4.37.0-rc1 and the two upstream revisions linked above. It builds the existing RW sources directly from the parent directory. The main package keeps its Lean 4.37.1 pin. Four existing files ([Clock](../Replay/Clock.lean), [Service](../Replay/Service.lean), [Burst](../Replay/Burst.lean) and [Simulation](../Replay/Simulation.lean)) now compose list inclusions by applying the two proofs directly. This avoids a difference in how the two Lean releases resolve field notation. The statements are unchanged. From this directory, with Elan and Python 3 installed, run

```sh
bash prepare.sh
lake exe cache get
bash check.sh
```

The full cache download is optional. The following smaller download can replace `lake exe cache get` when disk space is limited. An earlier verification run used it. This version needs Bash 4 or later and GNU grep. It finds the Mathlib modules imported by the two upstream libraries and the local sources.

```bash
lake env true
mapfile -t used < <(grep -rhE '^(public )?import (all )?Mathlib\.' --include='*.lean' \
  .lake/packages/SetModel/SetModel .lake/packages/DerivedModel/DerivedModel ../Replay ReplaySteel \
  | grep -oE 'Mathlib\.[a-zA-Z0-9_.]+' | sort -u)
echo "Fetching dependencies of ${#used[@]} direct Mathlib imports"
lake exe cache get "${used[@]}"
```

**Numerical feedback check.** At revision `60a98f1` the source reports that Lean 4.37.0-rc1 built the pinned sources after the binary cache was unavailable. The focused builds through `lake --wfail build +ReplaySteel.SavedNumber` and `bash check.sh` passed. The source reports kernel replay of all 40 ReplaySteel modules and 156 axiom reports, allowing only `propext`, `Classical.choice` and `Quot.sound`. The separate main package was unchanged.

**Internal bridge check.** This check was made at revision `abea013` of the private working repository. It used the pinned Linux Lean 4.37.0-rc1 toolchain and manifest, built dependencies from source with `lake --wfail build +ReplaySteel.Internal`, then ran `bash check.sh` in this directory with four Lean threads and the default single replay thread. All 86 axiom reports passed and `leanchecker` replayed all 21 ReplaySteel modules, including Arithmetic. The full cache is unnecessary for the source route. The main 4.37.1 package was unchanged and was not rerun in this check.

The two-package run checked revision `634388a1` of the same repository. The Steel package passed 31 axiom reports and Lean's independent kernel checker replayed all eight new modules. The original package passed its examples, all 874 axiom reports and replay of all 253 modules on Lean 4.37.1. Both builds treated warnings as errors. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. The large-cardinal premise is a theorem hypothesis.

**Decision. Continue.** The [finite rules and three-round example](../../../results/rw/replay-windows/README.md#the-finite-question) are unchanged. The model and all codes occur only in the proof. The feedback rule couples permanent strategies, actual outputs as new starts, and the common inspection schedule. The [single-game control](../../../results/rw/replay-windows/one-game-investigation.md) and the [comparison to Taranovsky §6](../../../results/rw/replay-windows/research-status.md#4-originality) remain relevant. The proof leaves priority, independence of ZFC and strictness below LT open.
