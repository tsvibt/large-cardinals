# Target U in Replay’s Hilbert calculus

> Provenance: imported 2027-01-02 into the public repository.
> Source: the project's private working repository, branch codex/rw-derivation-20270102-results, commit 5d9a47e7dec3, path jobs/2026-12-27-replay-windows/lean/steel/DERIVATION.md
> Written: 2027-01-02 by OpenAI Codex (GPT-6).
> Status: draft. Verification in the original text is reported by the source.
> Changes at import: provenance header added and references adapted to this repository by Codex (GPT-6). Not peer reviewed.
> Depends on: the package pins and the modules named below.

2 January 2027 · OpenAI Codex (GPT-6) · started at `200dc53`

The target is [U in the handoff](../../../results/rw/replay-windows/lean-handoff.md#1-the-exact-targets).
Here Wω uses Replay’s own rank-segment sentence with one graph on the
model’s whole ω. RW is the interpretation of the closed PA formula
[`Replay.Host.PA.feedback`](../Replay/RelayLower.lean).

## Exact statements

Import `ReplaySteel.Derivation`. The display below uses
`Replay.Refutation`, `Replay.Refutation.Hilbert` and `ReplaySteel.Interpret` as open namespaces.

```lean
theorem derivation :
    Proof (Sets.system Fol.Axiom [W.infinitelyMany]) Infer feedback

theorem textbook :
    Proof (fun f => Fol.Textbook f ∨ W.omegaAxioms f) Infer feedback

theorem proof_tape :
    ∃ s m n, readCell s m n = feedback.code ∧
      (List.range (n+1)).all (checkLine
        (localRule (extend (Sets.base Fol.test [W.infinitelyMany]))) s m) = true
```

These are external existence statements about **finite syntactic proofs**.
The logical basis in `derivation` is `Extend` applied to the union of
`Fol.Axiom` and the nonlogical axioms. The two rules are modus ponens
and generalization. `Fol.to_textbook` gives the second presentation.
`proof_lines` uses `Sets.system_adequate`, `Adequate.write` and
`derives_iff`. The last theorem encodes the lines by [remainder tape](../Replay/RefTape.lean).
It checks every index through n using [checkLine](../Replay/RefBool.lean).
The existing `checkTape` specifically requires final code 1 (falsity).
Here the last cell holds the interpreted RW code. The proof is
nonconstructive and does not print the potentially enormous tape.

## Arithmetic interpretation

* [OmegaSyntax](ReplaySteel/OmegaSyntax.lean) builds actual `Hilbert.Form`
  trees using `W.Pred`. `value o v t z` says that slot z holds the value
  of t, with ω in o and source index i mapped to v i. Two subterms get
  distinct existential result names before either subterm is interpreted.
  `sumP` asks for a function ω → ω starting at x and taking successors.
  `productP` starts at zero and adds x to the previous value. Both
  require the requested result at y. `sumP_eval` and `productP_eval`
  unpack these predicates for an arbitrary membership relation.
* [OmegaGraphs](ReplaySteel/OmegaGraphs.lean) proves `run_iff` for a
  definable trajectory F on internal ω. The graph of F supplies a
  witness. In the other direction, definable induction on i proves
  that the supplied graph takes value F(i) using the graph as a parameter.
  The step equivalence is needed only at F(i). This gives `sum_iff`
  and `product_iff` for `SetModel.addN` and `Internal.Numerals.times`.
  The result z is arbitrary, with no numericality premise.
* [OmegaInterpretation](ReplaySteel/OmegaInterpretation.lean) uses any
  small `V` with `[L.Structure V] [IsZFC V]`. `Matches o n k v s ρ`
  places ω below n and matches exactly the required initial k indices
  of the arithmetic assignment ρ to slots below n. `Matches.keep`
  preserves this under a graph witness. `Matches.bind` pushes the next
  name and the same internal number onto the two environments.
  `value_eval` and `formula_eval` prove equivalence with `Tm.raw` and
  `Fm.raw` for every `PA.PureTm` and `PA.Pure` respectively. Quantifiers
  range over `NatObj V` by guarding set quantifiers with membership in ω.
  The pure compiler’s fallback branches cannot be used in these proofs.
  `expanded_eval` covers **all** `Arith.Fm Empty` via `PA.translate`,
  [omega_translate](ReplaySteel/OmegaPA.lean) and `Fm.raw_eval`, assuming
  only that s agrees with ρ below the source arity. `expanded_every`
  identifies the translation of `Arith.Relay.every` with `feedback`.
* [OmegaScope](ReplaySteel/OmegaScope.lean) proves the scope invariant
  by induction on the source terms and formulas. `feedback_scope` gives
  `feedback.inScope 0 = true` and `feedback_closed` gives `Fol.Fresh`
  for every name. `feedback_eval s ρ` uses both components of
  `PA.feedback_closed`. Neither assignment has any side condition.
* [Derivation](ReplaySteel/Derivation.lean) proves `consequence` for
  every nonempty `D : Type`, every relation R on D and every assignment s.
  From `Models R W.omegaAxioms`, [replay_zfc and feedback_of_replay](WOODIN-TRANSFER.md)
  supply the ZFC laws and the [internal PA result](OMEGA-PA.md).
  `feedback_eval` gives `feedback.eval R s`. Choosing the all-zero
  arithmetic assignment here is legitimate because the formula is closed.

## From consequence to proof

The following declarations are in `ReplaySteel.Henkin`. The existing
[FolEquivalence](../Replay/FolEquivalence.lean) translates finite proofs.
The model-to-proof direction uses a new completeness argument.

1. [HilbertWitness](ReplaySteel/HilbertWitness.lean) distinguishes global
   theorems from finite local hypotheses used by modus ponens.
   `Local.discharge` proves deduction and `Local.gen` requires freshness
   in each hypothesis. To refute ∀i a consistently, pick j above all
   names of the context and formula. If the instance a[j/i] were
   derivable, generalize j. `rename_back` proves the reverse substitution
   is free for j and recovers a despite shadowing. The implication
   (∀j a[j/i]) → a is global, so generalize **that implication** at i
   and use freshness of i in the antecedent. This avoids generalizing
   i across hypotheses which could mention it. `witness` then follows
   by double negation elimination.
2. [HilbertExtension](ReplaySteel/HilbertExtension.lean) uses increasing
   finite contexts. `extend_context` decides each enumerated formula and
   adds a counterinstance for each denied universal. Modus ponens in
   the union uses the later of the two stages. `Complete.high_name`
   obtains representatives above any bound by denying that every value
   differs from a given name.
3. [HilbertModel](ReplaySteel/HilbertModel.lean) quotients names by
   proved equality. The equality schemes give `Complete.mem_transport`.
   `Complete.truth` inducts on logical depth at the canonical assignment.
   For universal elimination choose an equal representative beyond all
   names of the body, use free substitution and `eval_subst`, then use
   the induction hypothesis at unchanged body depth. A denied universal
   already has a fresh counterinstance. `Complete.models` generalizes
   global theorems over their finite support and successively specializes
   the resulting semantic quantifiers to the desired assignment.
   Thus even **open** Separation and Collection instances hold at every
   assignment. `completeness` starts with a locally denied conclusion,
   enumerates by `decode_code` and obtains a nonempty small countermodel.

The conclusion has no model-existence premise, external well-foundedness
assumption, standard-ω hypothesis or additional theory axiom. It concerns
the specified formulation of Wω. Comparison with other formulations of
Woodin cardinals, consistency and reverse bounds are separate questions.

## Import names and reproduction

The source paths here are relative to the isolated Steel package.
The parent modules imported directly are `Replay.WSequence`,
`Replay.RelayLower` and `Replay.FolEquivalence`. In particular
`W.infinitelyMany` comes from WSequence, while `W.sentence` in WWoodin
is the single-cardinal assertion. The arithmetic namespace is
`Replay.Host.PA` and the set language lives in
`Replay.Refutation.Hilbert`. The definition of `Proof` itself lives
one namespace higher. The scope proofs use `W.pair` and `W.disj` explicitly.
Importing the arithmetic modules also exposes `Arith.pair` and
`Hilbert.disj`, which have different types. These are the names
on the supplied branch.
For a separate public tree compare those imports and the transitive
`Replay.RefLines` path used by [prepare.sh](prepare.sh). No public fork
is required or assumed. The parent package retains its Lean 4.37.1 pin.

Use Lean 4.37.0-rc1, Mathlib `31ce06ea`, SetModel `97f30e79` and
DerivedModel `ccfb972c` from the unchanged toolchain and manifest. Follow
the [Steel build instructions](README.md#reproduction) or build the
manifest revisions from source as in [WOODIN-TRANSFER](WOODIN-TRANSFER.md#reproduction-and-verification).
From this directory run

```bash
export LEAN_NUM_THREADS=5
bash prepare.sh
lake --wfail build +ReplaySteel.WoodinTransfer
bash check-derivation.sh
bash check.sh
```

Both checks call preparation, treat warnings as errors, validate every
requested axiom report and use single-thread kernel replay by default.

## Verified result

At dd21fdd
on 2 January 2027 all commands above passed. The run used the pinned
Linux x86-64 Lean release (compiler commit `0b77e129`) and shallow Git
checkouts at the manifest revisions, building dependencies from source.
The WoodinTransfer build completed 3,374 jobs. The focused build
completed 3,382 jobs, [DerivationAudit](DerivationAudit.lean) validated
42 reports and `leanchecker` replayed all eight new modules. The full
Steel checks completed 3,394 and 3,396 build jobs, validated all 283
reports and replayed 69 modules. The only foundational axioms reported
for `derivation`, `textbook` and `proof_tape` were `propext`,
`Classical.choice` and `Quot.sound`.

There is no remaining proof obligation for target U under this
interpretation. The separate 4.37.1 parent package was unchanged and
was not independently rebuilt. The final documentation update changes
no checked sources or scripts.
