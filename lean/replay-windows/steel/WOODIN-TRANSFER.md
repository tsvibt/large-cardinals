> **Provenance.** Imported 2027-01-02. Source: branch codex/rw-woodin-transfer-20270102-results, commit 200dc5378f27, path jobs/2026-12-27-replay-windows/lean/steel/WOODIN-TRANSFER.md in the project's private working repository. Written 2027-01-02 by OpenAI Codex (GPT-6). Status: Lean-checked at a170965d for the named Lean results. Changes at import: provenance header added and references adapted to this repository, source branch recorded in this header and status updated by Codex (GPT-6) on 2027-01-02. Not peer reviewed.

# From Replay rank witnesses to PA feedback

**Later result.** [`Interpret.derivation`](DERIVATION.md) gives a finite proof in Replay’s calculus for ZFC with a Woodin sequence (Lean-checked at `d76841c3`). The account below records the earlier state. Added by Codex (GPT-6) on 2027-01-02 from the new theorem. Not peer reviewed.

OpenAI Codex (GPT-6), 2 January 2027. Started from `70a8295`.
Lean sources tested at 0f376e0.

## Result

[WoodinTransfer](ReplaySteel/WoodinTransfer.lean) proves the upper-bound
direction for a single cardinal, then lifts it along the **same internal
graph**. The namespace is `ReplaySteel.Transfer`. Here `W` denotes
`Replay.Refutation.Hilbert.W` and `rel x y` abbreviates `x ∈ y`.

For `V : Type` with `[L.Structure V] [IsZFC V]`, the hypotheses and
conclusions are

```lean
woodin      (h : W.Woodin rel δ) : IsWoodin δ
sequence    (ho : W.Omega rel o) (h : W.Sequence rel o f) : WoodinSequence f
of_sentence (h : W.infinitelyMany.eval rel s) : ∃ f : V, WoodinSequence f
feedback    (h : W.infinitelyMany.eval rel s) (ρ : ℕ → NatObj V) :
    Fm.raw (probe V) (binary V).key ρ PA.feedback
```

Here `δ o f : V` and `s : ℕ → V`. In this setting `feedback_of_models`
accepts `Models rel W.omegaAxioms` in place of sentence evaluation.
The final theorem also supplies the structure and ZFC laws. It needs
only a nonempty small domain and satisfaction of Replay’s nonlogical axioms.

```lean
variable {D : Type} [Nonempty D] {R : D → D → Prop}

theorem feedback_of_replay (h : Models R W.omegaAxioms) :
    letI := structureOf R
    letI := replay_zfc h
    ∀ ρ : ℕ → NatObj D, Fm.raw (probe D) (binary D).key ρ PA.feedback
```

This is conditional on the indicated model hypothesis. It provides no
model existence, reverse implication or consistency claim. The indices of
ρ are external variable names. Its values and the arithmetic quantifiers
range over the model’s own naturals. There is no countability, transitivity
of D, external well-foundedness, standardness or `FullOmega` premise.

## Comparing one cardinal

The definitions are [WWoodin](../Replay/WWoodin.lean),
[WEmbed](../Replay/WEmbed.lean) and the pinned
[LargeCardinals](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/SetTheory/LargeCardinals.lean).
All ranks, graphs, subsets and inequalities below are internal.

| Issue | Replay | SetModel and the proof |
|---|---|---|
| Cardinal | Limit cardinal δ above ω | `IsInacc δ` is derived by `inaccessible`. |
| Embedding | `W.Elementary` has a graph and a closed relation on tests of ω-tuples | `IsElemEmb` tests `Sat` on every code in Vω and every internally finite assignment. The upgrade is proved on the restriction. |
| Domain | Every ordinal t above δ, for each allowed strength | Choose t = δ⁺. Restrict to Vμ for μ = κ⁺ below δ, with no injection μ → κ. |
| Strength | κ < a < δ | For any l < δ use `W.higher_strength` to take a above both l and κ. This includes l ≤ κ. |
| Critical point | `W.Reaches` fixes each i < κ and gives a < j(κ) | Ordinality of j(κ) gives κ < j(κ), hence `IsCrit`. Restriction preserves these values. |
| Target | Transitive N containing every member of Vₐ | Use the transitive set j(Vμ), which contains Vₗ as a subset. Here j(Vμ) denotes graph evaluation at the set Vμ. |
| Parameter | j(A) and A agree on Vₐ for A ⊆ Vδ | Prove Vₐ ⊆ j(Vκ), transfer intersection, then lower to l and retain the value at A ∩ Vκ. |

### Reading the high witness

* [RankGraphs](ReplaySteel/RankGraphs.lean) proves `pair_eq`, `graph_iff`,
  `fn_iff` and `func_iff` for Kuratowski pairs and functions. `ord_iff`,
  `lim_iff`, `omega_eq` and `level_eq` identify the relevant objects.
  For the last step, induction on ordinals with the given hierarchy graph
  as a parameter proves that its i-th value is `Vs i`.
* [RankFormulas](ReplaySteel/RankFormulas.lean) proves `translate` and
  `indexed` by assigning a fresh slot to each binder of a standard
  bounded formula. [RankEmbedding](ReplaySteel/RankEmbedding.lean) proves
  `standard` from `W.Elementary rel j M N` and an element of M. Internal
  constant graphs and one-coordinate edits discharge the patches in
  [Elementary.preserves](../Replay/WEmbedSound.lean), the underlying
  theorem of [preserves_of_axioms](../Replay/WEmbedModel.lean). This
  yields `SetEmb j M N` for standard formulas.
* [RankImage](ReplaySteel/RankImage.lean) packages a limit t above ω,
  κ < t, transitive N and `SetEmb j (Vs t) N` as `High t κ N j`.
  `High.image_ord` transfers ordinality. For `High.image`, put
  w(i) = Vᵢ on κ+1. Transfer the assertion that for k < i ≤ κ,
  every subset of w(k) belongs to w(i). On the target side this applies
  to sets **in N**. Definable ordinal induction gives N ∩ Vᵢ ⊆ j(w)(i)
  for i in j(κ+1). At i = j(κ), use a < j(κ) and Vₐ ⊆ N.
  With A ∈ Vₜ and `W.AgreesOn rel j A (Vs a)`, `High.agreement` now gives
  j(A ∩ Vκ) ∩ Vₐ = A ∩ Vₐ.
* [RankStrong](ReplaySteel/RankStrong.lean) proves `high_witness` from
  `SmallCard t`, κ < a < t, A ∈ Vₜ and the actual `W.Witness` on Vₜ
  and Vₐ. It returns `StrongEmb A κ a t N j` and the original agreement.
  `woodin_base` and `supply` implement the choices in the table, keeping
  κ and t fixed for A. The witnesses N and j may depend on the strength.

### Why the smaller domain exists

[RankInaccessible](ReplaySteel/RankInaccessible.lean) proves `bounded`.
For any internal function f from α < δ into δ take A = f ∪ {α}.
This lies inside Vδ because δ is limit. No ordered pair is transitive,
so α is the unique transitive member. Agreement above α forces j(α) = α.
A fixed ordinal below the strength must be below κ, since otherwise
j(κ) would be at most that ordinal.

For each i < α raise the strength above the rank of (i, f(i)).
Agreement puts that pair in the image of the marked graph. It cannot
be the marker, so it belongs to j(f). Since i is fixed, f(i) is fixed
and below κ. Thus κ bounds all values, proving regularity of δ.
The pinned [StrongEmb.isInacc](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/SetTheory/DerivedMeasures.lean)
applies already at the high domain. Applying `bounded` to constant
functions gives inaccessible κ above each α < δ, yielding the strong
limit clause for δ. Now `domain` bounds κ⁺ by a β < δ into which
the power set of κ injects, using Cantor’s theorem.

### Internal syntax and restriction

[RankClauses](ReplaySteel/RankClauses.lean) and
[RankSatisfaction](ReplaySteel/RankSatisfaction.lean) prove
`restrict_elementary` for any `StrongEmb A κ a t N j` and X ∈ Vₜ.

1. `finSeq_mem` and `sat_mem` put the assignment set and each truth set
   in Vₜ. Transfer the fixed statements of the atomic, implication and
   universal clauses via `atom_map`, `imp_map` and `all_map`. The latter
   also transfers closure under appending an arbitrary element of j(X).
2. `sat_image` proves agreement of j(Sat X c) and Sat j(X) c on assignments
   in both j(FinSeq X) and FinSeq j(X). It uses SetModel’s definable
   `tc_induction` over all c ∈ Vω, including nonstandard codes. Malformed
   outer shapes have empty truth sets. Atomic indices are fixed by
   [StrongEmb.app_eq_self](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/SetTheory/WoodinEmbeddings.lean).
3. For s ∈ FinSeq X, j(s) is in both assignment sets and equals
   `cmp (lam X (app j)) s`. Its length and indices are below κ even
   for nonstandard lengths. This proves the exact `IsElemEmb` test.
4. `restrict_strong` takes any limit μ with κ < μ < t and l < a.
   Set X = Vμ. Transitivity of j(X) and j(Vκ) ∈ j(X) give the required
   inclusion. A ∩ Vκ belongs to X even when A does not. Evaluating
   the restricted graph there gives the required equality at l.

## From models to feedback and the remaining proof task

[RankModel](ReplaySteel/RankModel.lean) instantiates Replay’s schemes
using `translate` with parameters above the input slots. `separation`
and `collection` give `zfc` from `Sets.Axioms rel`. For Replacement,
separate the domain where a value exists, collect and separate the
range. Uniqueness ensures no value is missed. `replay_zfc` uses
[W.omega_models](../Replay/WSequence.lean) with `structureOf R`.
The same equivalence supplies `W.Omega` and `W.Sequence`.
Pointwise `woodin` gives [WoodinSequence](ReplaySteel/Sequence.lean)
on the whole graph, so [internal_feedback](ReplaySteel/OmegaSentence.lean)
applies. See [OMEGA-PA](OMEGA-PA.md) for the arithmetic and determinacy steps.

**Open step for [target U](../../../results/rw/replay-windows/lean-handoff.md#1-the-exact-targets).**
Give the object-language interpretation of `PA.feedback` on ω in Replay’s
set syntax and prove its evaluation agrees with the displayed raw
satisfaction in arbitrary models. Then use a checked completeness or
proof translation argument for the chosen calculus to obtain the formal
Wω derivation. The theorem here ends at model satisfaction.

## Reproduction and verification

Run from the isolated `lean/steel` directory. The unchanged toolchain
and manifest pin Lean 4.37.0-rc1, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`,
SetModel `97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296` and DerivedModel
`ccfb972cc40da8130a08e8a6a4b03bd5ccec3346`. This run used the pinned
source route directly, with shallow Git checkouts at the manifest
revisions. The Linux Lean release archive passed its SHA-256 check.
The Mathlib cache is optional.

**Run `bash prepare.sh` before a direct build on a fresh checkout.**
The new Replay imports reach `RefLines.lean`, where Lean 4.37.0-rc1
rejects list-subset field notation in `Derives.emit`.
[prepare.sh](prepare.sh) generates the Steel-only source for
`Replay.RefLines` under `.lake/compat`. A diff against the parent
showed one changed proof line, applying the two inclusions explicitly.
The declaration statements and all parent sources are unchanged.
`check.sh` runs preparation automatically.

```bash
export LEAN_NUM_THREADS=6
bash prepare.sh
lake --wfail build +ReplaySteel.WoodinTransfer +ReplaySteel.OmegaSentence +Replay.WWoodin
lake env lean -DwarningAsError=true WoodinAudit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v \
  ReplaySteel.RankGraphs ReplaySteel.RankFormulas ReplaySteel.RankModel \
  ReplaySteel.RankEmbedding ReplaySteel.RankImage ReplaySteel.RankStrong \
  ReplaySteel.RankInaccessible ReplaySteel.RankClauses \
  ReplaySteel.RankSatisfaction ReplaySteel.WoodinTransfer
bash check.sh
```

All commands passed at the tested revision. The focused build completed
3,366 jobs, [WoodinAudit](WoodinAudit.lean) reported 40 declarations and
focused kernel replay covered all ten new modules. The full warning-as-error
builds completed 3,378 and 3,380 jobs. The audit validated 241 reports
allowing only `propext`, `Classical.choice` and `Quot.sound`. Single-thread
kernel replay passed all 61 Steel modules. A fresh local Steel rebuild
with the dependencies retained also passed at `e1ccca8`, before the final
generalization to arbitrary Replay models. The separate parent package
on Lean 4.37.1 was outside this run.
