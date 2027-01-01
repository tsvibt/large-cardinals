> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/F-SUPPORT.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 1 link remapped, 1 private link removed, remarks on build runs and branches restated or cut. Not peer reviewed.

# F in Lean · Critical levels and block restart

This part of [the full-domain triples formalization](TRIPLES.md) supplies the critical-level argument for the [completed upper bound](Cardinals/Triples/TwoHuge.lean) and the restart step for the lower bound. The additional set graphs and arithmetic arrays occur in the proofs only.

## Upper bound

[The cardinality argument](TREE-CARDINALITY.md) proves items 1 and 2 below and supplies induction on old widths for item 3. [TreeAdmission](Cardinals/Triples/TreeAdmission.lean) proves the required induction step. The original reduction is [upper_of_tree_sizes](Cardinals/Triples/TreeSizeReduction.lean). It feeds [upper_of_tree_families](Cardinals/Triples/TreeComparison.lean). In an arbitrary membership model of ZFC let $H$ witness the order-two measure, let $j$ have critical sequence $κ,λ,ν$, and write $F_t$ for the source level of the concrete forest. Lean uses `d` for $ν$ in this theorem.

The following three statements together suffice for the derivation of F over ZFC + H(2).

1. For each $r<κ$ there is $b<κ$ with an injection $F_r → b$.
2. There is an injection $F_{ν+1} → ν$.
3. For $κ<t≤ν+1$ in the target, the target level of the image forest has underlying set $F_t$. Here $t$ on the right means its underlying ordinal. The width induction supplies the fact that $F_t$ belongs to the target.

The second item reverses the easy injection. Distinct initial masks give the easy direction. [TreeEnumeration](Cardinals/Triples/TreeEnumeration.lean) proves Schröder–Bernstein with internal separation and choice, so the two injections give the exact bijection used for the embedding graph.

**Why the comparison starts above κ.** At any inaccessible $μ$, assume $|F_r|<μ$ for $r<μ$. Theorem `Forest.occurs_earlier` in [TreeLimit](Cardinals/Triples/TreeLimit.lean) descends inside a raw tree. Regularity bounds the mask and the earlier widths of every child simultaneously. Above both bounds the node restricts to itself. Uniqueness of the cut puts it into the earlier level. Padding gives the converse in `Forest.limit_iff`.

[TreeCritical](Cardinals/Triples/TreeCritical.lean) proves that the target sees κ as inaccessible. It collapses short sequences to prove regularity and transfers each small power-set bound separately. Each level strictly below κ is a short image with no extra elements. The two unions at κ therefore agree as well. Theorems `levels_through_gap` and `fixed_at_gap` give the precise comparison and fixed-point field at the other thread's `H.gap`. These use only item 1.

[UltraHereditary](Cardinals/Triples/UltraHereditary.lean), [UltraNode](Cardinals/Triples/UltraNode.lean) and [TreeLabelClosure](Cardinals/Triples/TreeLabelClosure.lean) separate membership in the target from fixation. Width induction handles child indices. Descent in the raw code handles child values. Padding turns the single top bound into covers of every earlier family. Theorems `old_level_and_graph` and `old_level_mem` use item 2. Membership of a source family in the target by itself gives no equality of the two recursive constructions.

**The bound in item 2.** At $μ+1$, under the same strict bounds below $μ$, `Forest.exceptional_unique` proves that every proper node of length $μ$ has the same code. Stop at that node, keeping it distinct from the empty label. Theorem `Forest.stopped_bound` gives each tree a single $d<μ$ bounding all remaining lengths and every mask entry other than $μ$. The set witnessing `Stopped` contains the root and is closed under all children away from the two stopping cases. Use `stopped_iff` to unfold this one step. Theorem `Forest.stopped_short` bounds the set of codes for each fixed $d$. Theorem `Forest.card_succ` combines these estimates in [TreeCardinality](Cardinals/Triples/TreeCardinality.lean).

## Lower bound

The new results implement the limit step in §§4–5 of the [iterated ineffability draft](../../results/f/full-domain-triples/drafts/F-iterated-ineffability.md). They work in arbitrary PA models. All of the lengths may be nonstandard.

* [BottomSupport](Cardinals/Triples/BottomSupport.lean) bounds a path by codes of initial segments in the label preorder. The bound $s$ in `Present.bound` is the internal natural code of the carrier. Theorem `present_cut` identifies the initial segment of numbers available at each time.
* [BlockBudget](Cardinals/Triples/BlockBudget.lean) proves that the entire numerical graph, including a successor array for $K=2a+10$, exists at a time exactly when $p=K(m+2)$ and $p$ is present there.
* [BlockRestart](Cardinals/Triples/BlockRestart.lean) turns a supported reply into a fresh future, keeping the source, pairing row and current column. The state predicate omits height and remaining length. Its definability supplies the internal PA induction used in [Descent](Cardinals/Triples/Descent.lean).
* [LimitCommand](Cardinals/Triples/LimitCommand.lean) contains `Code.Internal.Block.limit_restart`. With the outer command in the state, the required rank bound, a base column and retained data, the transition takes $(b+1,0,h+1,l+1)$ to $(b,m,h,K(m+2))$ for some positive $m$. One last edge is spent. The new length is larger than `required a m + 1` and smaller than $s$. It can depend on the actual configuration.

The remaining interpretation work includes instantiating the failure test and retained data, justifying the command on the chosen names, and producing an initial active state. For that same state, `Block.rules` takes a successor transition costing at most $2a+5$ and a terminal impossibility with $a+2$ edges. Apply `Descent.Rules.noStart` to its output. This component does not supply the independent formal proof coding for reflection.

## Integration and checks

The command calculus and the forest come from parallel work and are used unchanged. The import roots of this part are `Cardinals.Triples.LimitCommand` and `Cardinals.Triples.TreeSizeReduction`. The [reflection work](REFLECTION.md) is independent. Use the [project checks](check.sh) with the pinned Lean toolchain. The project-wide axiom audit includes both new roots through `import Cardinals`.
