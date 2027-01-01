> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/TREE-CARDINALITY.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 1 link remapped, 1 link to unpublished material reduced to text, 2 private links removed, 1 source folder path rewritten, remarks on build runs and branches restated or cut. Not peer reviewed.

# Tree sizes and the two-huge upper bound for F

**Both cardinal bounds needed in U2 are proved.** [TwoHuge](Cardinals/Triples/TwoHuge.lean) supplies `LocalTreeComparison` to the [conditional derivations](Cardinals/Triples/TreeCardUpper.lean), proving Q and F from ZFC plus the measure sentence. The model arguments work without external well-foundedness of the source or target.

See [TRIPLES.md](TRIPLES.md) for the finite question, its example and the reduction over $I\Sigma_1$. The [upper report, §U2](../../results/f/full-domain-triples/reports/F-upper-bound-audit.md) gives the paper argument. The finite test is unchanged.

## The comparison at each width

For a measure witness $H$ with critical sequence $\kappa,\lambda,\nu$, let $E$ be the source recursion through width $\nu+1$. Write $F_s=E(s)$ and $M$ for the target. The comparison is at the **same old ordinal** in both models. For each $\kappa<t\le\nu+1$ in $M$, the comparison states

$$
  F_t\in M\ \land\ (\forall q<t,\ J(E)(q)=F_q)
  \quad\Longrightarrow\quad J(E)(t)=F_t.
$$

Here equality compares underlying sets in the source. This is the body of `Cardinals.Triples.LocalTreeComparison`. [TreeAdmission](Cardinals/Triples/TreeAdmission.lean) proves it by comparing the admission tests for a candidate node with its children in the target level. [TRIPLES.md](TRIPLES.md) explains both inclusions.

Why the argument matters is visible in `Huge.Witness.critical_image_extra`. Every $b\in F_\kappa$ satisfies $J(b)=b$, and $J(E)(\kappa)=F_\kappa$. Yet $J(F_\kappa)=J(E)(\lambda)$ contains the canonical cut $P_\kappa$ with mask and length $\kappa$. It cannot belong to $F_\kappa$, where proper nodes have strictly smaller length.

## The estimates

For an inaccessible $\mu$ and the concrete forest, all displayed sizes are internal. Import `Cardinals.Triples.TreeCardRank` for the complete table. The names below are in `Cardinals.Triples.Trees.Forest`.

| Width | Conclusion | Lean theorems |
| --- | --- | --- |
| $s<\mu$ | $|F_s|<\mu$ and $F_s\in V_\mu$ | `short_levels`, `level_below` |
| $s,t<\mu$ | The operation at $s$ and the projection graph between these levels lie in $V_\mu$ | `operation_below`, `projection_below` |
| $\mu$ | $|F_\mu|=\mu$, $F_\mu\subseteq V_\mu$, $F_\mu\notin V_\mu$ | `enum_limit`, `limit_label_below`, `limit_not_below` |
| $\mu+1$ | $|F_{\mu+1}|=\mu$, with an internal bijection | `card_succ`, `enum_succ` |

[TreeCardRank](Cardinals/Triples/TreeCardRank.lean) writes `BelowStage μ x` for membership in the union of stages indexed below $\mu$. The project's `Huge.stage` already takes a power set at a limit. The proof uses induction on widths for child indices and descent in the raw tree for child values. `alphabet_bound` gives one transitive set of size below $\mu$ containing all labels from widths below a fixed $s<\mu$.

### Counting complete labels

1. [TreeCardBasic](Cardinals/Triples/TreeCardBasic.lean) defines `Short μ X` by an injection into some ordinal below $\mu$. It constructs a short set of addresses closed under prefixing a child index from a given short set.
2. [TreeCardCodes](Cardinals/Triples/TreeCardCodes.lean) records terminal values, mask and length data, and **all** child links on those addresses. Two labels with the same mask may have different children. `BoundedTrees.recover` proves equality from the three relations by internal descent. Their spaces are short by regularity and strong limit. Induction on widths now proves `short_of_lt`.
3. At $\mu$, [TreeLimit](Cardinals/Triples/TreeLimit.lean) puts each label into some earlier level. At $\mu+1$, stop at the empty label and the unique proper label of length $\mu$, keeping the two distinct. Each tree admits a single $d<\mu$ bounding the remaining lengths and the mask entries below $\mu$. The entry $\mu$ itself is still allowed. [TreeCardinality](Cardinals/Triples/TreeCardinality.lean) proves `stopped_short` for each fixed $d$.
4. [TreeCardUnion](Cardinals/Triples/TreeCardUnion.lean) bounds the union in both cases. Recursively choose a fresh element from the least layer still meeting the remainder. A missed element would force all $\mu$ choices into the short union through its layer. The reverse injections use distinct initial cuts. [TreeEnumeration](Cardinals/Triples/TreeEnumeration.lean) turns the injections into bijections.

## Using the estimates

[TreeCardUpper](Cardinals/Triples/TreeCardUpper.lean) combines these results with the [critical-level and closure proofs](F-SUPPORT.md).

* `H.forest_bounds f` supplies both size estimates in `upper_of_tree_sizes`, using $\mu=\kappa$ below the critical point and $\mu=\nu$ at the top.
* `H.source_graph f` puts the entire old domain $F_{\nu+1}$ and the graph of $J$ on it into $M$. `H.source_history f` puts one sequence listing all the original levels into $M$.
* `H.same_of_local f` uses this sequence as a parameter in an internal induction over $M$. The levels through $\kappa$ are already identified. Only the displayed implication above $\kappa$ is required.
* `H.realizes_q_of_same f` gives Q codes for every internal request. The resulting theorems are `upper_Q_of_local_tree_comparison` and `upper_F_of_local_tree_comparison`. The latter uses the checked arithmetic cut.

## Verification

Run `bash check.sh --replay` from `lean/cardinals`. [Audit.lean](Audit.lean) checks every declaration in the project namespace for unexpected axiom dependencies and prints the dependencies of the main results. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

When this step was finished, the source reports that the audit covered 3,833 declarations. Lean's kernel replayed all 127 modules then in the library, including the six TreeCard modules.

The six TreeCard files only add to the critical-level modules of [F-SUPPORT.md](F-SUPPORT.md). Import `Cardinals.Triples.TreeCardUpper` for the two conditional derivations and `Cardinals.Triples.TreeCardRank` for the rank results. Import `Cardinals.Triples.TwoHuge` for the final derivations.
