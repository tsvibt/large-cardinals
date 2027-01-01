> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-probabilistic-square-roots, commit bb49ab2de817, path jobs/2026-12-27-f-probabilistic-square-roots/REVIEW.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (the reader was an AI agent). Changes at import: 3 links remapped. Not peer reviewed.

# Adversarial review of the equivalence

Three independent subagents read the [proof draft][draft] against the [original F][F]. One concentrated on the forward reduction, one on the reverse reduction and one on the entire argument, including the quantifiers and arithmetization. This file summarizes their reports and the changes in the [revised proof](README.md).

**Verdict.** All three judged the mathematical reductions sound on paper. All three identified a notation error in the theorem. The revised statement consistently uses $\mathsf{PS}$ for the probability assertion. The project already uses $P$ for the weaker triples-only assertion. The proof does not give a reduction from that assertion to F.

## Points checked

| Potential failure | Resolution |
| --- | --- |
| Identifying equal levels might break multiplication. | Section 2.1 only generates a congruence from tied roots and their right products. The predecessor argument checks closure under further right multiplication. The class of $e$ stays a singleton. |
| A desired root might have no diagonal preimage that can be copied safely. | Discarding the first two marks gives a triple ending at each retained mark. The original triple rule includes the last one. Equation (3) gives a non-root preimage. |
| Duplicating labels might break left distributivity when a product is $e$. | The identity row preserves its argument, and in this case the other inner product is already an old label. Old witnesses still work and every predecessor is unchanged. |
| Acting by $p$ might fail to be idempotent. | Section 3.2 uses the relation of intersecting forward orbits. The quotient preserves the root chain even when the original map has nontrivial cycles. The revision makes order reflection explicit. |
| The predecessor condition might leave $xc$ below the top. | Section 3.3 replaces $x$ by $(xc)x$. The proof uses strict increase below the top and still works when $xc=p$, $d=p$, or $d\lt xc$. |
| The recovered order might only work on roots. | Equations (8)–(10) apply to the whole short subalgebra. Section 3.5 now gets both inequalities for the starting level directly from (8) and (9). |
| The highest draw might equal $p$, or a last triple might have no witness. | Keeping $k$ of at least $k+1$ increasing roots handles both. The proof takes at least four draws even when $k$ is small. |
| The union bound or the existence of a good list might require an external limit. | Section 4 gives the integer count, bounds the searches and explains uniformity in PA. |

## Reproducible checks

Run `node check.mjs` from this directory with a recent Node.js. The [script](check.mjs) uses only standard JavaScript. It was executed in a JavaScript runtime during review.

- **Counting.** It checks all $128^3$ distributivity equations in the printed example and counts successful draws using the multiplicity of each diagonal value and the 24 permutations of each four-set.
- **Copying.** It checks closure and all distributivity equations after adding 64 copies of each of four non-roots to a 64-element algebra. The roots and the chosen witness survive.
- **Normalization.** The distinguished row has a two-cycle with an incoming point. The script verifies the orbit congruence, the left identity in the quotient and preservation of the complete root order.
- **Clipping and recovery.** A row outside the short subalgebra has a non-top value at $c$. Its replacement survives. Equations (9) and (10) are tested on every ordered pair, and all lower inputs are checked.
- **Tied roots.** A 61-label example has two different roots at each ordinary level. The script forms the equivalence closure of (5), checks compatibility on every pair and verifies that its 45-element quotient has exactly one root per level.

Expected output

```text
Example: 2923776 successful draws out of 268435456
Copying: 64 to 320 labels, same roots.
Normalization: 67 to 65 labels.
Clipping: 16 to 272 with 64 short labels and 56 lower inputs.
Root quotient: 61 to 45 labels, 6 roots.
```

The reviewers also reported independent finite tests. These included a 520-element algebra in which restricting to $T$ removes half the labels and $J$ sends a non-root to $p$. Its orbit quotient has 129 elements and retains all eight roots. The reverse reviewer checked comparison and transport on all pairs of the resulting 122-element short subalgebra. This larger test is separate from the bundled script.

The finite tests exercise specific steps. The general result rests on the proof in the note. The [existing Lean code][Lean] specifies the original F. The new equivalence has no Lean verification.

[draft]: README.md
[F]: ../full-domain-triples/README.md#the-finite-question
[Lean]: ../../../lean/cardinals/Cardinals/Triples/Basic.lean
