> **Provenance.** Imported 2026-12-31. Source: branch cardinals/unf-variants, commit a87919a0b174, path jobs/2026-12-29-unf-variants/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped, 1 link to unpublished material reduced to text, dateline label restated, a dead reference replaced by a pointer to the LaTeX source. Not peer reviewed.

# Variants of copying jumps with unique normal forms

29 December 2026 · Research notes · Paper proofs for review, no Lean verification

[LaTeX source of the 11-page note](UNF-variants.tex) (compile it to get the page numbers used below) · [Original UNF statement and upper proof](../copying-jumps/Normal-forms.md)

## Where to start

For an equivalent statement of UNF, read pages 1–3. For the shortest candidate, read page 7. Its iteration question uses a total left-distributive table with the exponent-two preorder. The exponent differs from the one in [Full-Domain Triples](../../f/full-domain-triples/README.md).

| Version | Result argued in the note | Pages |
| --- | --- | --- |
| Table on a total preorder | Equivalent to UNF over PA. Connected components suffice in place of confluence. | 1–3 |
| Table on a linear order | Implies UNF over PA. Proposed upper bound from one Vopěnka cardinal. Fourth component minimum 18 versus 13 for the preorder. | 1, 4–6 |
| Iteration question | Gives the copying and distributivity hypotheses of the [set interpretation](../copying-jumps/UNF-sets.md). Its relation to full UNF is open. | 7–8 |
| Total table with confluence, supply and a filtration by congruences | Implies UNF over PA. Proposed upper bound from one Vopěnka cardinal, using the [F upper audit](../../f/full-domain-triples/reports/F-upper-bound-audit.md). | 8–10 |
| Pure magma and a game | The magma recovers UNF over PA. The game is a weakening. | 11 |

## Next proof questions

1. Can larger UNF systems be converted to ordered tables? Distinct jump endpoints and reflection of endpoint status on proper inputs suffice. The four-component minima rule out preserving the minimum chain size.
2. Can the iteration question recover the label fixation used in the [rank embedding draft](../copying-jumps/UNF-embeddings.md)? Test the least congruences on page 8. Recovering confluence is a separate issue.
3. Audit the priority construction on pages 5–6. Check the common depth of competing requests and the test for membership of the current target in the retained predicate. In the filtration proof, keep the actual ordinal successor distinct from the next visible level.

[priority.md](priority.md) gives the longer recursion with cofinally many targets per request. [total.md](total.md) gives the tree construction and additional alternatives using distinguished rows or paired levels. Its short statement still includes confluence. Page 7 of the PDF removes that condition. The note does not independently verify the earlier large-cardinal lower bounds.

## Reproduce the example

Run `python3 check_unf.py` with assertions enabled. It checks the 19-point witness, roots 0, 1, 4, 18, unique normal forms, supply, and 760 distributivity instances. The counting proof of minimality is on page 4.

Run `python3 search.py` for the exploratory search that found this witness. It restricts peak positions to inactive rows and stops at its first solution. The search alone does not establish minimality. Both scripts use the Python standard library.

Compile `UNF-variants.tex` twice with XeLaTeX to rebuild the PDF.
