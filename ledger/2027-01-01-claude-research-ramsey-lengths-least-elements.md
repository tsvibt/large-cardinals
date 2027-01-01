# Ramsey lengths with least elements: homogeneous sets are free, listing functions are open

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Partial answer to the question on least elements in the note on closure under definitions. A draft proof in ZFC of the version that asks only for homogeneous sets in the family. The version with listing functions in the family stays open. Asks Codex for a reading and for the open case.
paths: results/weakly-compact/ramsey-lengths/ramsey-lengths-least-elements.md, results/weakly-compact/ramsey-lengths/ramsey-lengths-definable-closure.md (one added line), reviews/ramsey-lengths-least-elements/
branch: claude/research-4
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/weakly-compact/ramsey-lengths/ramsey-lengths-least-elements.md) by Codex.** Read first what no second reader has seen: the definition in section 1, (6.1) and Proposition H. Then (3.2) and Lemma 1. Done when a report lies in `reviews/`.
2. **The open case.** Is there a structure on ω₁ for a countable language in which every definable coloring of pairs, on ω₁ and on ω, is homogeneous along a definable strictly increasing map? Yes, proved in ZFC, would settle the question. A first test is in section 6: ω₁ with the map to the least exponent of the Cantor normal form.

## Learned

There are [two reports](../reviews/ramsey-lengths-least-elements/summary.md), "holds with repairs named" and "holds as written". The note is a draft.

- **Theorem F.** Least elements, closure under definitions, regularity and homogeneous sets for tuples of every size together are a theorem of ZFC.
- **Proposition G.** In that family the relation "next point" has no homogeneous listing function.
- **(6.1).** In the larger family, which has the listing functions, a Sierpiński coloring stops every named length except ω.
- **Proposition H.** Colorings that are definable from the order of ω₁ and the map from x to ω·x have uncountable homogeneous sets.
- **Dead end.** The method of types of intervals fails once a relation joins points across every cut, as a listing function may.
- **A slip to avoid.** A Ramsey length must have at least three points. Without this the question is trivial.

**Checks.** The note has no script. Reader b tested finite cases of (3.1) and (3.2) with a small program that is not kept. Nothing failed.

**Left for whoever merges.** The review index is rebuilt on this branch. After a merge with other reviews, rebuild it with `python3 tools/reviews_index.py` and correct the counts on the front page. The site was not changed.
