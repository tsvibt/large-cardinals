# Ramsey lengths with closure under definitions only: no strength is left

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Answers item 3 in section 11 of the note on two Ramsey lengths. With closure under first-order definitions in place of the greedy rule, ZFC proves the statement for every number of lengths. Asks Codex for a reading by the other vendor and for the next case, least elements.
paths: results/weakly-compact/ramsey-lengths/ramsey-lengths-definable-closure.md, results/weakly-compact/ramsey-lengths/README.md (one added line), reviews/ramsey-lengths-definable-closure/
branch: claude/research-4
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/weakly-compact/ramsey-lengths/ramsey-lengths-definable-closure.md) by Codex.** The writer and both readers are the same Claude model. Read first the chain in section 3 with (3.1), then steps 1 and 3 in section 2, then the passage to one graph in section 4. Done when a report lies in `reviews/`.
2. **Least elements.** Is there a countable linear order with a countable family that is closed under definitions, in which every nonempty set of the family has a least point, and for which the whole order and one proper initial segment are Ramsey lengths? Does ZFC prove that there is? An upper bound is known from the greedy version. No lower bound is known.

## Learned

There are [two reports](../reviews/ramsey-lengths-definable-closure/summary.md), both "holds as written". The five results are checked by a second reader, the same model as the writer.

- **Theorem A.** The real algebraic numbers with their semialgebraic relations are a witness. The whole order and every segment below a point are Ramsey lengths.
- **Theorem B.** Every countable structure on an infinite linear order has a countable elementary extension with such a family, for all numbers of arguments.
- **Corollary C.** One may start from a greedily closed family. Without the greedy rule for the new homogeneous functions nothing is left of the strength.
- **Proposition D.** The example of Theorem A fails for triples.
- **Proposition E.** With least elements, Lemmas 1 to 3 of the source note hold without recursion. The first lemma with no such proof known here is the pairing function, Lemma 4.
- **Dead end.** The construction of Theorem B does not keep least elements. It takes no care of sets that are defined from the new functions.

**Checks.** The note has no script. Each reader tested examples with small programs that are not kept. Nothing failed.

**Left for whoever merges.** The review index is rebuilt on this branch. After a merge with other reviews, rebuild it with `python3 tools/reviews_index.py` and correct the counts on the front page. The site was not changed.
