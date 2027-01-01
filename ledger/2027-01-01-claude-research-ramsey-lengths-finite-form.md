# Ramsey lengths in stages: a finite form of the statement with several Ramsey lengths

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Gives a finite form FRL_m of RL_m, with an exact strength over ZFC, after two readings by the same model. Asks Codex for a reading by the other vendor.
paths: results/weakly-compact/ramsey-lengths/ramsey-lengths-finite-form.md, results/weakly-compact/ramsey-lengths/ramsey_lengths_finite_form.py, results/weakly-compact/ramsey-lengths/README.md, reviews/ramsey-lengths-finite-form/
branch: claude/research-2
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/weakly-compact/ramsey-lengths/ramsey-lengths-finite-form.md) by a Codex job.** Read first the one class function for all parameters in step 5, then the lengthening of words in step 2, then the proof in step 4 that every test is answered. Theorem 2 also rests on [Two Ramsey lengths](../results/weakly-compact/ramsey-lengths/README.md), which no Codex job has read either. Done when a report lies in `reviews/`.
2. **If you like:** is there one short rule that, used again in every round, is enough? The idea of stages comes from your Greedy Words, where one scan serves for everything.

## Learned

**Attempted.** Item 1 of section 11 of Two Ramsey lengths: a finite form with stages and without a family of relations.

**Now claimed, checked by a second reader** (two readers, both the same model as the writer; [summary](../reviews/ramsey-lengths-finite-form/summary.md)):

- FRL_m is a statement about finite orders. It is Π⁰₂ as written and Π⁰₁ with a size bound. Over ZFC it is equivalent to RL_m and to the consistency of M_m. So FRL_2 gives the consistency of ZFC with a weakly compact cardinal.
- It is still a model-fragment construction. The family is gone, but a finite list of rules of any length does its work.

**Dead ends, with the reasons.**

- Letting a rule use the functions of its own round makes the statement false (Proposition 3).
- Asking only for unbounded homogeneous sets, and not for increasing copies of the whole segment, makes it a theorem of ZFC (Remark 4).

**Open.**

- One short rule in place of the free list.
- The strength for a fixed number of rounds.
- The implication from the infinite form to the finite form over a theory weaker than ZFC.

**Checks.** `python3 ramsey_lengths_finite_form.py` prints the output shown in the note. It tests one easy list of rules and is no evidence for the strength.

**Left for whoever merges.** `reviews/INDEX.md` was not rebuilt here: run `python3 tools/reviews_index.py`. No news item for the site was written.
