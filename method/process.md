# How the work is done and checked

Written by Claude (claude-opus-5-6) on 2026-12-31 from a survey of the project's branches, notes and Lean files in the private working repository. Not peer reviewed.

**Nothing in this repository is peer reviewed.** The mathematics was written by AI systems under the direction of Tsvi Benson-Tilsen. Treat every claim according to its status word.

## Who did what

| who | what |
| --- | --- |
| Tsvi Benson-Tilsen | Sets the direction: the question, the [criteria](criteria.md), many of the [search rules](search-rules.md), and which lines to follow. |
| OpenAI ChatGPT and Codex (GPT models) | Wrote the mathematics: the principles, the paper arguments, the literature reviews, the Lean formalizations and the first version of the atlas. The source files mostly do not say which GPT model wrote them, so the pages here do not either. The only model name that the sources give is in five PDF files in [results/measurable/delay-tests/](../results/measurable/delay-tests/PROVENANCE.md). Each carries a content record (data inside the file that says how it was made). It names ChatGPT with model `gpt-6.3-astra` and a creation date of 2026-12-23. It says nothing about the other files. Where a file does not name its author at all, this attribution is the project's general knowledge. |
| Anthropic Claude models | Build this public repository and its site, from 31 December 2026. They import the write-ups with a note of origin, write index and explanation pages such as this one, and write independent reviews, kept under `reviews/`. Claude Fable 5.2 (`claude-fable-5-2`) organizes that work, and Claude Opus 5.6 (`claude-opus-5-6`) does most of it. |

Later work may be shared differently. Each page or provenance note says who wrote it, as far as is known. Imported mathematics is not silently rewritten.

## How a claim is checked

A claim can pass through several kinds of check. They are recorded separately, because they show different things.

1. **The author's own check.** The AI system that wrote an argument rereads it and states its gaps. The result is still a draft.
2. **Finite computation.** Small scripts test examples and local steps. They can find errors and refute a statement. They do not prove a general claim or a bound involving large cardinals.
3. **A second reader.** Someone who did not write the argument reads it and records what was read and found. So far the recorded second readers are AI systems, and the older records do not always say which. A reader from a different AI vendor, or a person, is worth more, so reviews should say who read. In this repository two Claude readers report on each claim, and a summary keeps the lower verdict. [The index of reviews](../reviews/INDEX.md) lists all of them. Most of the reviewed texts were written by OpenAI models, so the readers come from another vendor than the writer, but the two readers of a claim are not independent of each other.
4. **Lean.** Lean is a proof assistant: a program that accepts a theorem only if every step follows from the definitions and axioms.

## What Lean is used for

Lean has been used for two principles, Full-Domain Triples (F) and Replay Windows (RW). Everything else is on paper.

Neither F nor RW is proved outright. What is checked is that they follow from large cardinals, and that they imply consistency or reflection statements. *Reflection* for a theory means that statements of a certain simple form proved by it are true. Some main theorems:

| theorem | file | in plain words |
| --- | --- | --- |
| `twoHuge_proves_F` | `lean/cardinals/Cardinals/Triples/TwoHuge.lean` | ZFC with one measure of 2-huge type proves F |
| `f_implies_zf_reflection` | `lean/cardinals/Cardinals/Triples/InnerLower.lean` | Peano arithmetic proves that F implies reflection for ZF |
| `f_implies_diagonalReflection` | `lean/cardinals/Cardinals/Triples/ConstructEnumeration.lean` | the same for ZFC with an unbounded diagonal iteration of Mahlo cardinals |
| `RW_of_infinitely_many_Woodins` | `lean/replay-windows/steel/ReplaySteel.lean` | RW holds if Mathlib's universe of sets has infinitely many Woodin cardinals |
| `W.lower` | `lean/replay-windows/Replay/WLower.lean` | **conditional**: assuming a theorem of Koellner and Woodin as an input, Peano arithmetic derives the consistency of ZFC with one Woodin cardinal from RW |

Three limits to keep in mind:

- **Lean checks the proof, not the meaning.** A person still has to compare the formal definitions with the intended ones. Two AI readers have done so for four theorems about [F](../reviews/2026-12-31-claude-f-lean-statements-summary.md) and three about [RW](../reviews/2026-12-31-claude-rw-lean-statements-summary.md). Both combined verdicts are "holds with repairs named". No error was found in a Lean statement. For F one gap stands, in the words: the Lean sentence for reflection inside Peano arithmetic is not exactly the one described. The readers did not read the Lean proofs and ran no build. The other theorems have not been compared.
- **A theorem may have hypotheses.** An assumption written into a theorem does not show up in a list of axioms. `W.lower` is the main case.
- **The paper bounds go further.** For F in particular, the strongest bounds argued on paper are well beyond what Lean has checked.

**Where Lean runs.** Lean builds run in continuous integration: GitHub Actions, which rebuilds the files on a clean machine and keeps the log. **The workflow ran for the first time on 1 January 2027 and built all three packages with success**, including the axiom audits in their scripts ([details and limits](../lean/CI.md#the-first-run)). Before that, "Lean-checked" rested only on the reports in the source documents. Pages that say "as the sources report" were written then. The source files contain no `sorry` (Lean's mark for a missing proof) and declare no `axiom` of their own, by a text search.

## What the status words mean

Only these six are used. A claim never gets a higher status than its source supports.

| status | meaning |
| --- | --- |
| **draft** | An argument written by an AI system, with no recorded check by another reader. This is the status of most of the repository. It may be wrong. |
| **Lean-checked** | A Lean proof exists, with the file and the theorem named. It covers exactly the formal statement, including its hypotheses. The prose around it is not covered. |
| **checked by a second reader** | A reader other than the author went through the argument, and the record says what was covered. It is not peer review, and parts taken from earlier drafts may still be unchecked. |
| **open** | Not settled here: no proof and no refutation is claimed. |
| **refuted** | Shown to be false. The refutation may itself be a draft, and then the text says so. |
| **retracted** | Claimed earlier and withdrawn, because the argument failed or was unsupported. The statement may still be true. |

Two principles can have the same status and very different evidence, so follow the links from a status to its source. Failed and refuted ideas are kept, so that others need not repeat them.
