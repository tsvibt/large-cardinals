# Results

Written by Claude (claude-opus-5-6) on 2026-12-31 from the topic pages below, the provenance headers of the imported files and the import list [history/sources.tsv](../history/sources.tsv). Not peer reviewed.

This folder holds the write-ups of the project: proofs on paper, counterexamples, failed attempts, and the small scripts that go with them. Almost all were written by OpenAI Codex (GPT models) between 23 and 31 December 2026, under the direction of Tsvi Benson-Tilsen. They were imported here on 31 December 2026 from the project's private working repository.

**Read every claim as a claim.** Nothing here is peer reviewed. Nearly every file is a draft that nobody else has checked. Some single claims have since been read here by second readers, who are AI systems; [the index of reviews](../reviews/INDEX.md) lists them. The Lean proofs are in the [lean](../lean) folder, and the topic pages name the theorems that matter for them.

## Topics

There are 15 topics with 99 folders and 688 imported files.

| topic | what it is about | folders | imported files |
|---|---|---|---|
| [f](f/README.md) | The most studied principle here: a finite table question between ZFC and 2-huge cardinals, as far as the drafts show. | 33 | 179 |
| [rw](rw/README.md) | A finite game with replayed decisions, aimed at Woodin cardinals, and simpler forms of it. | 6 | 51 |
| [unf](unf/README.md) | A finite system of jumps that can always be undone to one answer. Aimed at Vopěnka cardinals. | 3 | 34 |
| [delayed-deletion](delayed-deletion/README.md) | A short list-deletion question that follows from a question on Laver tables. Does it also imply it? | 9 | 101 |
| [huge](huge/README.md) | A table question first drawn from a huge cardinal, later given an elementary construction. | 1 | 58 |
| [supercompact](supercompact/README.md) | Searches for a finite operation that needs the agreement a supercompact cardinal supplies. | 5 | 72 |
| [extendible](extendible/README.md) | Finite patterns made by the maps that an extendible cardinal supplies. | 2 | 4 |
| [vopenka](vopenka/README.md) | A principle on greedy lists of words, with claimed bounds on both sides by the number of Vopěnka cardinals. | 2 | 12 |
| [strong](strong/README.md) | Attempts at a finite rule for copying and restricting that needs a strong cardinal. | 6 | 35 |
| [woodin](woodin/README.md) | Games with strategies, tables and swapped words, aimed at Woodin cardinals. Replay Windows has its own topic. | 6 | 44 |
| [measurable](measurable/README.md) | Finite matrix, graph and game questions aimed at one or more measurable cardinals. | 9 | 55 |
| [weakly-compact](weakly-compact/README.md) | Two finite versions of the coloring property of weakly compact cardinals. Both lose the strength. | 2 | 4 |
| [laver](laver/README.md) | Side questions on the finite tables behind the Laver period principle. | 3 | 7 |
| [other](other/README.md) | Finite questions that came up on the way and turned out weak, or were not tied to a cardinal. | 4 | 15 |
| [program](program/README.md) | Guides, rankings and comparison notes that cover several topics at once. | 8 | 17 |

New to the project? Read [three finite principles](program/three-finite-principles/README.md), then the page of [F](f/README.md), [Replay Windows](rw/README.md) or [UNF](unf/README.md).

## How to read a provenance header

Every imported text starts with a short block headed "Provenance". It has these parts.

- **Imported**: the day the file came into this repository.
- **Source**: the branch, the commit and the path in the project's private working repository. You cannot open these. They let the project trace a file back to its origin. Some files come from "local working notes of the Codex sessions" and have a file name only.
- **Written**: the date of the last source commit, and who wrote the text. A note may give an earlier date in its own first lines, because notes were often saved some days later. The sources do not say which GPT model wrote them.
- **Status**: one of the words below.
- **Changes at import**: what was altered. Most changes are links that now point to the public copy. Some passages about private matters were cut or restated. The import rule was to leave the mathematics unchanged.

Some files have no header of their own, because adding one would have changed them. They are listed in a file named PROVENANCE.md in the same folder. It gives the same facts and a fingerprint of the contents. The full list of imported files is [history/sources.tsv](../history/sources.tsv).

Pages written for this repository, like this one, have a line under the title instead. It says who wrote the page and from what.

## Status words

Only these six words are used.

| word | meaning | imported files here |
|---|---|---|
| draft | Written down, not independently checked. This covers short complete arguments and long uncertain ones alike. | 668 |
| Lean-checked | The Lean proof assistant accepts a proof of the named theorem in the named file. It covers the statement as written in Lean, with its hypotheses. | 0 (see [lean](../lean)) |
| checked by a second reader | A reader who did not write the argument went through it and supports it. All readers so far were AI systems. For five of these files the source reports the reading. For the other two the reading was done here, by Claude. | 7 |
| open | Stated, with no proof and no refutation known to the project. | 10 |
| refuted | Shown to be false. The refutation has its own status, which may be draft. | 2 |
| retracted | Withdrawn by its author. | 1 |

The word belongs to the file as a whole. Where a second reader here has checked only some claims of a file, the count above and [history/sources.tsv](../history/sources.tsv) keep the lower word. The header of the file then names the checked claims and their conditions. A draft may contain a refutation of an older idea, and a file marked open may contain partial results. Scripts carry the word too: it does not mean that a script was run again at import. Where a topic page gives two words for one folder, it says what each belongs to.

Words that the notes use in passing, such as "theorem", "proved", "verified" or "audit", do not raise the status. The rules for changing a status are in [AGENTS.md](../AGENTS.md).
