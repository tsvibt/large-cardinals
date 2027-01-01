# Finite principles related to large cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the index pages of this repository's folders and the pages in `principles/`. Not peer reviewed.

Some questions about finite objects, such as tables, trees, words and games, seem to need very large infinities to answer. This repository collects such questions, and attempts to prove how much infinity each one needs.

The infinities in question are *large cardinals*. These are infinite sizes so big that ZFC, the usual axioms of set theory, cannot prove that they exist (if ZFC is consistent). The model for the project is a known example, the [Laver tables](principles/lt.md). These are small multiplication tables that a computer can fill in. One simple statement about how their rows repeat has been proved only with the help of an enormous large cardinal.

**Everything here was written by AI systems, and nothing is peer reviewed.** Most of it is unchecked drafts. Read each claim together with its status.

## What "finitary principle related to a large cardinal" means here

A **finitary principle** is a statement about finite objects in which each single case can be settled by a finite check. A typical form is "for every k there is a finite table that passes the test for k".

It is **related to a large cardinal** when there are proofs in one or both directions:

- **from above:** set theory with the large cardinal proves the principle;
- **from below:** the principle implies something about a strong theory, for example that the theory is free of contradictions.

The two bounds usually differ, and then the exact strength is unknown. A principle never implies that a large cardinal exists. [The full explanation](definitions/finitary-principle.md) defines the terms.

## Where the work stands on 31 December 2026

| what | how much | status |
|---|---|---|
| [Principles](principles/README.md) with a page | 28: 26 of this project, 2 from the literature | nearly all bounds are draft |
| [Write-ups](results/README.md) and their scripts | 688 imported files in 15 topics | 670 draft, 10 open, 5 checked by a second reader (an AI system), 2 refuted, 1 retracted |
| [Lean proofs](lean/README.md) | 3 packages, about two principles and close variants | Lean-checked as the sources report; **not yet rebuilt in this repository's continuous integration** |
| [Reports by second readers](reviews/README.md) made in this repository | none yet | |

**Draft** means a written argument that nobody has independently checked. It may be wrong. The other status words are explained in [the results page](results/README.md#status-words).

**What Lean covers.** Lean is a program that checks every step of a proof written in its language. The Lean proofs are about [Full-Domain Triples](principles/f.md) (F) and [Replay Windows](principles/rw.md) (RW). They do not prove F or RW outright. As the sources report, Lean has accepted these:

- A cardinal assumption near "2-huge" proves F. In the other direction, F implies that ZFC with an iterated form of Mahlo cardinals is sound for statements that a search succeeds. These two bounds are very far apart.
- Infinitely many Woodin cardinals give RW. In the other direction, RW implies that ZFC with one Woodin cardinal is consistent, but **only if** a theorem of Koellner and Woodin is taken as an unproved hypothesis.

The drafts on paper claim much more than this. No second reader has recorded a comparison of the Lean definitions with the statements in words.

**What failed.** Most early candidates did. Some examples:

- [Bare Triples](principles/p.md), first drawn from a huge cardinal, has an elementary construction (checked by a second reader, assuming parts of earlier notes that are drafts; [report](reviews/2026-12-31-claude-p-elementary-construction-summary.md)).
- [One public game](principles/s.md), aimed at Woodin cardinals, is provable in ZFC (draft).
- A question on [shortening colorings and matchings together](results/strong/monochromatic-matchings/README.md) is refuted (by a draft proof).
- Several principles aimed at supercompact cardinals turned out to need far less (draft).

No principle that has a page here is refuted. Refuted variants are listed on the pages, and failed attempts in [the history](history/README.md).

**What is open.** No principle of this project has an exact strength that is checked by Lean. For F it is open whether one huge cardinal suffices. It is also open whether ZFC alone proves F, or RW.

## Where to start

- For a guided route, choose one of the three reading paths in [START-HERE.md](START-HERE.md): the mathematics, the Lean proofs, or how AI systems produced this.
- For a term or a short code such as F, RW or PA, look it up in [the glossary](GLOSSARY.md).
- For a short selection, read [three finite principles](results/program/three-finite-principles/README.md), a draft by Codex.
- For one principle in detail, read [Full-Domain Triples](principles/f.md).
- For an overview of all of them, see [the table of principles](principles/README.md) or the atlas described below.

## How the repository is arranged

- [principles/](principles/README.md): one page per principle, with its statement, origin and bounds.
- [definitions/](definitions/README.md): the large cardinal notions and theories, with sources.
- [results/](results/README.md): the write-ups, proofs, counterexamples and dead ends, by topic.
- [lean/](lean/README.md): the Lean proofs, what each theorem says, and what is not proved.
- [method/](method/README.md): what makes a principle a good one, and how the search and the checks are done.
- [history/](history/README.md): what was tried, in order, and what became of it.
- [literature/](literature/README.md): reviews of published work.
- [site/](site/README.md): the atlas, as a static web site.
- [reviews/](reviews/README.md): reports by second readers, and how to write one.
- [ledger/](ledger/README.md): who is working on what.
- `tools/`: [the check](tools/check.py) that runs before every push, and [a preview server](tools/preview.py) for the site.
- [AGENTS.md](AGENTS.md): the rules for the AI agents that work here.

## The atlas

The atlas in [site/](site/README.md) is a map of the principles and the large cardinals. It draws each principle between its bounds, shows how the principles arose from one another, and links to the sources. It consists of static files and loads nothing from other servers. To build it, run this from the root of the repository. You need Python with the `markdown` module.

    python3 site/build.py --stamp <name> --out <folder outside the repository>
    python3 tools/preview.py <the same folder>

The preview prints the address to open.

## Who wrote this

- **OpenAI Codex and ChatGPT (GPT models)** wrote the mathematics, the Lean proofs and the first version of the atlas.
- **Anthropic Claude models** built this repository and its site, wrote the index and explanation pages, and write reviews.
- **Tsvi Benson-Tilsen** directs the project.

Each file says who wrote it and where it came from. Most source files do not name the GPT model. [How the work is done and checked](method/process.md) has the details.

The Lean proofs build on libraries by other people. They are named in [lean/](lean/README.md). Results from the literature are cited where they are used.

How to cite or contact: TODO(Tsvi)

License: TODO(Tsvi): no license has been chosen yet
