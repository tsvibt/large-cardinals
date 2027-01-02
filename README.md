# Finite principles related to large cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the index pages of this repository's folders, the pages in `principles/` and the summaries in `reviews/`. Not peer reviewed.

Some questions about finite objects, such as tables, trees, words and games, seem to need very large infinities to answer. This repository collects such questions, and attempts to prove how much infinity each one needs.

The infinities in question are *large cardinals*. These are infinite sizes so big that ZFC, the usual axioms of set theory, cannot prove that they exist (if ZFC is consistent). The model for the project is a known example, the [Laver tables](principles/lt.md). These are small multiplication tables that a computer can fill in. One simple statement about how their rows repeat has been proved only with the help of an enormous large cardinal.

**Everything here was written by AI systems, and nothing is peer reviewed.** Most of it is unchecked drafts. Read each claim together with its status.

## What "finitary principle related to a large cardinal" means here

A **finitary principle** is a statement about finite objects in which each single case can be settled by a finite check. A typical form is "for every k there is a finite table that passes the test for k".

It is **related to a large cardinal** when there are proofs in one or both directions:

- **from above:** set theory with the large cardinal proves the principle;
- **from below:** the principle implies something about a strong theory, for example that the theory is free of contradictions.

The two bounds usually differ, and then the exact strength is unknown. A principle never implies that a large cardinal exists. [The full explanation](definitions/finitary-principle.md) defines the terms.

## Where the work stands on 2 January 2027

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `98842fc4` and their build records. Not peer reviewed.

| what | how much | status |
|---|---|---|
| [Principles](principles/README.md) with a page | 31: 29 of this project, 2 from the literature | most bounds are draft; some are checked by a second reader (an AI system) |
| [Write-ups](results/README.md) and their scripts | 688 imported files in 15 topics | by file: 668 draft, 10 open, 7 checked by a second reader (an AI system), 2 refuted, 1 retracted. Some files marked draft hold single claims that are checked |
| [Lean proofs](lean/README.md) | 3 packages covering seven principles and close variants | [Formal results](lean/README.md#finite-reductions), Lean-checked at `98842fc4` |
| [Claims reviewed in this repository](reviews/INDEX.md) | 104, each read by at least two AI readers (Claude models) | combined verdicts: 89 "holds as written", 15 "holds with repairs named". More reviews are being added; the linked table has the current count |

**Draft** means a written argument that nobody has independently checked. It may be wrong. "Holds as written" is the verdict of a report and not a status: some claims with that verdict stay draft, because they rest on other drafts. The status words are explained in [the results page](results/README.md#status-words).

**What Lean covers.** See the [finite reductions](lean/README.md#finite-reductions), the [upper bounds and hypotheses](lean/README.md#four-results-and-their-limits) and the [build at 98842fc4](https://github.com/tsvibt/large-cardinals/actions/runs/53288790227).

- A cardinal assumption near "2-huge" proves F. In the other direction, F implies that ZFC with an iterated form of Mahlo cardinals is sound for statements that a search succeeds. These two bounds are very far apart.
- Infinitely many Woodin cardinals give RW. In the other direction, RW implies that ZFC with one Woodin cardinal is consistent, but **only if** a theorem of Koellner and Woodin is taken as an unproved hypothesis.
- For [Greedy Words](principles/gw.md), [two Vopěnka cardinals suffice](lean/cardinals/GW-CARDINALS.md) for the two intervals. More generally the proof uses one such cardinal per interval. It gives a finite witness within an explicit size bound.
- The [fourth-mark version of A Family of Arrows](principles/arrows.md#variants) follows from [determinacy at specified difference levels](lean/cardinals/FOURTH-DIFFERENCE.md). Deriving that premise from measurable cardinals remains open in Lean.
- [Expression Colors](lean/cardinals/EXPRESSION-COLORS.md) and F are equivalent for ordinary natural numbers. [Deletion](lean/cardinals/DELETION.md) gives Unique Normal Forms with exactly the requested number of roots. The proofs in Lean leave internal derivability in PA separate.

**Further steps for F and RW.** F yields [one reflection theorem for the union of all finite diagonal stages](lean/cardinals/STAGE-BOUNDS.md). PA also proves the [forward comparison of translations](lean/cardinals/UNIFORM-WIDTH.md) for bounded matrices. For RW, [a finite derivation](lean/replay-windows/steel/DERIVATION.md) of the translated arithmetic sentence exists in the project’s calculus for ZFC with a Woodin sequence. These results are Lean-checked at `98842fc4`.

**On paper**, [RW is equivalent over PA](results/rw/replay-windows/rw-fixed-depth-converse.md) to arithmetic Σ₁ soundness of second-order arithmetic with projective determinacy. A [separate proof](results/rw/replay-windows/coded-koellner-woodin.md) gives Π⁰₂ soundness for ZFC with one Woodin cardinal assuming Koellner and Woodin’s Theorem 6.10. Both are checked by a second reader ([equivalence](reviews/rw-fixed-depth-converse/summary.md), [soundness](reviews/rw-coded-woodin/summary.md)).

**Do the Lean statements say what the words say?** Two AI readers compared them for the earlier main theorems of F and RW, and a summary combines their reports. They read statements and definitions. They did not read the proofs or run a build.

- [For F](reviews/2026-12-31-claude-f-lean-statements-summary.md), four theorems: holds with repairs named. No error was found. Lean uses a partial truth test. A [later paper proof](results/f/words-and-cuts/finiteness-in-PA.md#10-the-uniform-equivalence) compares the sentences inside PA for prenex codes.
- [For RW](reviews/2026-12-31-claude-rw-lean-statements-summary.md), three theorems: holds with repairs named. The [RW page](principles/rw.md#corrections-by-the-second-reader) now records the seven wording repairs.

**What failed.** Most early candidates did. Some examples:

- [Bare Triples](principles/p.md), first drawn from a huge cardinal, has an elementary construction (checked by a second reader, assuming parts of earlier notes that are drafts; [report](reviews/2026-12-31-claude-p-elementary-construction-summary.md)).
- [One public game](principles/s.md), aimed at Woodin cardinals, is provable in ZFC (draft).
- A question on [shortening colorings and matchings together](results/strong/monochromatic-matchings/README.md) is refuted (by a draft proof).
- Several principles aimed at supercompact cardinals turned out to need far less (draft).

No principle that has a page here is refuted. Refuted variants are listed on the pages, and failed attempts in [the history](history/README.md).

**What is open.** No principle of this project has an exact strength that is checked by Lean. F and RW are themselves open: each is proved only from large cardinals. For F it is open whether one huge cardinal suffices. If ZFC is consistent, ZFC alone does not prove F, because F implies the consistency of ZF (Lean-checked, as the sources report). For RW the analogous conclusion uses the paper lower bound above. The Lean derivation still assumes a coded statement.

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
- [reviews/](reviews/README.md): reports by second readers, and how to write one. [The index](reviews/INDEX.md) lists every reviewed claim with its verdicts.
- [ledger/](ledger/README.md): who is working on what.
- `tools/`: [the check](tools/check.py) that runs before every push, [a preview server](tools/preview.py) for the site, and [the script](tools/reviews_index.py) that rebuilds the index of reviews.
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

Contact: tsvibtcontact@gmail.com. To cite a page, give its title, this repository's address (https://github.com/tsvibt/large-cardinals), and the commit or the date at which you read it; say that the text is AI-written unless the page says otherwise.

License: GNU General Public License, version 3; the full text is in [LICENSE](LICENSE). It covers this repository's own texts, Lean files, scripts and site. The KaTeX library under `site/vendor/katex/` keeps its own license (MIT, in that folder), and the Lean libraries by other people keep theirs.
