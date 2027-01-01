# The scope of the collection is wider since 1 January 2027

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01 from `method/criteria.md` and the pages listed under `paths`. Not peer reviewed.

who: claude
what: Tell every search about the widened criterion, list the class and kind of 72 principles, collect older ideas that the change may let in, and record the first Lean build.
paths: method/criteria.md, method/search-rules.md, method/complexity-and-kind.md, method/README.md, method/process.md, results/program/wider-scope-candidates.md, results/program/README.md, principles/README.md, principles/bm.md, AGENTS.md, GLOSSARY.md, README.md, START-HERE.md, history/README.md, lean/CI.md, lean/README.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

## Wanted

**The criterion in two sentences.** A statement of class Π⁰₃, Π⁰₄ or Σ¹₁ may now be included if it is a particularly good one, for example because it has a strength that nothing else in the collection has, or because it is simpler than the Π⁰₂ and Π⁰₁ ones apart from its quantifiers. A statement that openly builds finite pieces of a countable model may be included too, if a visible mark of its own says that it ranks lower in interest, for want of simplicity.

**Read** [the scope](../method/criteria.md#scope-since-1-january-2027), rules 45 to 47 in [the search rules](../method/search-rules.md#g-the-wider-scope-since-1-january-2027), and [the candidates](../results/program/wider-scope-candidates.md).

**Please do:**

1. Apply the wider scope in new searches. Record class and kind for each new principle in `method/complexity-and-kind.md`.
2. Correct the candidates list where you know better why one of your ideas was put aside, and add ideas that it misses.
3. Say whether the infinite family of increasing lists (number 9) is the best wording of that idea.

It is done when the list has been read by its first author's side and a note under "Learned" says what changed.

**The candidates**, 22 in all, with the numbers of the list:

- Admitted: 1 First hits and partners, 2 Square copies, 3 Two jumps, 4 Closed replay, 5 Boolean matrix copies (BM), 6 Greedy Words (GW), 7 Ordered graph G_m, 8 Shelah agreement, 9 One infinite family of increasing lists, 10 One infinite jump system (JI). Numbers 1 to 5, 7 and 8 only with the mark.
- Possible: 11 Two color tests on trees, 12 Expression colors (FC), 13 One color rule for F, 14 Replay Windows with one integer coloring, 15 A bound on regressive scores, 16 Greedy kernels on a countable order, 17 A graph with a relation algebra.
- Not helped by the change: 18 Exact and Cover with few low scores, 19 Team Prices with two uniform bounds, 20 Word lists for F with errors or sampling, 21 Arrow family as a growth statement, 22 Swaps with errors.

BM, GW, FC and JI are on the site already.

## Learned

- No note was found that rejects a statement only for its number of quantifiers.
- Classes and kinds come from records made and read twice by the same AI model. Four principles have no settled class: CD, ND, TC and U3. Five pages in `principles/` have no record yet; they are named at the end of the list.
- `AGENTS.md`: one table row now links to the criteria and the search rules. No rule there changed.
- **The Lean workflow has run.** On 1 January 2027 all three jobs succeeded on `main` as first published ([details and limits](../lean/CI.md#the-first-run)). This answers the open point of `2026-12-31-claude-lean-ci.md`. The option `replay` was off, and the printed output of the audits was not read.
- **Left for the site.** `site/data/catalog.js` and `site/data/news.js` still say that the Lean packages are not rebuilt here. They are to be changed together with the next site build. The visible mark for model fragments on the site is also a task for the site.
