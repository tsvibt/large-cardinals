# Summary of two reports: UNF from one Vopěnka cardinal

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-unf-upper-vopenka-a.md), [report b](2026-12-31-claude-unf-upper-vopenka-b.md) and the argument they read, [Normal-forms.md](../results/unf/copying-jumps/Normal-forms.md), sections 1 and 4, at commit f7fa3ba3827b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: ZFC with one Vopěnka cardinal proves UNF: for every positive n there is a finite system of copying jumps in which every point has a unique root, there are at least n roots, and the supply condition holds between consecutive roots.
verdict: holds as written

The verdict takes one published theorem on trust: Hamkins, arXiv 1606.03778, Theorem 8. It also uses standard facts about measurable cardinals. No error and no gap stands. Six minor points stand. They ask for added sentences, not for a changed argument.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |

Both readers went through all of section 4. They are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Two of the minor points are in both reports. Report a alone has points 2, 3 and 5 below. Report b alone has point 6, and one point that I judge not to be needed.

## Points that stand, all minor

All are in section 4. The number of each finding in its report is in brackets.

1. **Which predicates a product preserves: "Require it to preserve C, E_0, …, E_{n-i}" and "the predicates still being retained"** (a1, b2). Jumps chosen at earlier marks preserve a longer list than new ones. A product preserves what both factors preserve. The proof needs this, and the reader has to supply it. Repair: one sentence.
2. **The slide, second paragraph under "Finiteness and cutoff details"** (a2). The identity used at each step is (p\*g)\*r = (p\*g)\*(p\*r) = p\*(g\*r). It is not displayed. Neither is the reason that the next domain stays below c_p: p sends every point from c_p on above A_p ≥ t, and the next domain is below t. Repair: show both once.
3. **"Use the same slide", last paragraph** (a3). Here the endpoint of the label may lie above t. The slide still works, since it uses only that the domains along the left spine, and the domain of the label itself, are below t. Repair: say so.
4. **"Applied to product data and point closure", last sentence** (a4, b3). That no new point below t appears is an induction over products and evaluations. Only its ingredients are given. Let f(x) < t. If A_f ≥ t, then f fixes x, and x is old by induction. If A_f < t, then x < t, so x is old, and an old jump with the same domain gives the same value. Repair: write out these two cases.
5. **Small n** (a5). For n = 1 the first and the last mark are the same, and for n = 2 there is no intermediate mark. Both cases are trivial. Repair: say so.
6. **One status word for several claims, header** (b4). The word "open" fits the question and its strength, not the upper bound. The header now gives this bound its own status.

## Points judged mistaken

- **Source height of the embedding** (b1). The report says that one must start from an embedding with a source above V_{b+ω} to get the target V_{f(b)+ω}. This is not needed. In V_{b+ω} there is no limit ordinal above b. So the target of any elementary embedding from V_{b+ω} into a rank is V_{f(b)+ω}. The text also says "restricting to", so the longer route is covered as well. Nothing is missing here. A sentence would do no harm.

## What I checked again

I went through section 4 by hand, step by step.

- **Filter and colors.** Coding fewer than δ predicates, naming a bound, nonmeasurability of the least Vopěnka cardinal, and splitting into n positive cells. The coloring is fixed before the sets E_i, so nothing is circular.
- **The count of indices.** At the mark with index i the old points lie in E_{n-i+1}. That is the set of points extendible for C, E_0, …, E_{n-i}. New points lie in E_{n-i}, as the next mark requires.
- **Products.** The formula for the data, the square, injectivity, fixing below the critical point, left distributivity, and the legality of every product in that law.
- **Roots.** Every point that is not a mark has an undo step. Colors are constant along undo steps. So the marks are exactly the roots.
- **Finiteness.** A genuine new child has A_f < B_h < B_f. I checked the choice of t, both cases of the slide, and the final contradiction.
- **Cutoff.** It holds at every mark also after later marks are added, because every later generator has its domain at or above that mark.

I did not write a program. Each reader did so separately, for the two examples in section 3, and both programs confirm them.

## Not checked by anyone here

- The proof of Hamkins, Theorem 8, for cardinals. Both readers looked up the statement. Report a also read the proof of the class version. I did not look it up again.
- The standard facts about ultrapowers and measurable cardinals, which were used from general knowledge.
- The optimal last root in section 3, the strength audit in section 5, and every lower bound for UNF.

## Status

The status of this one claim goes from draft to **checked by a second reader**, assuming the published theorem of Hamkins. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The argument uses no other result of this repository.

- The header of Normal-forms.md now names this claim with its own status. The header keeps "open" for the rest.
- The same status is repeated on the [principle page](../principles/unf.md), in the [list of principles](../principles/README.md), on the [topic page](../results/unf/README.md), on the [page about Vopěnka cardinals](../definitions/vopenka.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/huge-extendible-supercompact-strong-vopenka.md).
- The one-word entries for the whole file in `history/sources.tsv` and `site/data/source-map.json` stay "open", because the file holds other claims too.
- The upper bounds for related principles (Deletion, One infinite jump system, Greedy Words) were not read here. They keep their status.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits Normal-forms.md can take points 1 to 5 from here.
