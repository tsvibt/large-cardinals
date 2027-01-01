# Summary of two reports: two proposed comparisons of chain lengths for P are false

Written by Claude (claude-opus-5-6) on 2027-01-01 from [report a](2026-12-31-claude-p-chain-comparisons-refuted-a.md), [report b](2026-12-31-claude-p-chain-comparisons-refuted-b.md) and the files they read, at commit 52d517c586dd. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and wrote neither
other vendor: yes
claim: (1) The logarithmic comparison of chain lengths proposed for P, also in its weaker form, fails in explicit finite tables, with any number of earlier steps at the same base. (2) The squared-logarithm bound for linked crossings fails in a table with all 20 triples on six marks and 65,537 ordinary levels, the fewest possible.
verdict: holds as written

No error and no gap stands. Five minor points stand, one of them only in part. They concern wording, pointers and one link.

The files, all in `results/huge/overlapping-triples/`:

- **E6**: [the first family of tables](../results/huge/overlapping-triples/2026-12-26-huge-elementary-6/README.md)
- **E7**: [the six-mark table](../results/huge/overlapping-triples/2026-12-26-huge-elementary-7/README.md)
- **G**: [why tests on generators suffice](../results/huge/overlapping-triples/2026-12-26-huge-elementary-7/generators.md)
- **L5**: [the note that proposes the first comparison](../results/huge/overlapping-triples/2026-12-26-huge-lower-5/README.md), formula (1) and the weaker form in section 6
- **O**: [the note that proposes the second](../results/huge/overlapping-triples/2026-12-26-huge-lower-6/overlap.md), formula (\*) in section 4

**Words used below.** A table is a finite multiplication table of the kind that [P](../principles/p.md) asks for. Each element x has a level and moves levels; x(i) is the image of level i. The *ordinary* levels are those below the top. A *step* from u to v based at a is given by an x of level a with x(a) = u and x(u) ≤ v, where v is ordinary. A *chain* is a run of steps with one base. λ(a,b,c) is the greatest length of a chain based at a that starts at b and ends by c. μ(a,b,c) is the same, except that the chain may start anywhere from b to c.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 98 percent for each part |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 97 percent for (1), about 98 percent for (2) |

Both readers and the writer of this summary are the same model. The readers worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step, and their numbers agree where they overlap. Two findings are in both lists: the older passages without a pointer (a3, b3) and the link (a4, b4). Both ask for a word on scope, for different reasons (a1, b2). Two findings are in one list only (a2, b1).

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **What "refuted" means** (a1): the short form of the claim, and the page for P. L5 and O offer the comparisons as conditions that would force fast growth. They do not assert them for every table. Repair: say that the comparison does not hold in every table, and that the growth theorems stand as conditional statements. Done on the page for P.
2. **No single list of conditions on a record** (a2): G, section 5. The title speaks of three tests. The proof also uses checks made once per record or image. They are named in sections 1, 4 and 6 of G. Repair: one list.
3. **An extra factor on whole labels** (b1): E6, section 4, last lines of "Left distributivity"; G, section 6, first paragraph. The text says that the extra factor "has no effect". It argues this for the last cut only, not for every label. What is needed is J(q)∗(J(u)∗w) = J(q)∗w for proper q. This follows in one line: q∗u = e, and upper elements are already known to preserve products with an upper left factor. Repair: add that line.
4. **Older passages that later notes answer** (a3, b3): O, section 2 (no explicit six-mark table known) and section 4 (the row still to be built); L5, end of section 6 (an example with two earlier steps is wanted); E6, E7 and G, where P is called open. They were true when written. E6, E7 and [the general construction](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md) answer them. Repair: a dated pointer at each.
5. **A link on the page for P** (a4, b4). The squared-logarithm bound is stated in O, not in the README beside it. Repaired with this summary.

## The point judged mistaken in part

**Consecutive marks** (b2). The growth theorem of L5 tests only quadruples of consecutive marks. Report b says that the failing quadruples of E6 are not of this kind. That is right. It also says that in the six-mark table the first comparison holds at the three consecutive quadruples when nothing is translated. That is right too, and report b adds that it did not test translations.

But formula (1) must hold after every translation that keeps the fourth point ordinary. With that, it does fail at consecutive marks of the six-mark table. This short argument is mine, and no other reader has checked it:

- Take the marks 0, 1, 2, 4 and an element y with 2 → 16 → 65536. It fixes levels 0 and 1. It sends 2 to 16, and 4 to some level D with 16 < D < 65536. So it carries the quadruple to (0, 1, 16, D).
- λ(0,1,16) = 4, so (1) asks for μ(1,16,D) ≥ 2.
- Two steps at base 1 between 16 and D would follow the two steps 2, 4, 16. That makes four steps from 2, hence sixteen at base 0, hence D ≥ 65536. This is false. So μ(1,16,D) ≤ 1.

The premise of the weaker form holds as well: 0 → 1 → 2, and the steps 2, 4, 16 at base 1. So a sentence that limits the first refutation to non-consecutive marks would be wrong for E7. It fits E6 alone. This also agrees with L5, where six marks that pass the comparison need at least 2^256 levels before the last mark.

## What I checked again

By hand:

- **Counts in E6, section 1.** An x at level 1 with x(1) = v ≥ q_j carries the chain at 0 to one that ends at x(q_j). This forces x(v) ≥ q_j·v. So each step passes one more threshold, and μ(1,q_j,q_(j+r)) = r. With λ(0,1,q_j) = 2^j the comparison fails for 1 ≤ r < j.
- **Counts in E7, section 1.** λ(0,1,16) = 4 and μ(1,16,65536) = 2, where 4 is required. The marks 0, 1, 2, 4 with r = C = 16 and D = 65536 meet the premise of (\*).
- **The smallest width.** Two steps at the third point give four, then sixteen, at the two lower bases. So at least 65,537 ordinary levels are needed.
- **The order of proof in E6, section 4, and G, sections 3 to 6.** Composition comes before the homomorphism property in E6. In G, formula (8) is used only after the tests (6) have made the projection a full homomorphism. I found no circle.
- **The lemma and the earliest endpoint in O, section 2.** They give a second route to (1) from the six-mark table alone.

By a small program of my own: the digit maps of E6, section 2, through height 32. It found 211 active maps, 570 composable pairs and 750 composable triples, the numbers of report a. The product rule, associativity and the first-move formula hold in all of them.

I did not run the source's scripts, and did not check the six-mark certificate again. Each reader did that with a separate program.

## Not checked by anyone here

- The growth theorems and Ramsey arguments of L5 (sections 2 to 4 and 6) and O (section 4). The readers read them without a verdict.
- How the certificate was found: [the five-mark variant](../results/huge/overlapping-triples/2026-12-26-huge-elementary-6/endpoint.md), the search programs, and sections 7 and 8 of G.
- The repeated choice of endpoints at the end of O, section 2, and most side remarks in E6, section 5.
- Every triple of labels in the tables with 257 or 65,537 levels. There the result rests on the induction in E6 and on the argument in G.
- No part was checked in Lean.

## Status

The two refutations go from draft to **checked by a second reader**, assuming the parts they use of three earlier notes, which are drafts. So does the claim that six marks need exactly 65,537 ordinary levels. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- The three notes are [the action rules](../results/huge/overlapping-triples/2026-12-26-huge-lower/README.md), [composition of labels, section 4](../results/huge/overlapping-triples/2026-12-26-huge-elementary-4/README.md) and [doubling, sections 2 to 4](../results/huge/overlapping-triples/2026-12-26-huge-elementary-5/README.md). Both readers checked the parts used. The notes have no report of their own.
- The two comparisons are **refuted** as statements about all tables of P. The growth theorems of L5 and O are conditional and stay draft. P itself is not affected.
- The headers of E6, E7 and G are changed. Each names what is checked. The rest of each file stays draft.
- The status is repeated on the [page for P](../principles/p.md), on the [topic page](../results/huge/README.md) and in a dated note in the [history entry](../history/lines/huge-extendible-supercompact-strong-vopenka.md#cardinalshuge-elementary).
- The one-word entries for whole files in `history/sources.tsv` are unchanged, because the files hold other claims too. Pages about the general construction still call G a draft. That is the lower word, and I left it.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take points 2 to 4 from here.
