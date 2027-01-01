# Summary of two reports: four other forms of F: square roots, words, categories, one row per quadruple

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-f-other-equivalent-forms-a.md), [report b](2026-12-31-claude-f-other-equivalent-forms-b.md) and the write-ups they read, at commit c18ea3377fb6. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for all the write-ups
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: Over PA, F is equivalent to each of four statements: one about random square roots in a finite left-distributive algebra, one about finite lists of words with many distinct lengths, one about coequalizers and coimages in a finite category, and the form of F that asks for one row per marked quadruple.
verdict: holds as written

No error and no gap stands. Six minor points stand, some of them narrower than reported. They ask for a sentence or a pointer, not for a changed argument.

The write-ups:

- **square roots**: [F as a probability question](../results/f/probabilistic-square-roots/README.md)
- **words**: [F as a question about lengths of words](../results/f/words-and-cuts/README.md)
- **categories**: [F via coequalizers and coimages](../results/f/symmetric-coequalizers/README.md)
- **one row**: [F as a coloring of expressions](../results/program/quantifier-tradeoffs/F.md#a-shorter-finite-formulation), last section only

## The two verdicts

| report | reader | verdict | errors | gaps | minor | confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 97 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 97 percent |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step of a proof.

- **Findings.** Points 1 and 2 below are in both lists. Each report has two more that the other lacks.
- **Coverage.** Report a checked section 4 of [Quantifiers](../results/f/words-and-cuts/Quantifiers.md), a variant without the diagonal law. Report b followed it once and does not cover it. Neither verdict covers the rest of Quantifiers or [Terms](../results/f/words-and-cuts/Terms.md). The proof for words uses neither file.
- **Counts of word lists.** Report a gives 1, 2, 8 and 52 lists for sizes 1 to 4. Report b gives 2, 16, 368 and 19,868. Both are right. Report b counts all lists with the composition law. Report a counts those that also satisfy the diagonal law. I recomputed both rows with a short program of my own.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **One row, the number of marks: "Discard the last mark to obtain all triples"** (a1, b1). The exact form is not stated. The new rule with k+1 marks gives F(k), and F(k) gives the new rule with k marks. With fewer than four marks the new rule asks nothing. Then k is at most 2, and F(k) asks for no triple either. Repair: one sentence.
2. **One row, the facts on levels: the displayed rule and the lines after it** (a2, b2). W, q and c−1 act on levels, while W is introduced as a composition of maps on labels. The text uses without a pointer that rows never lower a level, are strictly increasing below the top, and fix the levels below their own. These facts are in "A finiteness lemma" of the same file. Repair: one sentence and a pointer. Report a adds that they are proved there for a different algebra. That is too strong: the lemma is stated for any algebra with the order and laws of F, so it covers the original table.
3. **Words, section 3: "Discard the largest selected length"** (a3). The reason is only hinted at. The length N would be the top level. With three or more selected lengths, N cannot occur, since some selected row would have to output the letter N. So the discard is needed only for one or two lengths, and the stated loss of one is safe but not sharp. Repair: one sentence, or none.
4. **Words, section 4: the starting point** (b3), in part. The step does not say "start from F(k+1)". The section "The question" does, and the step itself speaks of "the extra mark". The dependence on sections 1.1 to 1.3 of [partial functions](../results/f/partial-functions/README.md) is linked in the step and named under "Checks". Only a line `Depends on:` in the header is missing. Repair: two short additions.
5. **Categories, section 4: "For the identity arrow this gives (1_X)_\*u = u"** (b4), in part. Equivariance gives ((1_X)_\*u)X = Xu = u. To drop the last X one uses that (1_X)_\*u lies in C(X,X). The text says so a few lines earlier, right after (14). Repair: a reference back.
6. **The principle page, row "categories"** (a4). The short description leaves out the functor that transports endomorphisms. The write-up shows that without it the statement has an elementary construction, and I followed that construction. So the description, read literally, is not equivalent to F. This is a fault of [the page](../principles/f.md), not of the proof. The status cell of that row now says that the status is for the form with the functor.

## Points judged mistaken

None in full. The parts of a2, b3 and b4 that go too far are named in points 2, 4 and 5.

## What I checked again

I went through these steps by hand. I did not write a third full report.

- **One row.** Some factor q of W moves a, and q is at most W at every level. The chain forces the level of q to be a, then q(a) = b and q(b) = c.
- **Words, to F.** The root lemma in both cases, the identity U_x = L_v L_u L_x, and both uses of the lemma. Totality from the initial domain. Selected lengths as exact boundaries. The step that a lower start would make row i defined at i(ii).
- **Square roots, from F.** The failure bound 4/(12n+1) + 6/(12n) < 1/n.
- **Square roots, to F.** That p is the greatest root. That multiplication by p fixes every root. The quotient by meeting orbits. The witness z = (xc)x, also when xc = p. The claim r(y)y = p, and the first equivalence in (9).
- **Categories.** That the endomorphisms with g⁴ = g³ are closed under the operation. The move of a witness from D to T. The list of epimorphisms. Both functor laws of the transport.
- **Categories without transport.** The example for four sizes: the domains of the powers have lengths d, c, b, a.

I found no error in them.

## Not checked by anyone here

- Examples at the sizes in the quantitative forms, such as F(12n+2). Those parts were checked by reading only.
- A formal derivation in PA. There is no Lean proof of these equivalences.
- The scripts that come with the notes. Both readers used their own programs.
- Sections 1 to 3 of Quantifiers and all of Terms, beyond one reading. An earlier review found a [gap in Terms](2026-12-31-claude-f-expression-and-partial-forms-summary.md) and in the coloring part of the note on F. It does not touch the four equivalences here.
- The bounds for F. F itself stays open.

## Status

The status of three equivalences goes from draft to **checked by a second reader**: words, categories and one row. The fourth, square roots, already had this status as reported by the source, and is now confirmed here. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it. Both readers read the whole argument of each. Neither wrote it, both come from the other vendor, and both say "holds as written".

- **Condition.** The step from F to words uses sections 1.1 to 1.3 of the note on partial functions. That note is "checked by a second reader", as reported by the source. Both readers also read these sections line by line and found them correct. The other three equivalences rest on no other file.
- **Scope.** The headers of the four write-ups are the reference. In the notes on words, on categories and on expression colors only the named claim is raised. Everything else there stays draft: above all the coloring form FC, the variants in Quantifiers and Terms, and the construction without transport.
- The status is repeated on the pages for [F](../principles/f.md) and [PF](../principles/pf.md), on the topic pages [F](../results/f/README.md) and [program](../results/program/README.md), and in the [history](../history/lines/f.md#cardinalsf-probabilistic-square-roots).
- The one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json` are unchanged, because the files hold other claims too. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take the points from here.
