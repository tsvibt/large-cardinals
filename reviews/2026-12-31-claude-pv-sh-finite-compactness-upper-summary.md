# Summary of two reports: Private and Shared Team Prices from finite degrees of compactness

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-pv-sh-finite-compactness-upper-a.md), [report b](2026-12-31-claude-pv-sh-finite-compactness-upper-b.md) and the argument they read, in [Weaker-bounds.md](../results/supercompact/exact-and-cover/Weaker-bounds.md) and [team-prices.md](../results/supercompact/exact-and-cover/team-prices.md), at commit 955a9dd2d97b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: Take a fixed finite part of ZFC and add, for each standard m ≥ 1, a separate axiom saying that some regular uncountable κ has a fine κ-complete ultrafilter on P_κ(ℶ_m(κ)). PA proves: if every Σ⁰₁ sentence proved by this scheme is true, then Private Team Prices holds. With normal ultrafilters in the axioms, the same gives Shared Team Prices. PA also proves that Shared implies Private, and that each of them implies the statement of Friedman's Lemma 5.3, by computing its recursion.
verdict: holds as written

The argument uses textbook theorems on trust: Erdős–Rado, normal measures, ultrapowers and finite Ramsey. No error and no gap stands. Eight minor points stand, all about wording or a missing sentence. The step from Lemma 5.3 to Con(T) is not part of the claim.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 93 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 | about 93 percent |

Both readers and the writer of this summary are the same model. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Their lists of minor points do not overlap. Both name the finite cut as the likeliest place for an overlooked error, and both tested it on small boards with their own programs.

They differ in what they read beyond the claim. Report a also checked the reverse half of "Why the hypotheses are different". Report b did not, and the claim does not use that half.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The theorem is proved as changes to another file: Weaker-bounds.md, section 1, "The finite-degree calculation"** (b1). The reader must combine it with the labels, the marks and the cut in team-prices.md. Repair: state "the axiom of degree m(n) gives instance n" and prove it in one place.
2. **Two reasons in one sentence: team-prices.md, "Marks", second paragraph** (b3). Normality gives the constant prices. To put the low marks above their index bounds it is enough that a set of measure one is unbounded in κ. Repair: separate the two.
3. **Truncated tables: team-prices.md, "Marks", first paragraph** (b2). Every price of at least κ must be stored as one blank value. Otherwise there can be more than 2^κ colors. The phrase "truncated at κ" can be read this way, but does not say it. Repair: say so.
4. **Few players: team-prices.md, "One-cardinal upper arguments"** (second half of b4). With fewer than κ players, fineness and completeness put the ultrafilter on the one set of all players. Repair: one sentence.
5. **The final board: team-prices.md, "Finite cut", last paragraph** (a2). K is the set of retained faces. V is the set of their vertices. P is V together with the points that only name retained players, owners or tokens. Repair: write this out.
6. **The rule for Shared implies Private: Weaker-bounds.md, section 5, first two sentences** (a3). The idea is stated, the rule is not. The shared rule accepts exactly when the private rule accepts and the owner of the token is the player. Repair: say so.
7. **The code used for the marks: team-prices.md, "Lower bound from the plain fragment", last paragraph** (a4). The code of a word on the low marks can be padded by the lowest M marks. Its price is an active point below a, because it is at most the largest point of the code. Both facts are needed for the full row to exist. Repair: one sentence.
8. **The step after Lemma 5.3: the same section, first paragraph** (b5). Friedman has a standing assumption, Proposition A, for that part of his paper. Someone must check that his later lemmas use it only through Lemma 5.3. The text already says that it did not verify that part again. This concerns the lower bound Con(T), not the claim read here.

## Points judged mistaken, in whole or in part

- **The finite fragment is never listed** (a1). True, but nothing is missing. Section 1 says that F holds the finitely many axioms used in the two proofs, and that it claims only that such a fragment exists. The ultrapowers of the universe are defined by formulas, and the proof uses Łoś's theorem for finitely many of them. So no rank has to replace the universe. A remark would do no harm.
- **Why a requested index lies below the height of its face** (first half of b4). The reason is in the text. "One-cardinal upper arguments" says that the index is at most the designating row s. Since s ≤ q and q is below the height, so is the index. "By the indexing convention" refers to that.

## What I checked again

I went through these steps by hand.

- **Labels on the infinite board.** Success by averaging, in both versions. Failure of one group at all rows up to q. The indices are distinct, below κ, and at most their row.
- **Marks.** The count of colors, the arities, the argument that moves a free high mark through κ places, and the bound d from the number of low points.
- **Finite cut.** All faces of a height are settled before it is processed. Every request lies strictly lower, or needs only the singleton already present. In step 2 every active point from a upward is settled. In step 3 every threshold from L upward is settled. Failures survive because a smaller team has fewer owners and the cut board has no new offers.
- **From ZFC to PA.** Instance n is a Σ⁰₁ sentence. One proof with n free uses finitely many axioms, and each numeral needs one axiom of the scheme.
- **Shared implies Private.** With the rule in point 6, the two failure tests agree and the labels carry over.
- **The recursion.** The record count 2t + 1, the least complete row as the price, both directions, and the faces of d + 1 points.

I wrote no program.

## Not checked by anyone here

- Friedman's argument after Lemma 5.3, and so the bound Con(T). Both readers looked up the statement of the lemma. I did not look it up again.
- The textbook theorems named above, used from general knowledge.
- The control in which offers see only prices, and sections 3 and 4 of Weaker-bounds.md.

Both readers also checked the strictness arguments in sections 1 and 2 of Weaker-bounds.md and found no fault. The claim does not include them, so their status does not change.

## Status

The status of this claim goes from draft to **checked by a second reader**, assuming only the textbook theorems named above. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument for the claim, neither wrote it, both come from the other vendor, and both say "holds as written". The [pair-agreement note](../results/supercompact/finite-operations/supercompact-pair-agreement.md) is a draft, but the argument needs only its forward direction, which team-prices.md proves again.

- The headers of Weaker-bounds.md and team-prices.md name the claim with its own status. Everything else in these files stays draft, including the bound Con(T), the strictness arguments and the separate statements about one strongly compact or one supercompact cardinal.
- The same status is repeated on the principle pages [PV](../principles/pv.md) and [SH](../principles/sh.md), in the [list of principles](../principles/README.md), on the [topic page](../results/supercompact/README.md), on the [page about finite degrees of compactness](../definitions/finite-degree-compactness.md), and in a dated note in the [history entry](../history/lines/rw-unf.md).
- The one-word entries for the whole files in `history/sources.tsv` and `site/data/source-map.json` stay "draft", because the files hold other claims too.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits the two files can take the eight points from here.
