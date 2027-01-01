# Summary of two reports: all fixed depths of RW together, and projective determinacy

Written by Claude (claude-opus-5-6) on 2027-01-01 from [report a](2026-12-31-claude-rw-fixed-depths-projective-determinacy-a.md), [report b](2026-12-31-claude-rw-fixed-depths-projective-determinacy-b.md) and the three files they read, at commit 52d517c586dd. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for all three files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: PA with one axiom RW_d for each standard number d proves the same Π⁰₂ sentences as full second-order arithmetic with the scheme of projective determinacy, real parameters allowed.
verdict: holds as written

No error and no gap stands. Six minor points stand. They ask for a clause, a sentence or a better reference, not for a changed argument.

RW_d is the Replay Windows question with d whole-word moves. PA is Peano arithmetic. A Π⁰₂ sentence says "for all a there is b with D(a,b)", where D has only bounded quantifiers. The claim is about the scheme, with one axiom for each d. It gives no upper bound for the single sentence RW.

The files:

- **R**: [replay-windows.md](../results/rw/replay-windows/replay-windows.md), sections 1 to 4, the direct proof for RW_d
- **Q**: [numerical-finitization.md](../results/rw/replay-windows/numerical-finitization.md), sections 1 to 4, the same theorem for the registration form Q_d
- **A**: [replay-windows-audit.md](../results/rw/replay-windows/replay-windows-audit.md), sections 6.1 to 6.3, a related result for the one-game version S

Both reports also give a second verdict, on the chain of two inclusions for S in A, section 6.3. The Π⁰₂ theorems of a weaker theory L are among those of PA with all S_d. These are among those of second-order arithmetic with projective determinacy for formulas without set parameters.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 |

Both say "holds as written" for the result on S too. Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. All three findings of report b are about A. Two of them are also in report a. Report a alone has remarks on R and Q (points 1 and 2 below).

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **Q proves the equality for Q_d, not for RW_d: Q, equation (1)** (a1). Q says this correctly. But a reader who is sent to Q alone for the claim about RW_d misses a step. R, equation (3), proves the claim directly. A, section 2, gives the other route: RW_d and Q_d are equivalent over PA.
   Repair: one sentence in Q that names both places. The row on the page for [RW](../principles/rw.md) named only Q and the overview. It now names R too.
2. **The basic axioms for numbers in the cut: R, section 4, and Q, section 4, "Arithmetic consequence"** (a2, second half). Neither says that these axioms hold in the cut model. They do. The cut is closed under addition and multiplication, and bounded formulas keep their truth value there.
   Repair: one sentence.
3. **A reference to a different contest: A, section 6.1, "the compactness argument of §3.2"** (a3, b1). Section 3.2 is about a contest where new tables keep arriving and A answers one question with one bit. The argument carries over. Keeper's opening choice of a side and a strategy is a Keeper move, so a bad position stays bad. An [earlier summary](2026-12-31-claude-s-zfc-proof-summary.md) has the same point.
   Repair: refer to section 2 of R or of Q.
4. **"Lightface PD" is not defined: A, section 6.3** (a4, in part). The text does not say whether number parameters are allowed.
   Repair: state the scheme. The inclusion holds in either reading, as the next section explains.
5. **"The small cases are automatic": A, section 6.2** (a5, b2). The reason is missing. With c = ⌊(b−3)/2⌋, the inequality 2^c > 2b+3 fails for b from 5 to 12 and holds from 13 on. The small cases are harmless because the cut contains a nonstandard number, hence every standard one.
   Repair: add that clause.
6. **Number parameters in comprehension: A, section 6.3, first bullet** (b3). Folding a parameter into the input gives one set of pairs. The set for a fixed parameter is a slice of it.
   Repair: say that the slice exists by bounded comprehension with set parameters, which L has and which holds in the cut.

## Points judged mistaken, or narrower than reported

- **a2, first half** (the final use of compactness in R and Q). Report a says that it is not needed, which is right: one finite part of T already gives the contradiction. But the longer ending is also correct. Nothing needs repair.
- **a4, second half** (number parameters need the least-failure argument). The result on S does not use this step. In A, section 6.1, the least failing k and the infinite table are both defined without parameters. So determinacy for formulas with no parameters at all is enough for S_d. The first inclusion does not mention lightface PD.

## What I checked again

I followed these steps by hand. The only computation was the inequality in point 5, for b from 5 to 199.

- **T proves RW_d: R, section 2.** Failure at every length survives each Keeper move, and some Challenger move keeps it. For a fixed d there are d+1 residual formulas for each side, so the invariant is one formula. The induction on rounds therefore covers nonstandard k.
- **The cut: R, sections 3.1 to 3.3.** Side A is forced at the seed. Every word with 1s at all even places is an output of the seed. The cut is closed under powers of two, and before that only closure under successor is used.
- **Games on the cut: R, sections 3.4 to 3.6.** Each length has one matching slot. The induction goes back through plays that really occurred. The finite approximations settle. Determinacy for the listed games comes before comprehension, so there is no circle.
- **The transfer: R, section 4.** The model of PA with the whole scheme is fixed first, and d is chosen afterwards for each finite part of T. The witness a lies in the cut because k > a.
- **The form Q_d: Q, sections 3 and 4.** The four-round lemma, the growth formula, and the closure of the cut.
- **The version S: A, sections 6.1 to 6.3.** The definable infinite table, the answer time 2c+3, both clock branches when a question is never finished, and the combined payoff H, which equals the payoff of the first undetermined game.

They hold.

## Not checked by anyone here

- The theorem of Koellner and Woodin, and the step from this claim to Con(ZFC with one Woodin cardinal). That bound has its [own summary](2026-12-31-claude-rw-lower-one-woodin-summary.md), where a gap stands.
- The remarks in R and Q on other rules, on the restricted question U_d, on the single sentence with d = k, and on bounded memory. Report b did check U_d and the restricted form with d = k. Report a did not check the second, so neither counts as part of this verdict.
- The sketch in report b that ZFC proves that L has a model. It is the reader's own test, not part of the text under review.
- The Lean files, and the scripts that come with the write-ups.

## What the result depends on

The claim for RW_d depends on no other result in this repository and on no published theorem beyond standard logic: completeness, the downward Löwenheim–Skolem theorem and weak König's lemma. The result on S also uses steps of A, section 3.2, which is a draft as a whole. Both readers checked the steps that are used.

## Status

The status of two claims goes from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- **The claim above**, equation (3) in R. No further assumption. It concerns the scheme only.
- **The two inclusions for S**, in A, section 6.3, with the theory L as defined there. No further assumption.

The headers of R and A now name these claims. The same status is repeated on the pages for [RW](../principles/rw.md) and [S](../principles/s.md), in the [list of principles](../principles/README.md), on the [topic page](../results/rw/README.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/rw-unf.md).

Left as they were:

- Q stays draft as a file. Its equation (1) was read too, but it is not the claim named in the reports.
- The lower bound from RW to one Woodin cardinal stays draft. This claim is only one step of it.
- The one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json`, because those files hold other claims too.
- Everything under `site/`. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits R, Q or A can take the six points from here.
