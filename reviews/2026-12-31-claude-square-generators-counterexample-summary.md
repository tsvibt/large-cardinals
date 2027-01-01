# Summary of two reports: two generators give square algebras with arbitrarily many levels

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-square-generators-counterexample-a.md), [report b](2026-12-31-claude-square-generators-counterexample-b.md) and the [square counterexample](../results/f/square-counterexample/README.md) with its program [F-subsets.py](../results/f/square-counterexample/F-subsets.py), at commit 82e4558c5b5e. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and wrote neither
other vendor: yes
claim: the Theorem in §1 of the square counterexample, proved in its §§2 to 5. For every n ≥ 4 two labels generate, together with e, a finite square algebra with exactly n ordinary levels. So no bound on the number of generators bounds the number of levels.
verdict: holds as written

No error and no gap stands. Three minor points stand. They ask for clearer wording or a reference, not for a changed argument. Three other points are mistaken, or mostly so.

A *square algebra* is a finite left distributive table with an identity-like element e, in which "x∗(x∗y) = e" ranks the elements, ties allowed. A *level* is a class of tied elements. The *ordinary* levels are all levels except that of e. A *cube algebra* uses three applications of x in place of two.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | confidence in the theorem |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 99 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 99 percent for the main claim, about 98 percent for the exact counts and lengths |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step.

- **Findings.** Two points are in both lists: the size of H_n, and one phrase in §4. Each report has two more of its own.
- **Start 0 in §2.** Report b lists it as a minor point. Report a looked at the same case and found no trouble. I agree with a; see below.
- **Computations.** Each reader wrote a separate program. Their numbers agree where they overlap. Report b also ran `F-subsets.py`, which passed for n = 4 to 15. Report a only read it.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The size of H_n: §3, and the column |H_n| in §8** (a1, b3). H_n is the set generated under all products. The program counts only products formed from the left, one letter at a time. §§2 to 5 do not say that the two sets are equal. The theorem does not need it: it claims only a lower bound for the size, and it counts actions of such words. Repair: beside the table, cite the argument in §3 of [compatible rows](../results/f/compatible-rows/README.md), as §7 already does, or label the column as a count of words.
2. **"Another positive index at least 2 below them": §4, before the Claim** (a2, b1). This can be read as "at least two places lower", which is false for {3,4,5} when m = 5. The proof needs an index q with 2 ≤ q < m−1. Such an index exists, because P(U) > h leaves a value of at least 2 below the places m−1 and m. Repair: write "another index q with 2 ≤ q < m−1". For m = 3 no U has P(U) > h, so there is nothing to prove.
3. **A case check that is only announced: §5, third bullet** (a3). The phrases "as is also seen directly from §2 for the listed rows" and "the bits below l occur unchanged at their respective images" stand for a short check. I did it again, and every case holds:

   | raised row | start of V | old product | bit read from U∗W |
   |---|---|---|---|
   | {r} | s, then r | {s} | bit s is W_s |
   | Y | 0, 1 | {1} | bit 1 is W_0 |
   | A | 0, 1 | {2} | bit 2 is W_0 |
   | X | 0, 2 | {0} | bit 0 is W_0 |
   | X | 1, 2 | {2} | bit 2 is W_1 |
   | Z | 0, 2 | {2} | bit 2 is W_0 |
   | Z | 1, 2 | {3} | bit 3 is W_1 |

   Repair: add such a list.

## Points judged mistaken

- **The question in the returns note: §1** (a4). Report a says that the returns note does not pose the bound as a question. It nearly does. The end of its [§5](../results/f/returns/README.md) says that the corollary "separates two research questions", and the next sentence names the uniform bound on levels. The wording in §1 is fair. Both reports are right that the theorem settles this for square algebras in general. It does not settle it for those that come from the stronger systems E_∗, and §§1 and 6 say so.
- **The bit at −1: §2** (b2), for the most part. Report b says that for i = 0 the set D contains −1 and so lies outside the restricted algebra. But §2 opens with "Work first with finite subsets of the integers", and the law is proved there. D then is an ordinary finite set of integers. The product U∗V equals D only if V contains −1, which never happens after the restriction. A reminder would help, but nothing is missing.
- **"The count" that carries over: §5, last paragraph** (b4), for the most part. Report b is right that the whole extension has more actions than H_n. But the sentence two before says which action is meant: the one below B, with outputs at or above B replaced by infinity.

## What I checked again

I went through §§2 to 5 by hand, because the status depends on them.

- **§2.** The second form of the operation agrees with the table. All five cases of the distributive law hold. In the case s < p, when two tail positions survive, the parity of the first gap is unchanged and the needed bits lie below p.
- **§3.** The countdown, the single label with both 0 and 1, the count M_n and the closure for one generator are right.
- **§4.** The cost inequality holds for each start and each letter. The lower bound, the matching path, the first start and the formula for two letters are right.
- **§5.** The flags, the cube ranking, all cases of the law, the trajectories and the generation by the three raised rows are right.

I also wrote a third small program from the tables in §§2 and 5. For n = 4 to 9 it confirms:

- H_n, formed from words, is closed under all products, and so is the extension with ten more labels;
- both rankings are exact, with n and n+1 ordinary levels;
- the three raised rows generate the extension;
- M_n actions occur below B, also in the extension;
- the first reading takes 2^(n−3)−1 letters.

For n = 4 to 6 it confirms the distributive law on every triple of the extension.

## Not checked by anyone here

- §6, on stronger extensions, and §7, on the refined count for the returns argument. Both readers read §6 without refereeing it. Neither checked §7.
- The notes [thresholds](../results/f/square-counterexample/thresholds.md) and [return-descent](../results/f/square-counterexample/return-descent.md), and their programs.
- The outside discussion linked in §1, and priority.

## Status

The status of the Theorem goes from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it. Both readers read the whole argument of §§2 to 5. Neither wrote it, both come from the other vendor, and both say "holds as written". The Theorem rests on no other result in this repository.

- The header of the square counterexample is the reference. It now names the Theorem with its own status. §§6 and 7 stay draft.
- The hoped-for bound was already called **refuted**. The refutation is now by a checked argument. It concerns square algebras in general. F is not refuted, and the question for the systems E_∗ stays open.
- The status is repeated on the page for [F](../principles/f.md), on the [topic page](../results/f/README.md), in the [history table](../history/README.md) and in the [history of F](../history/lines/f.md#cardinalsf-square-counterexample).
- The one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json` are unchanged, because the file holds other claims too. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits the file can take the three points from here.
