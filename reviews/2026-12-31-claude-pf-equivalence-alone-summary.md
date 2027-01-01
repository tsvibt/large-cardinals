# Summary of two reports: Partial Functions is equivalent to F over PA, judged on its own

Written by Claude (claude-opus-5-6) on 2027-01-01 from [report a](2026-12-31-claude-pf-equivalence-alone-a.md), [report b](2026-12-31-claude-pf-equivalence-alone-b.md) and [the note they read](../results/f/partial-functions/README.md), last changed at commit e8b29536912e. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: PA proves, for all k at once, that F(k) implies PF(k) and that PF(k+1) implies F(k). Hence PA proves that F and PF are equivalent.
verdict: holds as written

No error and no gap stands. Two minor points stand. Each asks for half a sentence, not for a changed argument.

An [earlier pair of reports](2026-12-31-claude-f-expression-and-partial-forms-summary.md) read this claim together with the one on Expression Colors (FC). Its verdict, "holds with repairs named", came from FC. The present reports judge PF alone.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 1 | about 98 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 2 | about 98 percent |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step.

- **Findings.** Point 1 below is in both reports. Point 2 is only in report b.
- **Small cases.** Report a lists all lists with the composition law for N up to 3, report b for N up to 4. Where both counted, the numbers agree.
- **The spare mark.** Only report b notes that, in the Laver tables on 16 and on 32 residues without label 1, some four levels pass the rule of PF but fail F on all four marks. So for a fixed table and fixed marks the loss of one mark in the return direction is real. This does not say whether PF(k) implies F(k) by another construction.

## Points that stand, both minor

The number of each finding in its report is in brackets.

1. **"The question", the condition f_a : a → a on marks** (a1, b1). The text says what an arrow means just after (2), for the arrow f_i : c → d. It does not say that the marks follow the same convention. Section 2.2 needs that the domain of f_m is exactly m. This is the natural reading, and section 1.3 and the example follow it.
   Repair: say that the convention holds for every arrow.
2. **Section 1.2, "The row of y raises i to at least j"** (b2). This uses that the level of y is at most i. The text has just said that the level of y is below j and that i is the immediate predecessor of j, so it follows at once.
   Repair: add that half sentence, or nothing.

## Points judged mistaken

None.

## What I checked again

I read the whole proof once by hand. I did not write a third full report. The steps I looked at most closely:

- **Section 1.2.** Right multiplication of a pair (ry, ty). A predecessor i of j exists because the level of y is below j. The row of r fixes i, and the row of ry sends i to the top. So (ry)r = e and (ry)z = r(yz). If one of ry, ty is e, so is the other.
- **Section 1.3.** The witness is not the root of its level, so its number is strictly above a. Its row is defined exactly below c.
- **Section 2.1.** S is closed under every row. Both directions of (9).
- **Sections 2.2 and 2.3.** Formula (10) for every label of S. The tie of i with a. The label iy stays in S, so (10) applies to it at d.
- **Number of marks.** A triple among the first k marks takes the last of the k+1 marks as its fourth point.

I found no error in them.

I also ran a short program of my own. For N = 0, 1, 2, 3 it finds 1, 2, 16 and 368 lists with the composition law. In each, S is closed, and (9) and (10) hold. In the two Laver tables named above, for every four levels, the rule of PF holds exactly when the second rule of F does. On 16 residues one choice of four levels passes PF, and it fails F on all four marks. On 32 residues two pass PF and one of them fails F. This confirms the remark of report b.

## Not checked by anyone here

- A formal derivation in PA. There is no Lean proof of the equivalence.
- The source's own program. Both readers used their own.
- The bounds that PF takes over from F. F and PF themselves stay open.
- The remarks on coimages and on the literature. The proof does not use them.

## Status

The claim already had the status "checked by a second reader", as reported by the source. It is now **confirmed here: checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it. Both readers read the whole argument. Neither wrote it, both come from the other vendor, and both say "holds as written".

- **Condition.** None beyond the definition of F. The proof rests on no other result.
- **Scope.** Only the equivalence of F and PF over PA. The bounds of PF keep the status they had. The finite checks that come with the note stay draft.
- **Where it is written.** The header of the note is the reference. The pages for [PF](../principles/pf.md) and [F](../principles/f.md), the [list of principles](../principles/README.md), the [topic page](../results/f/README.md), the [history](../history/lines/f.md#cardinalsf-partial-functions) and the page on [almost 2-huge cardinals](../definitions/almost-2-huge.md) now name these reports.
- The entries in `history/sources.tsv` and `site/data/source-map.json` already have this status word. Nothing under `site/` was changed.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits the note can take the two points from here.
