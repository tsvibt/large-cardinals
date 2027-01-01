# Summary of two reports: UNF, the weak Vopěnka principle for definable classes, and RW

Written by Claude (claude-opus-5-6) on 2027-01-01 from [report a](2026-12-31-claude-unf-weak-vopenka-and-rw-a.md), [report b](2026-12-31-claude-unf-weak-vopenka-and-rw-b.md) and the two files they read, at commit 52d517c586dd. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for both files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: (1) PA with UNF proves uniform Π⁰₂ reflection for ZF + "Ord is essentially subtle" + finite lists of weakly supercompact cardinals + a scheme of rank embeddings; this theory proves the graph form of the weak Vopěnka principle for definable classes. (2) PA proves that UNF implies RW, and PA does not prove the converse if PA with RW is consistent.
verdict: holds as written

Part 2 takes two published theorems on trust: *Stacking mice*, Theorem 0.1 (Jensen, Schimmerling, Schindler and Steel), and the Martin–Steel theorem. Part 1 needs neither. No error and no gap stands. Nine minor points stand. They ask for added sentences, not for a changed argument.

The files:

- **H**: [UNF-higher.md](../results/unf/copying-jumps/UNF-higher.md), sections 1 to 5 and 8, for part 1
- **Q**: [UNF-squares.md](../results/unf/copying-jumps/UNF-squares.md), section 7, with the second bound of section 1, for part 2

Part 1 is about ZF, without Choice. It does not give ZFC with the weak Vopěnka principle, and it does not give "Ord is Woodin". H says so too.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 | part 1: about 78 percent; part 2: about 78 percent, both with the earlier notes included |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 6 | part 1: about 80 percent; part 2: about 85 percent, given the two published theorems |

Both readers went through the whole argument for both parts. For the two bounds under part 2 they relied on the earlier reports named below. They are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Two minor points are in both reports.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The parameters of the records are not named: H, section 3, first paragraph** (a1, second half). The records now also carry b and M, and M moves with the columns. The text uses this when it says that M\* is the same parameter on both sides. The earlier note names only m and n. Repair: say "with parameters m, n, b and M".
2. **No reason for b < M: H, section 2, "Thus m < n < b < M"** (b1). The next paragraph gives the reason only for b < Jm. It is the same one: the jump from S to T moves m above its own domain endpoint, and this endpoint is at or above the last point of the column before T. Repair: one clause.
3. **Which cut is used where: H, section 2, the numbered list** (a2). The small-row scheme is used at six cuts, with parameters from the other side. The text says that statements about named cuts travel with arbitrary outside parameters. It does not list the cuts. Repair: one table with the cut, its column and the map that supplies it.
4. **From one truth formula to all codes: H, section 3, "Ambient truth"** (b2). The text does apply the two inclusions to the single partial truth formula. One step is unsaid: in V_κ this formula agrees with set satisfaction for every Σ_r code, nonstandard codes included. A finite part of ZF proves it by induction on codes. Repair: one sentence.
5. **No count for the whole proof: H, section 8** (a5, b4). The order of the choices is given in words: first the formulas, the levels and the largest k, then the arrays. Nothing in it fails. Repair: state the height, the number of past columns and the block length.
6. **Letters with two meanings: H, sections 1 to 5** (b6). W, D, P and R each name two things, here or in the notes used. Repair: rename, or add a line that lists them.
7. **The last steps for RW are left out: Q, section 7, paragraph on Replay Windows** (a4, b5). The reader must supply four facts. RW is Π⁰₂. ZFC with infinitely many Woodin cardinals proves that PA with RW is consistent, since it proves RW and has the natural numbers as a set. This consistency is itself a Π⁰₂ sentence, so PA with UNF proves it. The end is Gödel's second theorem. The link also goes to an overview page without the proof. Repair: write out these steps, and link section 2 of [replay-windows.md](../results/rw/replay-windows/replay-windows.md).
8. **Over which universe the collapse is generic: H, section 7** (a3). It has to be generic over the surrounding extension that holds the embedding. Repair: one sentence. This is outside the claim.
9. **Tuples of names: H, section 7, the item on lifting** (b3). A tuple in the extension has one name, and the lifted map must act on it entry by entry. The text names the evaluation formulas only later, for H. Repair: put the evaluation formula in the finite list at the forcing step, or use the standard name of a tuple, as report b proposes. This is outside the claim.

## Points judged mistaken

- **The source column must come after P** (a1, first half). Report a says that H keeps the older rule "after R". But the list of columns in section 2 puts P before the ordinary columns, and the source of a record is an ordinary column. So it comes after P.

Points 3 and 4 are weaker than the reports put them, because the text has part of what they ask for.

## What I checked again

I followed these steps by hand. Both reports call them central, or say that an error there would change the verdict.

- **One common cut: H, section 2.** D₀(M) = Jm by coherence, and (J ∗ F)(Jm) = J(F(m)) = JM. K starts to move points only at J(T₀), which is above JM. So KI(M) = KJ(M). The points m, n and b lie below the first moved points of D₀, of J ∗ F and of K, so KI fixes them.
- **Records with a moving parameter: H, section 3.** The source of the record keeps its own value of M, which is below its first point. Each of the three maps in the two clashes sends this value to the value at the next column. So the clashes close as in [UNF-embeddings.md](../results/unf/copying-jumps/UNF-embeddings.md), section 4.
- **The graph is a set.** Its pairs lie in N_b′, whose height is above λ′. The small-row scheme at b′ allows J as an outside parameter.
- **Return to the lower interpretation.** The club parameters lie below m, so both sides read the same classes. The configuration exists in N_M\*, so one exists in N_m′. This contradicts the transported denial.
- **Unbounded images: H, section 4.** The formula R mentions r only, and s is chosen after it. If the images were bounded, their least strict bound would be definable from κ, λ and z. It would lie below κ′, which is itself an image.
- **Weak Vopěnka: H, section 5.** The composite goes from G_κ to G_{κ+1}, the forbidden direction. The first arrow needs only Replacement and uniqueness. Empty graphs do no harm.
- **RW: Q, section 7.** I followed the four facts in point 7. The [upper bound for RW](2026-12-31-claude-rw-upper-woodin-summary.md) covers the one sentence with the number of rounds as a variable, as Q requires.

I ran no program. Neither did the readers: no step has a small finite case that would test it.

## Not checked by anyone here

- The printed text and the proofs of the two published theorems.
- A full formal account in PA of the proof transformations. They were checked as a plan.
- The second theory of H, section 1 (ZFC with at least ℵ_k measurable cardinals), and section 6 as a whole. Both readers give no verdict on them.
- The generic embedding scheme of H, section 7. Both readers followed it and found no wrong step, but it rests on section 6.

## Status

The status of both parts goes from draft to **checked by a second reader**. For part 2 this assumes the two published theorems. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- Part 1 rests on UNF-embeddings.md, which is [checked by a second reader](2026-12-31-claude-unf-lower-small-embeddings-summary.md). It also uses [UNF-sets.md](../results/unf/copying-jumps/UNF-sets.md) and [UNF-reflection.md](../results/unf/copying-jumps/UNF-reflection.md), sections 1 to 7. Both are drafts, read by both readers as parts of the argument.
- Part 2 rests on the bound for infinitely many Woodin cardinals in Q, which is [checked by a second reader](2026-12-31-claude-unf-lower-strong-woodin-summary.md), and on the upper bound for RW, which is too. If one of these goes down, part 2 goes down. Part 2 does not use part 1.
- The headers of H and Q are changed. The status is repeated on the [principle page](../principles/unf.md), on the [topic page](../results/unf/README.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/huge-extendible-supercompact-strong-vopenka.md).
- The one-word entries for the whole files in `history/sources.tsv` and `site/data/source-map.json` stay "draft", because both files hold other statements. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits H or Q can take the nine points from here.
