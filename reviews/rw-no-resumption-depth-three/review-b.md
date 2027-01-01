# Report b: Replay Windows without resumption at three whole words

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/rw/replay-windows/rw-no-resumption-depth-three.md](../../results/rw/replay-windows/rw-no-resumption-depth-three.md) at commit cbbac4c08438. The SHA-256 of the text read begins with 9d9a8aaf5860. Not peer reviewed.

writer: Claude (claude-opus-5-6), in two separate instances (first text, and repairs)
reader: Claude (claude-opus-5-6), a separate reader who wrote no part of the note
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: (1) PA proves $RW_3\leftrightarrow Q^{\mathrm{coh}}_3$. (2) ZFC proves that the infinite games with and without resumption are both equivalent to determinacy of the games $G(P)$. (3) If PA is consistent, it proves neither $RW^0_3$ nor $RW^0$. (4) For each $d\ge0$, PA proves $RW^0_d\leftrightarrow Q^0_d$.
verdict: holds as written

| part | verdict | assumed |
|---|---|---|
| Theorem 1 | holds as written | the registration form of Theorem 1 of the source note, and the audit's $Q_3\leftrightarrow RW_3$ |
| Theorem 2 | holds as written | nothing from this repository |
| Corollary 3 | holds as written | Corollary 4 of the source note, Theorems 2 and 3(a) of one-whole-word.md, and that $\Pi^1_1$ comprehension proves Con(PA) |
| Proposition 4 | holds as written | nothing: the construction in section 2 of the audit was read again, line by line |
| Section 4, the two repeated-word arguments and the two conditions for an answer | hold as written | Theorem 1 and Proposition 4, for "the whole question" |

The question whether PA proves $RW^0_3\to RW_3$ is open, and the note says so.

## Checked

I checked the parts without an earlier reader first. Report a was open beside the note from the start, so this reading was not blind to it. I redid each step myself.

**Proposition 4.** I followed sections 2.2 to 2.4 of the audit with fresh plays only.

- *Seed.* A seed row has a 1 at every even time. Two successive nonempty intervals together contain an even number. So side B loses by the third round, and $K\ge8$.
- *Starts.* At the seed the Challenger is B and owns $y$. The output is $y_t$ at odd $t$ and 1 at even $t$. So every start with 1s at the even positions costs one fresh play. Keeper's whole words have no effect there.
- *Clock, side B.* Two $x$-words that agree up to $c$ get the same $y_1,\ldots,y_c$ from the fixed strategy, hence the same $i$. The rows are complementary from $p$ on. Both are born before round 4 of the block, and the cut is already at least $p$.
- *Clock, side A.* The bit $x_p$ depends only on $y_1,\ldots,y_c$. The cases $h(0)=0$, first zero at $i>0$, and $h$ constantly 1 need one, two and one plays. In the middle case an interval with a time at least $i-1$ and a time less than $i$ contains $i-1$. Two disjoint intervals cannot both contain it.
- *No hidden replay.* In each comparison only the bits must come back, and the permanent strategy gives that. The words may differ, because the clock ignores them.
- *Slots.* The largest slot for length $T$ is at most $2^{(D+2)T+2}-1$. Two jumps pass it, since $(T+2)T+2\le2^T-1$ for $T\ge8$ and $D\le K\le T$.
- *Inspections.* A live row gives its hit in the first physical round of the block, at a slot of a length in $(b_{j-1},b_j]$. A quiet row is inspected without a break from $b_{j-1}$ to the end of the block, and that stretch holds all slots of those lengths. Both facts concern finished rows only.
- *Sizes.* The first target cut is at least $K+2>k$, the later ones increase, and $N$ is the same. $K\ge d$ holds by definition, and $d=0$ gives no trouble.
- *Easy direction.* Each section of the board is registered at the beginning of the round after its start is born. Fresh plays go to fresh plays.

**Corollary 3.** Ignored extra words do not change who writes $z_1$. For the single sentence at $k$ one adds $k-1\ge0$ words. $RW^0_1$ and $RW_1$ agree board by board, since at one word the rule $R^c$ has no boundary. I read the proofs of Theorem 2 and Theorem 3(a) of one-whole-word.md. Neither uses the theorems on sharps. $T_1$ contains $\mathrm{ACA}_0$, so with $\Pi^1_1$ comprehension it proves Con(PA). This sentence is $\Pi^0_1$, so Theorem 2 there applies. Gödel's second theorem ends the proof.

**Section 4.**

- *Side A at $P$, side B at $T$.* I checked who writes each word. At $T$ Keeper writes $y'$ and $z_2'$, and the Challenger writes $x'$, $z_1'$, $z_3'$. In the order $P,T,P,T$ every word of the Challenger is known when it is due. Both rows are $P(x,y,z_1,z_2',z_3)$, one live and one quiet.
- *Side B at $P$, side A at $T$.* At $T$ the Challenger writes $y'$ and $z_2'$, and Keeper writes $x'$, $z_1'$, $z_3'$. In the order $P,T,P$ both rows are $P(x,y,z_1,z_2,z_3')$.
- *The condition for a positive answer.* I checked that it is enough. Keeper plays $Q^{\mathrm{coh}}$ with $k$ rounds and copies a won contest $Q^0$ with $k+f(k)$ rounds, in which each tail table is registered as an ordinary one. An incoherent pair in the first $k$ rounds would leave $f(k)$ rounds for the punishment. So all pairs are coherent. See the remark below.
- *The condition for a negative answer* is the failure of the implication in a model, written out.

**Theorem 1.** I checked the clock, causality of both tail tables, who writes which word, the order of the moves, the saved word after a resumption of a resumed play, and the row identities in every case of the two proofs. A row of real round $j$ meets its first inspection in imagined round $2j+1$ or later. Coherence is used for the side of $T$ and nowhere else. The table $P$ is always an ordinary one registered in an earlier imagined round, as the definition asks. The induction is on a primitive recursive statement, so nonstandard $k,N$ do no harm.

**Theorem 2.** I checked both sides in (i)$\to$(iii), the case $d=0$, the use of finitely many single choices, and in (iii)$\to$(ii) that the cut at the birth of a quiet row lies beyond all its 1s.

**Attempts to break it.** I looked for a comparison in the audit that needs a repeated whole word of Keeper, for a clock whose mark falls outside the board, for a tail of a tail table, for a tail table played in the round of its registration, and at $k=1$, $d=0$ and $N=2k+1$. Nothing broke.

**The seven findings of report a.** Each is closed in the present text.

| finding | closed by |
|---|---|
| 1, repeated words | the new plays in section 4, checked above |
| 2, the step from $RW^0_3$ to $Q^0_3$ | Proposition 4, checked above |
| 3, the two answers | "from every position", and a model of PA |
| 4, Theorem 2 and the finite bound | now a suggestion, with the missing link named |
| 5, the short description | "a possible play on an earlier table" |
| 6, a draft under Corollary 3 | the new proof |
| 7, wording | the three places are changed |

## Not checked

- The explicit board of [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 3.1 to 3.4, on which Theorem 2 of one-whole-word.md rests. I took it with its present status.
- The statement about Con(ZFC) in section 3, which the note cites from one-whole-word.md.
- The explanations of why the infinite proof and other attempts do not settle the question. They are reasons, not theorems.
- No published work was looked up. Gödel's theorem and the proof of Con(PA) from $\Pi^1_1$ comprehension were taken as known. I wrote no program.

## Findings

None that needs a repair. One remark:

1. Place: section 4, *For a positive answer*.
   Remark: since the question is about PA, the bound $f$ and the punishment must be provable in PA, with $f$ total there. The sentence before it ("Does PA prove") implies this.

## What the result depends on

- [Replay Windows with fewer replay points](../../results/rw/replay-windows/fewer-replay-points.md), Theorem 1 with its registration form and Corollary 4: checked by a second reader.
- [The audit, section 2](../../results/rw/replay-windows/replay-windows-audit.md#2-a-finite-test-of-what-the-feedback-rule-buys): checked by a second reader.
- [Replay Windows with one whole-word move](../../results/rw/replay-windows/one-whole-word.md), Theorems 2 and 3(a): checked by a second reader, with no outside theorem named for these two.
