# Report: Replay Windows with fewer replay points (reader c, the repaired text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [fewer-replay-points.md](../../results/rw/replay-windows/fewer-replay-points.md) as committed in 109bf58 and c0e60ce (SHA-256 beginning 22ef2f8535ae). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6), for the first text and for the repairs, in separate instances
reader: Anthropic Claude (claude-opus-5-6), a separate instance that wrote no part of the note and no earlier report. It read the earlier reports only after forming its own view
other vendor: no. The writer and all three readers are the same model, so they can share blind spots
claim: Write RW_d for Replay Windows with d whole words after the bits, RW⁰_d for the same with no resumption, and Q for the form in which Challenger brings a new table each round. (Theorem 8) PA proves Q(2m−1, 2k, N) → Q(2m, k, N) for all m, k ≥ 1 and N > 2k. (Corollary 9) PA proves RW_{2m−1} ↔ RW_{2m} for all m ≥ 1, and that RW_1, RW_2, RW⁰_1 and RW⁰_2 are equivalent. (Proposition 6, restated) PA + RW⁰_1 proves every Π⁰₂ theorem of Π¹₁-CA₀ with determinacy of bit games with Σ¹₁ payoff. (Proposition 6′) That theory proves Π¹₂ comprehension, if it proves that every set of numbers has a sharp.
verdict: holds as written

## Verdict for each part

| part | verdict |
|---|---|
| Facts (a) and (b) on flashes, Theorem 8 | holds as written |
| Corollary 9 | holds as written. It uses the audit's equivalence of Q_d and RW_d, which I followed again at each d ≥ 1 |
| The inner induction added to Theorem 1 (section 2) | holds as written |
| (1) and the lemma on normal forms in section 5 | holds as written |
| Proposition 6, restated, with sections 3.1 to 3.4 of replay-windows.md at one whole word | holds as written |
| Proposition 6′, assuming Theorem 3(c) of one-whole-word.md and the general theory of sharps | holds as written |
| "Against ZFC" in section 5, assuming Corollary 4 of one-whole-word.md | holds as written |
| "Where the argument stops" in section 5 | a remark on why one proof does not extend. It proves nothing and gets no status |

## What was read

- The note, every line. Of its script I read the part for section 9 and ran the whole.
- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 1 and 3.1 to 3.6, and [the audit](../../results/rw/replay-windows/replay-windows-audit.md), sections 1 and 2.
- [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md): its statements, its status, and the proof of its Proposition 6.
- After that, reports a and b, the summary and section 10 of the note.
- No outside text was opened.

## Checked

**Facts (a) and (b).** The choice of v(w,s) uses w and s only, and not the later end s′. This matters, because Keeper must write the last word before the later cuts exist. I looked at the edge cases. If the next flash is at e_i + 1, then s = s′ and the interval is empty. If s = 0, the last flash at or before s is e_0 = 0. If there is no later flash, L = N did not qualify, so a word of full length is quiet after e_i. The table P′ is causal, because whether L is a flash depends on the first L bits of w.

**The order of moves in Theorem 8.** In round 2j−1 of the small contest the partner is complete once z_{d−1} is written, since d−1 words are all it has. So the small cut s_{2j−1} is fixed before z_d is written in the large contest. Side B needs just that. In the other case, a play resumed before z_d, the cut comes from a filler play, and no new partner is made.

**Resumption.** Every boundary before z_i with i < d exists in the small contest. A play that was made by resuming before z_d shares its first d−1 words with an old partner. So it can itself be resumed later at an earlier boundary, through that partner. I looked for a chain of resumptions that leaves a play without a partner and found none. When side B repeats z_d, the word is still v(w, s_r) for the birth round r of the partner.

**Inspections.** For side A the partner is inspected in the small rounds 2j′−1 and 2j′, both after its birth. The two flashes lie in neighbouring intervals, so the block that starts at the first ends inside the second. One small round for each large round would not be enough: a single flash in the interval does not put a whole block there. This is where the factor 2 in the number of rounds is used. For side B the quiet stretch starts at s_r, which is below the large cut t_j. Changing the start of the clock from 2k to k is harmless, because nothing is inspected in the first round.

**Order of quantifiers and base theory.** Given k, take N from Q_{2m−1} at 2k. Then N > 2k > k. No other quantifier moves. All searches are bounded, and m, k, N may be nonstandard. The double induction has the same form as in section 2.

**The step between Q_d and RW_d.** Corollary 9 needs it in both directions and for every d, not only for the single sentences. I followed the audit's sections 2.2 to 2.4 with D = d, d = 1 included. The seed forces side A. In five rounds the clock pushes the cut from T to at least 2^T − 1. Two such steps reach 2^(2^T−1) − 1, which covers every slot of length at most T. In twelve physical rounds one target round is simulated. K = max(12k, d, 8) gives D ≤ T at every jump. All of this is uniform in d. The [earlier summary](../2026-12-31-claude-rw-below-laver-periods-summary.md) also states its claim for each d.

**The ring of four statements.** RW_2 → RW⁰_2 has fewer demands. RW⁰_2 → RW⁰_1 appends an ignored word. RW⁰_1 → RW_1 is Corollary 4, where the only boundary is before z_1 and a fresh play replaces it. RW_1 → RW_2 is Theorem 8.

**Section 5.** In (1) the tree of words that avoid a 1 after m is closed under initial segments, and an infinite path in it is a counterexample. In the normal form, δ can only change from true to false as j grows, so "for unboundedly many j" means "for all j". In the comprehension table I checked the timing. The announcement is at y_{n+1}, A's answer is at x_{n+2}, and it comes before y_{n+2}. If Keeper had side B, its announcement on x = 0 depends on the first n+1 bits of x only, so it stays when a witness is put after the answer. The bound q is in a word that Challenger writes straight after the bits, so a fresh play reaches it. If Keeper has side A, its answer 0 is given before the word u is written, so it is right for every u. Arithmetical comprehension comes from Σ⁰₁ formulas first, and only then is the normal form used. So there is no circle. The steps of 3.1 to 3.4 that are used do not resume a play.

**Proposition 6′.** This is Shoenfield's argument. Both directions are correct. The proof of Proposition 6 in one-whole-word.md is the same, and it was [read](../rw-one-whole-word/review-c.md) there.

**Programs.** The script of the note ran in 18 seconds and agrees with section 7. Its part for Theorem 8 uses boards that read only first bits. I wrote a separate program in which random tables read every bit of x, y and all words. It plays the large and the small contest side by side with fresh plays and resumptions at all boundaries. It keeps the runs in which the small inspections succeed, and then tests the large ones. This gave 3194 completed contests and 3822 inspections for (d,k,N) = (2,2,9), (2,3,12), (4,2,9) and (4,3,12), without a failure. It also tested (a) and (b) for all 16,384 causal maps from one word of three bits to rows. This program does not use a winning strategy for the small contest, so it tests the simulation and not the existence of a strategy. It is not kept in the repository.

**Attempts to break it.** I tried these, and none worked: a last word by side A in place of side B (fact (a) then says nothing useful, as the note says); m = 0 (not claimed); k = 1 (nothing is inspected); a last word chosen with knowledge of later cuts; a resumed play whose partner was never made; a conflict with a lower bound in this repository.

## Are the gaps named by reports a and b closed?

| finding | closed? |
|---|---|
| a1, b1: the false normal form | yes. The false sentence is gone, the claim is lowered to Π¹₁ comprehension, and the coding of functions by words is proved |
| a2, b1: where the argument stops | yes |
| a3, b4: ZFC, and the question at two whole words | yes. The second is now Corollary 9 |
| a4: status of bounds for the restricted game | yes |
| a5, b2: induction inside a round | yes, as the statement S′(r,m) |
| a6: comment in the script | yes |
| b3: wording on Q | yes |

## Findings

None of these touches a statement or a proof.

1. Place: section 5, Proposition 6′.
   Problem: the proof also uses the general theory of sharps (levels of L[a] at indiscernibles satisfy ZFC and are elementary in each other). The statement names only Theorem 3(c).
   Repair: the status line now names both.
2. Place: section 5, section 8 and the last paragraph of section 9.
   Problem: they call one-whole-word.md a draft. It has been checked since.
   Repair: a dated note under the status says so. The text is left as it was.
3. Place: [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), the paragraph "Decision", and [the assessment](../../results/rw/replay-windows/research-status.md), section 6, item 1.
   Problem: both ask whether RW_2 already gives the consistency of a Woodin cardinal. By Corollary 9 and Theorem 1(b) of one-whole-word.md, ZFC with "every real has a sharp" proves RW_2. So PA + RW_2 does not prove Con(ZFC with one Woodin cardinal), if that theory is consistent. Otherwise the theory would prove its own consistency, since a Woodin cardinal gives sharps for all reals.
   Repair: for the writer of those pages. The ledger entry says so.

## Not checked

- Theorem 3 and Corollary 4 of one-whole-word.md, and the outside theorems it uses (Martin, Silver, the theory of sharps).
- Sections 1 to 4 and 6 again as a full third reading. I read them, found no fault, and checked closely what Corollary 9 uses: Lemma 3, Theorem 1 and Corollary 4.
- Whether the results are known. I did not search the literature.
- Anything in Lean.

## What the result depends on

- Theorem 8: only the definition of Q.
- Corollary 9: also the equivalence of Q_d and RW_d in the audit (checked by a second reader), and Corollary 4 of the note (checked by a second reader).
- Proposition 6: sections 3.1 to 3.4 of replay-windows.md at one whole word. The header there reports draft for the file, apart from two claims. I followed these sections at this depth, and so did [reader c of one-whole-word.md](../rw-one-whole-word/review-c.md).
- Proposition 6′ and "Against ZFC": one-whole-word.md, checked by a second reader with outside theorems assumed.
