# Report: Replay Windows with fewer replay points (reader b)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from `results/rw/replay-windows/fewer-replay-points.md`. That file was not yet committed when read; the branch stood at commit 32234a0a8ff2. SHA-256 of the text read begins `a01c0d555a6f`. Nothing here is peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a fresh job that took no part in the note
other vendor: no; this was a reading inside one research job. I did not read the other referee's report.
claim: PA proves, for all d >= 0, k >= 1, N > k and every single board: Keeper has the same outcome (win or loss) under the rules R+ (resume anywhere), R (the RW rule), R- (only before a Challenger word) and Rc (only before a Challenger word z_i, i >= 2). Hence PA proves RW- <-> RW and, for all d, RW-_d <-> RW_d, with the same N. The same for the registration form Q.
verdict: holds with repairs named

**How to read this verdict.** The claim above (Theorem 1, Lemma 3, Corollary 2, the registration form, Corollary 4) holds as written. So do Proposition 5 and Proposition 7. The repair concerns Proposition 6 in section 5, a side result that the claim does not use. Its proof has a false step, and as written it proves less than it states.

## Read

- The note, all of it, and its script `check-fewer-replay-points.py`.
- `replay-windows.md` sections 1 to 4, `replay-windows-audit.md` sections 1 and 2, `research-status.md` section 6.
- `principles/rw.md` (the statement), `principles/fp.md`, and the statement in `principles/et.md`.
- The opening sections of the newer draft `one-whole-word.md`, only for comparison with finding 1.
- No outside text was opened. Finding 1 is argued from scratch.

## Checked

**Definitions (section 1).** They agree with `replay-windows.md` section 1 and with `principles/rw.md`. A resumed play keeps occurrence, side, bits and earlier words. A row is not inspected in the round of its birth. Each of R+, R, R-, Rc, R0 gives the Challenger a subset of the options of the one before. Scoring depends only on the content.

**Lemma 3.** I went through every possible opening again.

- A resumption inside the bits, or just before z_1, is matched by a fresh play. The side's bits are a fixed function of the opponent's earlier bits at that occurrence, and the copied part came from the same function.
- Before a Challenger word z_i with i >= 2, the same boundary exists in the imagined history, because that history holds a play with the same content.
- Before a Keeper word z_i with i >= 2, the word z_{i-1} is a Challenger word, so the Challenger can write it again. For i = 2 this is a fresh play. No Keeper move falls between.
- Limits: d = 0 (only fresh plays and resumptions inside the bits), d = 1 (for side B the only word is a Challenger word and comes right after the bits), and a resumption that copies the whole bit play.

I found no case that is missing. In the transfer of strategies, Keeper's Rc strategy may look at whether plays were fresh or resumed. This does no harm, since it is fed the imagined history.

**PA.** The objects are finite and bounded by primitive recursive functions of (d, k, N). The induction statement is bounded and has no hidden dependence on d being standard. See finding 2 for one inner induction that should be named.

**Corollaries.** The sentence version takes d = k and keeps N. For Q, the new table of a round enters both histories before the opening, and the rest is unchanged. For d <= 1 the rule Rc has no boundary, which gives Corollary 4. For d = 2 the only boundary is before z_2 at side A. The passage of known bounds from RW to RW- is correct, for the single sentence and for the scheme axiom by axiom.

**Proposition 5.** I checked both strategies by hand, and by program. In round 1 with a = b = 1 the cuts t_2 = 6, t_3 = 7 are forced. The resumption before z_2 then gives the row {5,6}, which misses (6,7]. With side B the quiet row {7} forces the cuts 4, 5, 6, and a = 1 gives a 1 at 6 in round 2. Under R0 both of Keeper's answers in round 2 work for both values of b.

**Proposition 7.** Both directions hold. In FP+ with repeated answers, the distinct tuples in order of first removal form a legal play of FP. An unfinished play of FP can be continued in imagination. Conversely the extra turns in FP+ only add tests.

**Proposition 6.** I checked these parts and they hold: the use of fresh plays only for 3.1 to 3.3 of the source note; the determinacy paragraph; the causal timing of the comprehension table (announcement at y_{n+1}, answer at x_{n+2}, lengths t-n-2 and t/2); the exclusion of side B; the correctness of both answers of side A. So every set {n : theta(n)} is in the collection S, where theta(n) says: there is u such that for all v the row P_n(u,v) has unboundedly many 1s. The step that fails is the next one (finding 1).

**The script.** I read it and reran it: 22.5 seconds, no violation, the same counts as in the note (256, 256, 4096 and 9300 boards; 28 and 0 separations). The reduction to first bits, the fixed zeros up to position k+1 and the merging of equal plays are sound.

**An independent check.** The note says its script does not test R+ or the bit part. I wrote a separate exact minimax (not kept in the repository). Its boards read the first bit of s, x, y and of each word, so that starts, bit strategies and resumption inside the bits matter. On 1125 random boards with k = 3, d = 0, 1, 2, 3 and N = 6, 7, the rules R+, R, R-, Rc always had the same winner. For d <= 1 the rule R0 agreed too. One board for (d,k,N) = (2,3,7) was won under R0 and lost under R. The board of Proposition 5 came out as claimed. These are small tests, not part of any proof.

## Findings

1. Place: section 5, proof of Proposition 6, paragraph "Normal forms": "In ACA_0 every Pi^1_1 formula about n,u is equivalent to one of the form: for all v there is m with delta(n, u|m, v|m), with delta bounded (Kleene normal form)", and the sentence "So every Sigma^1_2 formula with parameters has the form theta".

   Problem: false when v is a binary word, as it is here. Kleene's normal form quantifies over functions from numbers to numbers. Binary sequences form a compact space. By weak König's lemma (available in ACA_0), "for all v there is m with delta(n, u|m, v|m)" is equivalent to "there is a length L such that every binary string v of length L has some m <= L with delta". That is a Sigma^0_1 formula. So the quoted claim would make every Pi^1_1 formula Sigma^0_1, which fails in every model of ACA_0.

   Coding functions by binary sequences does not rescue this step. The condition "for all v, P_n(u,v) has unboundedly many 1s" is itself arithmetical, by the same lemma: it holds exactly when for each m there is L > m such that every binary v of length L gives P_n(u,v) a 1 at some length in (m, L]. (If some m had no such L, the strings v without a 1 beyond m would form an infinite tree, and a path through it would be a v with boundedly many 1s.) Hence theta(n) is always equivalent to a **Sigma^1_1** formula. The quantifier over v adds nothing. The proof gives Sigma^1_1 comprehension, which is the same as Pi^1_1 comprehension, and not Pi^1_2 comprehension.

   Repair: replace Pi^1_2-CA_0 by Pi^1_1-CA_0 in the definition of T_2. For the normal form, use: every Sigma^1_1 formula phi(n) is equivalent to "there is a binary z such that P_n(z) has unboundedly many 1s" for a causal table P_n. Here z codes the function by its blocks of zeros, and the table outputs a 1 each time a new block of z is complete and the bounded matrix has held for all blocks so far. The same form with x,y as parameters gives Sigma^1_1 determinacy, so that half of the proposition stands. With this change the rest of the proof is correct.

   Consequences for the text. (i) The repaired proposition needs only one whole word: with d = 1, take u from x after answer 1, and u from y and the bound q from z_1 after answer 0. So it says nothing about RW^0_2 beyond RW_1, which equals RW^0_1 by Corollary 4. (ii) The paragraph "Where the argument stops", the second and third points of section 8, and "considerable strength" in the opening answer should be reread with the weaker T_2. The last phrase can stay if it refers to the repaired theory. (iii) I do not claim that the original statement of Proposition 6 is false. The draft `one-whole-word.md` claims that ACA_0 with boldface Sigma^1_1 determinacy proves that every set has a sharp. If that is right, Pi^1_2 comprehension might follow from it by another route. I did not check this. Until someone does, the original statement is open.

2. Place: section 2, "In PA".

   Problem: small omission. The induction is stated on the number r of rounds left, for positions at the beginning of a round. The step from r-1 to r passes through up to d further word moves, and d may be nonstandard.

   Repair: one sentence. Inside a round, use a second induction on the number of moves left, for positions with equal content and the same unfinished play p. It has the same bounded form. Nothing else changes.

3. Place: section 2, "The registration form".

   Problem: wording only. "The same proof" for Q cannot be board by board, since Q has no fixed board.

   Repair: say "for the same d, k, N".

4. Place: section 8, "Smallest open sub-question", and item 1 of section 6 in `research-status.md`. A remark, not a fault.

   By the compactness argument in finding 1, the payoff used in the upper bound for RW_2, "there is z_1 such that for all z_2 the row has unboundedly many 1s", is equivalent to a Sigma^1_1 condition, not merely Sigma^1_2. So the upper proof for RW_2 seems to need only Sigma^1_1 determinacy with enough induction, as for RW_1. This could make RW^0_2 against RW_2 easier, or show that depth two adds little to depth one. I have only sketched this. Status: draft remark.

## Not checked

- The two-way comparison with projective determinacy, the Woodin bounds and the equivalences of RW with Q, FP and ET. The note only quotes them.
- Sections 3.1 to 3.4 of `replay-windows.md` were read for their use of fresh plays, not reviewed as such beyond the steps that Proposition 6 uses.
- `one-whole-word.md`, except for reading its opening statements.

## What the result depends on

- Theorem 1 and its corollaries: only the definitions of RW and Q.
- Proposition 6: sections 3.1 to 3.4 of `replay-windows.md`, which back the claim "equation (3)" there, checked by a second reader; that header reports draft for the rest of that file.
