# Report: All fixed depths of RW together prove the same halting statements as projective determinacy

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/rw/replay-windows/replay-windows.md`, `results/rw/replay-windows/numerical-finitization.md` and `results/rw/replay-windows/replay-windows-audit.md` at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes
claim: PA with one axiom RW_d for each standard number d proves exactly the same Pi^0_2 sentences as full second-order arithmetic with the scheme of projective determinacy (real parameters allowed). Nothing is claimed for the single sentence RW.
verdict: holds as written

Second verdict, for the draft sandwich in sections 6.1 to 6.3 of the audit (the one-game version S): **holds as written**.

Counts: 0 errors, 0 gaps, 5 minor points.

## The claim as I understood it

A board is a finite table whose output bit at time t depends only on the first t bits of each input word. Two sides, A and B, first write two words bit by bit, then alternately write d whole words. Keeper must fix a side and a bit strategy for every starting word, once and for all. Challenger picks plays and may reopen any play just before a whole-word move. An output is "live" if Keeper had side A and "quiet" if Keeper had side B. All outputs are inspected on one increasing list of cuts. After its birth round, a live output must have a 1 in every interval between cuts and a quiet output must have none.

RW_d says: for every number of rounds k there is a length N at which Keeper wins on every board. This is a Pi^0_2 sentence for each fixed d.

Let T be two-sorted second-order arithmetic with full comprehension and induction, plus determinacy for every bit game whose payoff is given by a formula with number and set parameters. The claim has two halves.

1. For each standard d, T proves RW_d. The proof may depend on d, and it must work for all k inside T, also nonstandard ones.
2. If T proves a Pi^0_2 sentence, then PA with all the RW_d proves it.

Both halves are shown in an ordinary metatheory. The claim does not say that PA proves the comparison.

For S, one table and one commitment serve the whole contest. The sandwich says: the Pi^0_2 theorems of a theory L (comprehension without set parameters, determinacy without set parameters, and a small base) are among those of PA with all S_d, and these are among those of second-order arithmetic with determinacy for formulas without set parameters.

## Read

- `replay-windows.md`, sections 1 to 4 in full, as the argument. Sections 5 and 6 were read, not checked.
- `numerical-finitization.md`, sections 1 to 4 in full, as the argument. Sections 5 and 6 were read, not checked.
- `replay-windows-audit.md`, sections 1, 2, 3.2 and 6.1 to 6.3. Section 3.2 is used by 6.1 and 6.3. The rest was read, not checked.
- `principles/rw.md`, for the statement. Its rules agree with those of the draft.

I read no other report on this claim. The review notes on the principle page told me the verdicts on neighbouring claims before I had finished.

## Checked

### First half: T proves each RW_d

- **Smaller horizon to larger horizon.** If Keeper wins the remaining contest at length N, Keeper also wins it at N+1: cut Challenger's choices to N, fill Keeper's words and strategies arbitrarily, keep the cuts. This needs the outputs at N+1 to restrict to those at N. Causality gives that. New starting words restrict too. So the failure sets do shrink as N grows.
- **Keeper's moves keep badness.** A success after one fixed infinite move at some horizon is a success before it. For a cut, only horizons at least as large as the cut count. This is said in the text.
- **Challenger's moves.** At each horizon the set of moves that keep failure is nonempty, clopen and decreasing. The space is compact, since a move is a finite index with possibly one binary word, or one table. Weak König's lemma applies. No continuity of Keeper's whole-word answers is used. This was the place I most expected a hidden assumption.
- **The first board.** In RW the board comes before everything. A board that is bad at N+1 restricts to a board that is bad at N, so one infinite bad board exists if no N works for k.
- **Whole-word moves.** For side A the residual formula is kept. For side B its negation is kept. Parity is right in both cases: Keeper's words are the existential ones. Saved prefixes stay good on every reopening.
- **Nonstandard k.** The induction is on the existence of one coded history with the invariant. For a fixed d the invariant is one formula, since there are d+1 residual formulas for each side. Each round adds boundedly many existential choices, so no choice principle is hidden. The bound for a finite list of rows is itself proved by induction. Full induction is in T.
- **Parameters.** Starting words and boards are real parameters. T allows them. This is where lightface determinacy would not do, and the text says so.

### Second half: a failure survives in the cut

- **Setup.** The model M is countable and nonstandard, satisfies every RW_d, and has a failing number a. The number k is nonstandard and above a. RW_d is used only inside M, with its quantifier over k applied to this k. No standardness of a is used.
- **The seed.** Every output at the seed has a 1 at each even time. Two consecutive intervals cannot both avoid the even numbers. So side A is forced, and then Challenger's free word y produces every word with 1s at the even places. Every start used later is of this kind.
- **The schedule.** There are countably many tasks at each stage, each takes one round, and every standard stage is a position inside M from which Keeper still wins. The cut I has no last element and lies below N. Live outputs have unboundedly many 1s on I. Quiet outputs have none after their birth cut.
- **Closure under powers of two (section 3.3).** For side B the two words with the same first c bits force the same number i, and one of them makes the output eventually 1. For side A the strategy's answers form a set inside M equal to I below 2^c. If 2^c were outside I, that set would be I itself, and PA would give it a last element. The choice "is i in I" is made outside M, but only between two words that are both in M. That is legitimate. Only closure under successor is used before this point.
- **The other proof of closure (section 3 of the finitization note).** I redid the four-round lemma. For two live rows, one needs a time at least i-1 and the other a time below i, in the same interval. Every such interval contains i-1, and two disjoint intervals cannot. The case i=0 is treated separately. The growth bound after the lemma has the right number of steps.
- **Sets on the cut.** Bounded comprehension, induction for sets, and the restriction of strategies and tables all follow from closure under powers of two and from taking least failures inside M.
- **Slots.** A tuple has exactly one matching address for each length n, and that address lies in I exactly when n does. So the output has unboundedly many 1s on I exactly when the coded table does along that tuple.
- **Back through the d whole words.** The induction is over saved prefixes of plays that really occurred. At Keeper's move the actual next word is the witness. At Challenger's move every set of the cut model has a representative that was tried at that same prefix. The length d is standard, so this external induction is sound.
- **From formulas to tables (section 3.5).** The number d depends only on the formulas, not on the parameters. For a fixed tuple in the cut model the finite approximation has standardly many decodings and probes, all with positions in I, so it settles at the truth value. The table is built in M without mention of I.
- **No circle in comprehension and choice (section 3.6).** Determinacy of the announcing game comes from the table argument alone. B cannot win, because its announcement is fixed before A's answer is used. The set is then computed inside M from A's one strategy. Full comprehension is not assumed anywhere. Each needed induction instance follows from a comprehension instance and induction for sets.
- **End.** A bounded test on numbers of I has the same value in M and in I, and a lies in I. So the cut model satisfies the chosen finite fragment of T and the failure. A proof in T uses only finitely many axioms, so this already contradicts it. Different fragments may use different d. That is exactly why the result is about the scheme.

The two notes give separate routes: the finitization note treats the registration form Q_d, and the original draft treats RW_d directly. The claim needs only the second. Passing from Q_d to RW_d also works, by section 2 of the audit.

### Second verdict: the one-game version S

- **Upper side (6.1).** For fixed d, the least failing k is definable. The leftmost infinite branch of the tree of bad tables is arithmetically definable. The payoff for that one table is then a formula with no set parameter. After Keeper's single commitment, no further game has to be determined. The compactness argument goes through.
- **Three branches (6.2).** I checked the times: the answer comes at 2c+3, after the whole question, whichever side asks. Neither side can choose to be the questioner, since the other side would answer correctly for the cut. Both cases where a question never finishes give the stated default. The removal of the condition 2c+3 in I is sound, since I contains a nonstandard number.
- **Combining games (6.3).** If some listed game is undetermined in a structure, H has there the payoff of the first such game, so H is undetermined too. This uses one cut for the whole list, as it must. Comprehension without set parameters gives the set of failing indices of a family, and then the least one. The argument rightly stops at families indexed by reals.

### Small computations of my own

Scripts written for this report, a few seconds in all. They test finite details only and say nothing about cuts.

- Causality of the board in section 3.1: 20,000 random pairs of inputs, no failure.
- Every word of length 3 to 9 with 1s at even places is an output at the seed: 88 words, no failure.
- Matching slots against a random table: 300 cases with d = 0 and 1, no failure.
- The four-round lemma at cuts 1, 2 and 3, over all lists of cuts at one length for each: every excluded answer pattern loses, and the surviving pattern forces the second cut to at least 2^m - 1.
- The criterion for constant outputs in section 2 of the draft: all 4,036 cases with k at most 4 and N at most 9 agree.
- Causality of the three-branch board in 6.2: 40,000 random pairs, no failure.

## Not checked

- The Koellner–Woodin theorem and everything drawn from it about Con(ZFC with a Woodin cardinal). The claim here does not use it.
- The Martin–Steel theorem. The claim does not use it either, since T has determinacy as axioms.
- The remarks in section 4 on the single sentence with d = k, and sections 5 and 6 of both notes.
- The remark that bit games and integer games agree over second-order arithmetic. T is defined with bit games, so nothing depends on it.
- The papers by Gitman and by Manthe cited in 6.3. They support a caution, not a step.
- The Lean files. I did not look up any theorem on the web.

## Findings

1. Place: `numerical-finitization.md`, equation (1), against the claim as stated on the principle page.
   Problem: minor. This note proves the equality for Q_d, not RW_d. It calls its proof independent of the simulation. A reader who takes this file alone as the proof for RW_d misses a step.
   Repair: name section 2 of the audit as the bridge, or point to equation (3) of `replay-windows.md`, which treats RW_d directly.
2. Place: `replay-windows.md`, section 4, proof of (3), and `numerical-finitization.md`, section 4, "Arithmetic consequence".
   Problem: minor. Both end with compactness. It is not needed, since a proof in T uses finitely many axioms and one fragment already gives the contradiction. The text also does not say that the basic axioms for numbers hold in the cut. They do, because they have only universal number quantifiers or bounded witnesses.
   Repair: one sentence.
3. Place: `replay-windows-audit.md`, section 6.1, second paragraph.
   Problem: minor. It refers to "the compactness argument of §3.2", which is written for another contest, where boards arrive during play and A answers one question with one bit. For S the public strategy is an arbitrary one.
   Repair: refer to section 2 of `replay-windows.md`, whose argument covers S with the later commitments left out.
4. Place: `replay-windows-audit.md`, section 6.3, the sandwich.
   Problem: minor. L has determinacy with number parameters. "Lightface PD" on the right is not spelled out. If it means formulas with no parameters at all, the step to number parameters needs the least-failure argument given in the second bullet.
   Repair: say that the two versions agree over second-order arithmetic, for that reason.
5. Place: `replay-windows-audit.md`, section 6.2, last but one paragraph.
   Problem: minor. "The small cases are automatic" has an unstated reason: I contains the nonstandard number k, so every standard number and its power of two lie in I.
   Repair: add that clause.

None of these points affects a step of the proof.

## Confidence and what would change it

About 95 percent for the main claim, and about 92 percent for the S sandwich. The step that carries the most weight is the induction back through saved prefixes together with closure of the cut. I would lower the verdict if someone found a saved prefix at which a word of the cut model has no representative in the schedule, or a step in the first half whose formula grows with k when d is fixed. I looked for both and found neither.

## What the result depends on

- For the main claim by way of `replay-windows.md`: no other result in this repository, and no cited theorem beyond completeness, downward Löwenheim–Skolem and weak König's lemma.
- By way of `numerical-finitization.md`: also the equivalence of Q_d and RW_d over PA in section 2 of the audit, whose status is checked by a second reader. I read that section and saw no problem, but I did not recheck all its bookkeeping.
- No file was relied on without being read.
