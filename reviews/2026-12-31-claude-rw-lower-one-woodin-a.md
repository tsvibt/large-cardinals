# Report: RW implies the consistency of ZFC with one Woodin cardinal

Written by Claude (claude-opus-5-6) on 2026-12-31 from [replay-windows.md](../results/rw/replay-windows/replay-windows.md) and [numerical-finitization.md](../results/rw/replay-windows/numerical-finitization.md) at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), first of two separate readers; I did not see the other report
other vendor: yes
claim: Peano arithmetic together with the sentence RW proves Con(W), where W is ZFC with one Woodin cardinal.
verdict: holds as written

The verdict takes one published theorem on trust: Koellner and Woodin, Theorem 7.10. I compared its statement with the use made of it. I did not check its proof. Three minor points are listed below. None of them affects the argument.

Below, "RW file" is `replay-windows.md` and "Q file" is `numerical-finitization.md`.

## The claim in my words

RW says: for every number k of rounds there is a word length N above k such that Keeper wins the k-round contest, with k whole-word moves in each play, on every causal board of height N. The claim is that a model of PA with RW cannot contain a proof of a contradiction from W. It is a statement about provability in PA. It does not say that a Woodin cardinal exists, and it is not a statement about the standard numbers only.

The proof has four parts.

1. In a countable nonstandard model M of PA with RW, play standardly many rounds of a contest with a nonstandard k. The inspection times define an initial segment I of M, closed under exponentiation.
2. The restrictions to I of the words of M form a family S. In the two-sorted structure (I, S), the formula-defined bit games in a given finite list are determined. Comprehension and countable choice for a finite list follow.
3. So every finite part of second-order arithmetic with projective determinacy holds in some such (I, S). The structure keeps a given failure of a "for all, there exists" sentence of arithmetic.
4. Second-order arithmetic with projective determinacy proves Con(W) by the theorem of Koellner and Woodin. That proof uses a finite part. Hence Con(W) cannot fail in M.

## Read

- RW file, sections 1, 3 and 4, line by line. Section 2 was read for the definitions and the two small examples only.
- Q file, sections 1, 3, 4 and 5, line by line. Its section 2 was read once and not refereed.
- The principle page [rw.md](../principles/rw.md) and the [overview](../results/rw/replay-windows/README.md), to compare the statements of the game. They agree with the RW file.
- Koellner and Woodin, *Large Cardinals from Determinacy*, section 7, printed pages 177 to 187, and the statement of Theorem 6.10.

## Checked

**The board (RW file, 3.1).** Each output bit at time t reads only the first t columns. Every output of the seed has second bit 1, so it is a clock start or a table start. Keeper cannot choose B at the seed: the row of round 1 has a 1 at every even position, and the intervals of rounds 2 and 3 are adjacent and nonempty, so together they contain an even position. With A chosen, Challenger writes y. The possible outputs are then exactly the words with 1 at all even positions.

**The run and the cut (3.2).** There are countably many obligations, one round serves one obligation, and k is nonstandard, so the fair run exists. Each finite stage is an element of M. The cut I contains k, has no last element, and lies below N. Live rows have unboundedly many 1s in I. Quiet rows have no 1 in I after their birth cut.

**Closure under exponentiation (3.3).** I checked all four combinations of the truth of "i is in I" and the bit written at position c+1. The output is eventually 1 on I when the bit is right, and eventually 0 on I when it is wrong. If Keeper chose B, the value i is fixed before the bit at c+1 is written, so one of two internal words defeats that choice. If Keeper chose A, one fixed strategy gives an internal set of indices below 2^c. If 2^c were outside I, this set would be exactly I. Then I would have a greatest element, which is false. The choice made outside M is only between two internal words, so the cut is never used inside M.

**Determinacy in the cut (3.4).** The addresses of prefixes of length n in I stay in I, and the matching slots increase with n. So unboundedly many flashes of the row mean unboundedly many 1s of the coded table. The backward induction over the tail moves is correct. Its claim is that, at every saved prefix, the remaining formula with the right polarity is true in (I, S). A Keeper move supplies a witness. At a Challenger move every member of S is tried at that same saved prefix, which is where the replay rule is needed. For fixed d the induction has standard length. The designated bit strategy restricts to a strategy in S, and it is tested against every opponent word in S.

**Formulas (3.5).** The value at length n becomes constant for each fixed tuple, because there are standardly many decodings and probes and all term values lie in I. So "unboundedly many 1s" means "the matrix is true", under any pattern of set quantifiers. Comprehension is not assumed at this point, so there is no circle.

**Comprehension, choice, induction (3.6, and Q file, section 4).** B cannot have a winning strategy, because its announcement does not depend on what A writes later. A winning strategy of A, run on all canonical questions, gives one set in S. Comprehension with set induction gives the induction instances.

**Transfer to PA (RW file, section 4).** The failure of Con(W) in M is witnessed by a number a. Choosing k above a puts a in I, also when a is nonstandard, and the remaining bounded test has the same value in I and in M. Only the inclusion from right to left in equation (3) is needed here. The upper bound of section 2 is not used.

**From RW to what is used.** I checked two routes. First, PA proves that RW implies each RW_d with d standard: take max(k, d) rounds, ignore extra word moves, and stop early. Every replay point of the smaller game still exists, and only the left end of an interval with no row to inspect changes. Second, the direct route with d = k also works. The address of a prefix has about (k+2)n bits, k is in I, and I is closed under exponentiation. The ignored moves do not change the output, so the induction runs only over the first standardly many moves.

**The quantifiers and base theories.** N is chosen after k and before the board, and the board is fixed before play, as in RW. The completeness and compactness theorems are used outside PA, to conclude that a proof in PA exists. This is legitimate.

**The Q file.** The four-round lemma is correct, including the first zero case, where two disjoint intervals would both have to contain i-1. The iteration bound follows. Its section 4 gives the same conclusion for the registration game Q and agrees with the RW file. The RW claim does not need the simulation between RW and Q.

**The cited theorem.** Looked up in the authors' PDF. Theorem 7.10 (printed page 186) reads: assume PA_2 and boldface Delta^1_2 determinacy; then for all reals x there is a model N with x in N that satisfies ZFC and "there is a Woodin cardinal". PA_2 is described on page 179 as second-order arithmetic without choice. The theory T of the RW file proves these hypotheses. The RW file is right that Theorems 7.5 and 7.11 would not be enough: they use lightface determinacy and state relative consistency with "On is Woodin".

**Small cases.** With a script of my own (about two seconds):

- causality of the board on 20,000 random inputs with N up to 40;
- the exact range of the seed for N from 3 to 10;
- the clock formula for c = 2 and 4, all i, both bits, against every finite cut position above the mark, for N = 20 and 40;
- the slot addresses and output bits on 3,000 random tables;
- the four-round lemma for cuts m = 1, 2, 3, over all response functions and all choices of four cuts.

No failure was found. These tests say nothing about nonstandard cuts.

## Not checked

- The proof of Theorem 7.10 and its formalization in second-order arithmetic. The printed proof is a few lines and refers to Theorem 6.10 and to earlier sections.
- The bound on memory states in section 3.1, beyond a plausibility reading. The claim does not use it.
- Section 2 and section 5 of the RW file, and the left-to-right inclusion in equation (3).
- The [audit](../results/rw/replay-windows/replay-windows-audit.md), the [one-game note](../results/rw/replay-windows/one-game-investigation.md) and the scripts of the source. The claim does not depend on them. I did not run the source's scripts.
- The Lean files. I read a part of the [ONE-WOODIN guide](../lean/replay-windows/ONE-WOODIN.md) after working through the proof. It did not change a finding. I did not compare the Lean statements with the prose.

## Findings

Errors: 0. Gaps: 0. Minor: 3.

1. Place: RW file, section 4, "The Woodin lower bound", second paragraph, "a fixed universal projective payoff with a real code parameter".
   Problem: minor. No single projective set is universal for all projective sets. What is needed is one payoff that is universal for the pointclass Sigma^1_2, with a real parameter. Its determinacy gives boldface Delta^1_2 determinacy.
   Repair: write "a fixed universal Sigma^1_2 payoff".
2. Place: RW file, section 4, same paragraph, "A coded model of W yields Con(W)".
   Problem: minor. The statement of Theorem 7.10 says only "a model N". The step needs N to be a countable set coded by a real, with every axiom of W true in the internal satisfaction relation, also axioms with nonstandard codes. A proper class would not do. The printed proof supports the needed reading, because it works in a level L_alpha[x] with alpha countable. The file says that it relies on "the theorem's internal model assertion", but not where the countability comes from.
   Repair: add one sentence that cites the proof of Theorem 7.10 for this.
3. Place: RW file, section 3.5, step 1, "This is a total surjection onto I because singleton words are available".
   Problem: minor. Singletons show that the map is onto. That it is total needs a least element for each nonempty set in S. This holds by minimizing inside M, as section 3.4 does for induction. The Q file, section 4, step 1 states it.
   Repair: add the reason given in the Q file.

## What the result depends on

- Koellner and Woodin, Theorem 7.10: published, taken on trust.
- No other result in this repository. The two files prove the remaining steps themselves.

Lean has a related theorem, `Replay.Refutation.Hilbert.W.lower`. The principle page lists it as Lean-checked, conditional on a coded form of the same theorem of Koellner and Woodin. I did not use it as evidence.

## Confidence

About 95 percent that the argument from RW to second-order arithmetic with projective determinacy is correct. About 92 percent for the whole claim. The difference is the trust in the formalization of Theorem 7.10. Both numbers are my own estimates.

These would change the verdict:

- a reason why the proof of Theorem 7.10 needs more than second-order arithmetic with full boldface projective determinacy and countable choice, or why its model is not coded by a real;
- a saved prefix in section 3.4 at which some member of S cannot be played;
- a reading of the game in which Keeper may change a designation or a bit strategy after it was made.

## Status

I changed no status, proof or principle page. By the rules, "holds as written" allows the status "checked by a second reader, assuming Theorem 7.10 of Koellner and Woodin". That step is left to the job that collects the reports. If the other report has a lower verdict, the lower one stands.
