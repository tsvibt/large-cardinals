# Report: Replay windows, all fixed depths together and projective determinacy

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/rw/replay-windows/replay-windows.md`, `numerical-finitization.md` and `replay-windows-audit.md` in the same folder, at commit f06dc310cabe. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), report b; the reader had not seen this argument before and did not read the other report
other vendor: yes
claim: PA with the scheme {RW_d : d a standard number} proves the same Pi^0_2 sentences as T, where T is full second-order arithmetic with the boldface projective determinacy scheme
verdict: holds as written

Second verdict, for the draft sandwich in the audit, sections 6.1 to 6.3 (the one-game version S): **holds as written**, with three minor remarks.

Errors: 0. Gaps: 0. Minor: 3, all in the audit's section 6.

## The claim as I understood it

Fix a standard number d. RW_d says: for every k there is N > k such that Keeper wins the k-round contest on every causal board of word length N with d whole-word moves. T is two-sorted arithmetic with full comprehension and induction, and with one determinacy axiom for each formula that defines a bit game. Number and set parameters are allowed. A Pi^0_2 sentence is "for all a there is b with D(a,b)", where D has only bounded quantifiers.

The claim is an equality of two sets of theorems. It has two halves.

1. For each standard d separately, T proves RW_d.
2. If T proves a Pi^0_2 sentence, then PA with finitely many of the RW_d proves it.

Nothing is said about an upper bound in T for the single sentence RW. The depth d depends on the finite part of T that is used, and no value is given. The proof of half 2 is an argument about models, outside PA, and it ends with the completeness theorem.

The sandwich concerns S_d, where Keeper chooses one side and one bit strategy for the whole contest. Let L be the weak theory in the audit, section 6.3: parameter-free full comprehension, bounded comprehension with set parameters, set induction, and determinacy of bit games without set parameters. The sandwich says: the Pi^0_2 theorems of L are among those of PA with all S_d, and these are among those of second-order arithmetic with lightface projective determinacy.

## Checked

Everything below was read line by line and rebuilt by hand.

**T proves RW_d** (first file, section 2; second file, section 2).

- Order of quantifiers: d is fixed outside the theory. There are then d+1 residual formulas for each side, so the invariant is one formula and induction on rounds is available. This covers nonstandard k. No truth predicate and no choice of a strategy for every real is used: each step needs one existing object.
- Success at N gives success at N+1, by playing the truncated contest and keeping the cuts. So the failure sets are nested. They are nonempty at each admissible N, and clopen, because a finite bit strategy and a finite board only use the first N levels.
- Every infinite Keeper move from a bad position stays bad. Some Challenger move stays bad, by compactness. The public play is given by the free opponent word, so it is a point of a compact space.
- The residual formula stays true at every saved boundary, before Keeper's words and before Challenger's words. I checked both sides and d = 0.
- The cut passes all 1s of every quiet row, the newborn row included, and a new 1 of every older live row. This matches the rule that a row is not inspected in its birth round.

**The board and its cut** (first file, sections 3.1 to 3.3).

- The board is causal. Seed side B is impossible once there are three rounds. Every internal word with 1s at all even positions is an output of the seed.
- The cut I contains k, has no last element and lies below N. A live row has unboundedly many 1s on I. A quiet row has none past its birth cut.
- The clock argument uses only closure of I under successor. The choice of the bit by whether i lies in I is made outside the model, between two internal words, so it is legitimate. The final contradiction is the correct one: an internal bounded nonempty set has a last element, and I has none.

**Games on the cut** (first file, section 3.4; second file, section 4).

- Addresses of finite histories are exponentially bounded, so strategies and tables restrict to I. There is one matching slot for each length, and its position lies in I exactly when the length does.
- The backward induction runs over the actual saved occurrences. Keeper's witness is the word really played at that occurrence. Every set of the cut model has an internal representative that was tried there. The truth of the residual formula depends only on restrictions to I, so the choice of representative does not matter.
- One run handles all tables coded in the cut model at once. This is what gives arbitrary set parameters.

**Formulas, comprehension, choice** (first file, sections 3.5 and 3.6).

- The replacement of number quantifiers by set quantifiers is a surjection onto I. The finite approximation stabilizes for each fixed tuple, because there are standardly many decodings and all term values lie in I.
- The steps are in the right order. Determinacy for the listed payoffs comes first and uses no comprehension. Comprehension and choice come from it.
- In the announcement game, causality keeps the announcement when the witness is added after it. Stalling loses for B.

**The transfer** (first file, section 4; second file, section 4). The possibly nonstandard witness a is kept because k > a. The bounded test is absolute between I and the model. The model of PA with the whole scheme is fixed first, and d is chosen afterwards for each finite part of T. A proof in T uses one finite part, so this suffices.

**The form with registrations** (second file, section 3). I checked the four-round lemma, including the first wrong answer at 0, the two-row conflict at i-1 and i, and the growth formula for k = 2 and 3. I also checked the restricted form U_d and the diagonal restricted form in section 4 of the first file. In the latter, the first e saved boundaries are enough, and slot addresses for arity k+2 stay in I.

**The sandwich** (audit, sections 6.1 to 6.3).

- Upper half: with the least failing k, the leftmost infinite path through the tree of losing boards is arithmetically definable without parameters. Substituting its definition gives a lightface payoff.
- Lower half: I checked all cases of the three-branch board, for both sides, including an opponent who never finishes the question. Only successor closure is used before exponential closure is obtained.
- The combined payoff H equals the payoff of the first undetermined listed game. So determinacy of H gives determinacy of every game on the list, in the same model.
- For a family indexed by numbers, the comprehension game and set induction give a least failure, and the second game excludes it.

**Scripts of my own** (about one second in total). They tested causality of the board on 6,000 random pairs; the range of the seed for N from 3 to 11; slots and payload bits on 1,500 random plays; the restriction "all answers must be 1" in the four-round lemma for m = 1, 2, 3 (2,420 combinations of answer table and N); and 124 cases of the clock branches in section 6.2. No failure was found. These tests do not touch the arguments about cuts.

**A consistency test of the sandwich.** The repository has a ZFC proof of S. The sandwich then says that ZFC proves every Pi^0_2 theorem of L, although L contains a form of projective determinacy. I looked for a contradiction there and found the opposite. By Borel Turing determinacy, for all r in some cone, the theory of the reals arithmetical in r, as a second-order structure, is constant. Parameter-free comprehension then holds in it. The auxiliary game of `one-game-investigation.md`, section 2, gives its parameter-free determinacy. So ZFC proves that L has a model, as the sandwich requires. This is my own sketch, not part of the text under review.

## Not checked

- The Koellner–Woodin theorem and the paragraphs that derive Con(ZFC with one Woodin cardinal). They are a further consequence, not part of this claim. I did not look the theorem up.
- Martin–Steel and the upper bounds in ZFC. They are not needed here: T has determinacy as axioms.
- The width results in the first file, section 5, and the remarks on other rules in section 2.
- The audit outside sections 6.1 to 6.3, beyond what those sections cite. I read all of it, but give no verdict on it. In particular the simulation in its section 2 is not needed: the first file proves the claim for RW_d directly.
- The repository's own check scripts were not run. The Lean files were not read, and nothing here relies on them.
- I read `one-game-investigation.md` only for the consistency test.
- No web search was made. The standard facts used are completeness, compactness, downward Löwenheim–Skolem, weak König's lemma, and overspill-type arguments in PA. In the consistency test I also used Borel determinacy. All were taken from memory.
- From the principle page I knew that other reports exist on neighbouring claims, and its short notes on their verdicts. I opened none of those reports.

## Findings

1. Place: audit, section 6.1, last paragraph ("the compactness argument of §3.2").
   Problem: minor. Section 3.2 is written for a different contest, with newly registered question trees. For S the reader must redo it with one opening Keeper move and no registrations.
   Repair: point to section 2 of `numerical-finitization.md`, and say that the opening choice of side and strategy is a Keeper move, so it keeps the position bad.
2. Place: audit, section 6.2, "The small cases are automatic."
   Problem: minor. The reason is not given. The inequality 2^c > 2b+3 with c = floor((b-3)/2) fails for some b up to 12 and holds from b = 13 on.
   Repair: add that I contains every standard number, because it contains the nonstandard k.
3. Place: audit, section 6.3, first bullet, "Numeric parameters can be folded into the input by pairing."
   Problem: minor. The game then gives one set of pairs. The set for a fixed parameter is a slice of it.
   Repair: say that the slice exists by bounded comprehension with set parameters, which L has.

## What the result depends on

The main claim depends on no other result in this repository. The argument for RW_d is complete in the first file, sections 2 to 4. The second file proves the same theorem for the registration form Q_d, also without the simulation.

The sandwich depends on the audit, section 3.2, for the restriction to the cut and the finite approximations (draft; I checked the steps that are used, and the same steps appear in the first two files).

## Confidence and what would change it

About 95 percent for the main claim, and about 92 percent for the sandwich. Two things would change my mind. One is a position in the finite contest where truncation to a smaller N breaks a saved replay. The other is a listed payoff whose finite approximation fails to stabilize for some tuple in the cut model. I looked for both and found neither.

I changed no proof, no principle page and no status.
