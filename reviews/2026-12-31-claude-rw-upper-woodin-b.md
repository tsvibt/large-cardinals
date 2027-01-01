# Report: Replay Windows from infinitely many Woodin cardinals (second referee)

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/rw/replay-windows/replay-windows.md`, `results/rw/replay-windows/numerical-finitization.md` and `lean/replay-windows/UPPER.md` at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh agent that took no part in the work and did not read the other referee's report
other vendor: yes
claim: ZFC with infinitely many Woodin cardinals proves RW
verdict: holds as written

## The claim as I understood it

Fix a number k of rounds. Claim: some N > k works for every board F of height N with k whole-word moves. "Works" means that Keeper can finish all k rounds of the finite contest. Keeper names a side and a public bit strategy for each start. Challenger may reopen any earlier play just before a whole-word move. One increasing sequence of cuts must then separate the live rows (a 1 in every later window) from the quiet rows (no 1 in any later window).

The order of quantifiers is "for all k, there is N, for all F". Keeper's strategy may depend on F. N may not. This is a statement about ordinary natural numbers, proved in set theory.

The proof has two parts.

1. With infinite words, projective determinacy gives Keeper a way to play that never fails.
2. If no N worked for some k, compactness would give one infinite board and one infinite play on it that is lost at every finite size. Part 1 contradicts that.

## What I read

- Read in full: `replay-windows.md` and `numerical-finitization.md`, with the line-by-line check limited to sections 1 and 2 of each and to the upper bound bullet in section 5 of the second. Also `UPPER.md`, and the page `principles/rw.md`.
- Read because the claim leans on it: the overview `results/rw/replay-windows/README.md`, and sections 2.1 to 2.4 of `replay-windows-audit.md`. Only the easy direction in 2.1 matters here.
- Lean sources read, not built: `Game.lean`, `Projection.lean`, `Limit.lean`, `Upper.lean`, `WoodinUpper.lean` and `AmbientUpper.lean` in `lean/replay-windows/Replay/`. Of `steel/ReplaySteel.lean` I read only the final theorems, and of `steel/README.md` only the first part.

## Checked

**The infinite game (replay-windows.md, section 2, first two paragraphs).**

- For a fixed board and start, "the output has unboundedly many 1s" is a countable intersection of open conditions on the inputs. Putting d real quantifiers in front gives a projective payoff with the board and the start as real parameters. Boldface projective determinacy applies, and the game is a plain bit game as required.
- The residual statement is kept in both polarities. If A was chosen, Keeper's moves are the existential ones in (1). If B was chosen, the negation begins with "for all", and B's moves z_2, z_4, ... become existential. So Keeper always has a good word, and every Challenger word keeps the statement true.
- A saved boundary can lie before a Keeper move or before a Challenger move. The residual statement holds at both, so reopening either kind is safe. Keeper need not repeat a later word.
- Cuts. The cut of round j lies past every 1 of every quiet row, including the row just born. So each later window misses that row. It also lies past a new 1 of each older live row. The row born in round j is not tested in round j. This matches the rule exactly. Nothing is tested in round 1.

**The passage to a finite bound (replay-windows.md, section 2, "Uniformity"; numerical-finitization.md, section 2).**

- Persistence in N. I wrote out the simulation that the text names. Take a position won at N and truncate everything from height N+1 to N. The truncated board is well defined because output bits depend only on input prefixes. Keeper pads strategies and words, and keeps the same cuts. Each Challenger move projects to a legal one, because the longer strategy extends the shorter one on the first N bit pairs. Outputs truncate to outputs, so new starts also match. The claim holds at partly finished rounds too.
- Bad positions before a Keeper move. A win at size N after an infinite choice gives, by truncation, a winning choice at size N before it. For a cut t, only sizes N of at least t count, and t is then a legal cut. Hence every infinite Keeper choice keeps a bad position bad.
- Bad positions before a Challenger move. At each N some finite move keeps the loss, and it extends to an infinite one. The sets of losing moves depend on finitely many bits and shrink as N grows. The space of moves is a finite menu times a space of binary sequences. So one move loses at every N. This is where compactness is used, and only Challenger's choices need it. Keeper's replies may be discontinuous without harm, as the text says.
- The first board. The same argument applied to boards gives one infinite board that is lost at every N. This makes N uniform in F.
- The end. The play has finitely many cuts. At any N past the last cut the finished play is a win, which contradicts badness. Nothing is exchanged silently here.

**From fixed d to d = k.** In ZFC, k is fixed first and then d = k is one natural number. Projective determinacy, as one sentence of set theory, covers all finite levels, so no scheme is involved. The remark that RW is equivalent to "for all d, RW_d" also holds. With K = max(k, d), a win with K rounds from cut K gives one with k rounds from cut k, because the first window tests nothing.

**From Q to RW.** The numerical note proves the version called Q, where Challenger brings a new table each round. I checked the easy direction in section 2.1 of the audit: submit the section of the board at each new start. It uses the same sizes. Lean has the same step as `RW_of_Q`. The first file proves RW directly and does not need it.

**The determinacy input.** Martin and Steel: n Woodin cardinals with a measurable cardinal above them give determinacy for boldface Pi-1-(n+1) sets. I confirmed this form from secondary sources ([arXiv 1906.11949](https://arxiv.org/pdf/1906.11949) and [a thesis on mice](https://dmg.tuwien.ac.at/sandramueller/documents/UhlenbrockThesis.pdf)). The abstract of [the Martin-Steel announcement](https://pmc.ncbi.nlm.nih.gov/articles/PMC282021/) does not state it. With infinitely many Woodins no extra measurable is needed: the (n+1)st Woodin has measurables below it and above the n-th. `UPPER.md` proves that remark with the set A = {b}. I checked the argument, and it is right.

**The Lean version (`UPPER.md`).**

- `Replay.RW`, `q` and `RWin` say what the page says, with bits counted from 0 and windows half open. `PD` is determinacy of bit games for the class built from cylinders by complement, countable union and projection, with arbitrary parameters. That is boldface projective determinacy.
- `RW_of_PD` has `PD` as its only hypothesis. A text search of the Lean folder found no `sorry` and no declared axiom.
- The Lean proof is a second, different proof of the finite bound. It takes limits along an ultrafilter on N and does not use persistence in N. I followed it by reading and found no flaw. It supports the paper argument independently of the compactness step above.
- The dummy-bit swap in `UPPER.md` is correct in both directions. It keeps the projective level at d, as needed for n Woodins plus a measurable at d = n+1.

## Small cases

I ran a small script of my own, which took under a second.

- Constant output rows: exact minimax agrees with the test stated in section 2 of `replay-windows.md` on all 5,380 cases with k from 1 to 4 and N up to 2k+3.
- Persistence in N: on 400 random boards whose output depends only on the start (k from 2 to 4, N up to 9), a win at N was never lost at a larger N. This class is small. It tests the feedback and the clock, not the bit strategies.
- The second small board in section 1 (k = 4, N = 8) is a loss for Keeper, as stated. From N = 9 to 12 the same rule is a win.
- By hand: the first small board and the examples in section 1 of `numerical-finitization.md` are right. So is the count of 583,680 winning policies in `UPPER.md` (524,288 for one side and 59,392 for the other).

## Not checked

- The proof of the Martin-Steel theorem. I took it on trust.
- The Lean builds. I did not run them, and no build result was available to me. "Lean-checked" stays as the source reports it.
- The Steel development: the upstream determinacy proof, and the files between it and `ReplaySteel.RW_of_infinitely_many_Woodins`.
- The details of the proof inside second-order arithmetic for each fixed d. I read that outline and saw no obstacle, but the ZFC claim does not need it. This verdict does not cover it.
- Sections 3 to 6 of `replay-windows.md` and sections 3, 4 and 6 of `numerical-finitization.md` (the lower bound, memory bounds and comparisons). I read them without refereeing them.

## Findings

No errors. No gaps. Four minor points. None is needed for the proof to hold.

1. Place: `replay-windows.md`, section 2, "Success persists as N increases. Simulate the smaller game"
   Problem (minor): everything after this sentence rests on it, and it gets one line. The reader must see that truncating the board is legitimate, that Challenger's projected moves stay compatible, and that new starts truncate to new starts.
   Repair: three sentences, as under "Persistence in N" above.
2. Place: `replay-windows.md`, section 2, "By Martin–Steel, a sequence of infinitely many Woodins suffices", and `numerical-finitization.md`, section 5, "Upper bound"
   Problem (minor): the theorem is not stated, and no theorem number is given. The usual statement also asks for a measurable cardinal above n Woodins. The text does not say where it comes from.
   Repair: state the level-by-level theorem, and add that a Woodin cardinal is a limit of measurable cardinals.
3. Place: `numerical-finitization.md`, section 2, "Claim"
   Problem (minor): the claim proved there is that second-order arithmetic with determinacy proves Q_d for each standard d. The single sentence in ZFC appears only as a bullet in section 5, and it is about Q. A reader who wants RW must also take the step from Q to RW from the audit.
   Repair: one sentence with both links.
4. Place: `lean/replay-windows/UPPER.md`, header and the paragraph "The open target is still"
   Problem (minor): the header says "Lean-checked" for the whole page. The Woodin results on this page (`W.upper`, `W.ambient_upper`) take the two representation theorems as hypotheses, as the page itself says. Only the step from `PD` is free of them. The page also predates the Steel package, which removes those hypotheses for the ordinary natural numbers. That ZFC with infinitely many Woodins derives RW as a formal theorem is still a paper claim.
   Repair: a dated pointer at the top to `steel/README.md`, and the status given per theorem.

## Verdict and confidence

**holds as written**

Confidence: about 97 percent that the argument is correct, given the Martin-Steel theorem. What would change it: a position where a win at N does not carry over to N+1, a reading of the rules in which Challenger has a move outside the finite menu, or a failed build of `Replay.RW_of_PD`.

This report changes no proof, no principle page and no status.

## What the result depends on

- The Martin-Steel theorem (published, not in this repository).
- For `replay-windows.md`, section 2: no other result in this repository.
- For the route through Q: section 2.1 of `results/rw/replay-windows/replay-windows-audit.md`, status draft. Only the easy direction is used.
