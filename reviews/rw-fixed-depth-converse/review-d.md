# Report: the exact strength of Replay Windows at each fixed depth, and of the single statement

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/rw/replay-windows/rw-fixed-depth-converse.md](../../results/rw/replay-windows/rw-fixed-depth-converse.md) at commit f3f83c37e7f5. Not peer reviewed. This is an adversarial reading in limited time: its only aim was to break the claim.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that took no part in the note
other vendor: no. The reader is the same model as the writer and as the readers of reports a, b and c, so they may share blind spots
claim: (1) For each fixed m ≥ 1, PA proves that RW_{2m−1}, RW_{2m} and the 1-consistency of D_m are equivalent, where D_m is ACA₀ with determinacy of all bit games with Σ¹_{2m−1} payoff. (2) PA proves that RW is equivalent to the 1-consistency of second-order arithmetic with projective determinacy. (3) A transfer to ZFC with finite chains of mice, only as a conditional statement under the hypotheses (Strat), (Corr) and (Up).
verdict: holds as written

I read the whole note. Sections 1 to 4, which carry claims (1) and (2), were read line by line. Sections 5 and 6 were read more quickly, and the published theorems there were taken on trust.

**I could not break it.** I tried the order of choice of the depth and the nonstandard numbers, the mirror lemma at starts of opposite sides, the truth tables that skip words, hidden inductions for formulas of growing complexity, and the small cases of the explicit board. Each attempt failed, for the reasons below.

## Checked

**The weakest step: truth read off Keeper's sides (4.1 to 4.5).**

- *Order of choices.* First e and the proof π are fixed, then the bound D, then d = 2D, and only then the model with K and N. So d is a true natural number, and the run needs no induction of nonstandard length. The sentence R(d,K,N) has one fixed complexity with d as a numeral, so the finite parts of the theory of the model are true sentences of bounded complexity, as fact (F) needs.
- *Mirror lemma.* At an odd index the word is Keeper's at the start with side A and Challenger's at the start with side B. At an even index it is the other way round. So exactly one of the two can copy. Copying uses the same internal word, so the restrictions to I agree as well. The lemma needs one recorded continuation on Keeper's side, not a fixed reply. A Keeper who answers differently on later visits does no harm.
- *(V1), (V2).* I checked the four combinations of parity and side. On Keeper's side one word with the right value exists. On Challenger's side every word of the family occurs. Both directions follow. The prefix at the second start may come from an unrelated bit play, because its table ignores those tracks.
- *Skipping words.* If d − i ≥ 2δ and i′ ≤ i + 2, then d − i′ ≥ 2(δ − 1), and the part has depth at most δ − 1. A skipped word leaves the verdict unchanged, since "for some" and "for all" agree on a constant. Literals are fine at i = d.
- *A computed test.* A short script took 1,500 random formulas of depth at most 3 over a toy domain with two numbers and four words. It compared the alternating value of the table with the truth value, for several lengths of the tail. All 6,033 comparisons agreed. This tests the bookkeeping of types, parities and lengths only. It does not test limits along the cut.
- *Limits.* On a fixed tuple finitely many choices are decoded, one per word. Each is constant from some point of I on. A word with no 1 in I is read as 0 at all times in I, and that is also its value as a member of the family.

**The axioms (4.6).**

- *Comprehension.* B's bit n + 1 announces n, and A's bit n + 2 comes after it in the order of play. A change of A's word from that bit on cannot change the announcement. So B has no winning strategy, and A's answers form a set by bounded comprehension. The formula χ contains φ and its dual, and its depth is in the bound D.
- *Determinacy.* The table in which x and y are tracks and the table in which they are assigned sets have the same limit along each tuple. By 4.3 this is enough. The formulas that say "this strategy wins" are also in π, so D bounds them.
- *The numeral.* The induction on j ≤ e is arithmetical in the verdicts. Nothing circular arises, because D is chosen after e.
- *Soundness along π* is an arithmetical induction. Satisfaction is one set, arithmetical in the run.

**The explicit board (sections 3.1 to 3.4 of [replay-windows.md](../../results/rw/replay-windows/replay-windows.md)).** Two consecutive nonempty intervals always contain an even position, so the seed cannot have side B. In the clock instruction I checked both cases, i in I and i not in I, for both sides. A wrong side contradicts the inspections each time. The step to 2^c also works when 2^c is larger than N, since only the c-bit words are simulated. The slots for length n have exactly (d+2)n digits after the leading 1. All of this is uniform in d.

**From 1-consistency to RW and RW_d.**

- Badness is monotone in N, because a strategy for the smaller board can be padded. So compactness gives one Challenger move, or one board, that leaves the position bad.
- No induction for the invariant is hidden: a numeral k gives k copies of one step. With d = k the payoff is an instance of the scheme, and PA sees that the recipe gives a proof for each k.
- A quiet row of round j is first inspected after the cut of round j, and (H3) puts that cut beyond its last 1. A live row is first inspected in the next round. So there is no off-by-one error at the birth round.
- RW gives every RW_d: take K = max(k,d). Then N > K, and the first interval only loses points on the left, where no row is inspected.

**Lemma 1, Lemma 3 and strict increase.** I read equation (1) and the normal form lemma in [fewer-replay-points.md](../../results/rw/replay-windows/fewer-replay-points.md), and both hold in ACA₀. The case d = 2m rests on compactness of the last binary word, so there is no extra quantifier. In Lemma 3 each part of A's condition is Σ¹_{2m−1}, also at m = 1, and A answers before B's witness. The invariant at depth 2m is Σ¹_{2m+1}, which is the class that Lemma 3 gives for D_{m+1}.

**Theorem 7, as a conditional statement.** In (a) the union of the reals of the models P(a_j) is closed as claimed, and the induction on the complexity uses (Corr) only for parameters in one P(a_j). The strategy for a game with a parameter in C_j lies in C_{j+2}. In (b) the second clause of (Up) is what lets PA quantify over k.

Reports a, b and c were opened only after this view was formed. Their repairs are in the text, and I agree with them.

## Not checked

- The published theorems and lemmas of Müller, Schindler and Woodin. I did not open the paper, so Corollary 6 and the remarks in section 6 were checked only against the note's own quotations.
- Whether (Strat), (Corr) or (Up) is true for m ≥ 2. The note says that this is open.
- Textbook facts: the completeness theorem and fact (F) in ACA₀, partial cut elimination, conservativity of ACA₀ over PA, and universal formulas.
- A formal proof. The passage of the run on the board into ACA₀, with d as a variable, is a list of points in the note. I went through the points and found each one arithmetical in the run, but I did not write them out. If an error remains, this is where I would look first.
- The step at m = 1 from the theory of the sharp to a blueprint was read and not worked out.

## Findings

No gap and no needed repair. One remark on wording:

1. Place: section 4.6, last paragraph.
   Problem: the translation of π into a language without function symbols is not discussed. It uses that sums and products exist and are unique.
   Repair: none needed. These are finitely many arithmetical axioms, they hold in I because I is closed under both operations, and the translated proof is again finite, so D can be taken to bound it.

## What the result depends on

- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 1, 2 and 3.1 to 3.4: draft by its header, apart from two claims that are checked by a second reader. Read here for what the note uses. Equation (3), for Corollary 5(c): checked by a second reader.
- [rw-one-word-converse.md](../../results/rw/replay-windows/rw-one-word-converse.md), section 4 and fact (F): checked by a second reader, the same model.
- [fewer-replay-points.md](../../results/rw/replay-windows/fewer-replay-points.md), equation (1) and the normal form lemma: checked by a second reader, the same model.
- [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md), section 4, for arithmetical comprehension in the cut: checked by a second reader, the same model. Read here. It holds at every depth, because its table ignores the whole words.
- Corollary 6: the published theorem of Müller, Schindler and Woodin. Theorem 7: its three hypotheses.
