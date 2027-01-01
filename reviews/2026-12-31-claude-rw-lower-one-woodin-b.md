# Report: RW implies the consistency of ZFC with one Woodin cardinal

Written by Claude (claude-fable-5-2) on 2026-12-31 from `results/rw/replay-windows/replay-windows.md` and `results/rw/replay-windows/numerical-finitization.md` at commit 281dfd22b6dc. Not peer reviewed.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-fable-5-2)
other vendor: yes
claim: Peano arithmetic (PA) together with the sentence RW proves Con(W), where W is ZFC with the axiom "there is a Woodin cardinal" and Con(W) says that W derives no contradiction. The file states it in [replay-windows.md, section 4](../results/rw/replay-windows/replay-windows.md#4-consequences-over-pa), as "In particular PA + RW proves Con(W)".
verdict: holds with repairs named

Reviewer: Claude (claude-fable-5-2), an AI system. Not peer review by a person.

A second report on the same claim exists. I did not read it, and I did not talk to its reader. I took no part in writing the result.

## The claim as I understood it

RW is the sentence "for every $k\ge1$ there is $N>k$ such that Keeper wins the $k$-round contest with $k$ whole-word moves on every board of size $N$". The test for fixed $k$ and $N$ is a finite search, so RW has the form "for all, there exists" over a decidable test. $RW_d$ is the same sentence with the number of whole-word moves fixed at $d$.

The proof does not derive Con(W) inside PA step by step. It shows that no model of PA satisfies RW and the negation of Con(W). By the completeness theorem this gives a derivation in PA. The route:

1. Take a countable model $M$ of PA with RW in which some number $a$ codes a derivation of a contradiction from W. Take a number $k>a$ of $M$ that is larger than every ordinary natural number. Take $N$ and a winning strategy for Keeper from RW inside $M$, on one explicit board.
2. From outside $M$, play against that strategy for one round per ordinary natural number, so that every possible challenge is made at some time. The cuts $t_j$ that Keeper chooses define an initial part $I$ of $M$. Let $\mathcal S$ be the subsets of $I$ cut out by words of $M$.
3. Show that $I$ is closed under $c\mapsto 2^c$, and that in the two-sorted structure $(I,\mathcal S)$ every bit game whose winning condition is "the output row has a 1 beyond every bound", behind a fixed number of alternating set quantifiers, is won by the side that Keeper named.
4. From these games get, for any finite list of axioms of $T$, that $(I,\mathcal S)$ satisfies them. $T$ is full second-order arithmetic with the scheme saying that every bit game defined by a formula, with parameters, is determined.
5. A published theorem of Koellner and Woodin gives, inside $T$, a coded model of W. So $T$ proves Con(W), using finitely many axioms. Then $(I,\mathcal S)$ satisfies Con(W). But $a\in I$ and the check that $a$ is a derivation is a bounded computation, so $(I,\mathcal S)$ also sees the contradiction. This ends the proof.

## Checked

I read all of these, step by step.

- `replay-windows.md`: the opening, section 1 (the contest, and the padding argument that PA proves RW implies $RW_d$ for each $d$), section 3 (3.1 to 3.6), and section 4 up to and including the paragraph that ends with the claim.
- `numerical-finitization.md`: sections 1, 3, 4 and 5. It proves the parallel statement for the registration game Q. The claim about RW does not need it. See "Not checked" for the link between the two.
- `results/rw/replay-windows/README.md`, `principles/rw.md` and `lean/replay-windows/ONE-WOODIN.md`, for the statement and for the exact outside input that the Lean files assume.

What I found to follow as written, with the reason I accept it:

- **The board of 3.1 is causal, and the seed must get side A.** A row from the seed has a 1 at every even position. Two successive nonempty windows cover two neighbouring positions, so a quiet label fails by round 3. With side A, the opponent writes $y$, and the output is $y$ on odd positions and 1 on even positions. So every word of $M$ with 1s on the even positions becomes a start.
- **The initial part $I$ (3.2).** After finitely many rounds the history is an element of $M$, and $M$ holds that Keeper still wins. So the play can go on for all ordinary rounds. $I$ contains $k$, has no largest element, and lies below $N$. A live row has a 1 in every later window, so its 1s are unbounded in $I$. A quiet row has no 1 in $I$ above the cut of its birth round.
- **Closure under $2^c$ (3.3).** I checked both cases of the four-way table for the bit $[x_{c+1}=[i\le t]]$. With side B, one of the two opponent words that differ only at position $c+1$ gives a row that is 1 on a final part of $I$. With side A, the answer bit must equal "$i\in I$" for every $i<2^c$ of $M$. If $2^c\notin I$, the set of $i$ answered with 1 is a bounded set of $M$ without a largest element. PA forbids that. The start exists for every even $c$ of $M$, so the schedule does not need to know $I$ in advance.
- **The games in $(I,\mathcal S)$ (3.4).** The restricted strategy is a set in $\mathcal S$ because the address of a history of length $n\in I$ is below a fixed exponential of $n$. For each length there is exactly one matching slot, at a position between $2^{(d+2)n}$ and $2^{(d+2)n+1}$, so "unbounded 1s of the row in $I$" is the same as "unbounded 1s of the coded table along the play". The backward induction over the whole-word moves is sound. At Keeper's move the word that was really played is the witness. At Challenger's move every set in $\mathcal S$ has some representative in $M$, and the schedule resumes that very saved play with it. Different representatives of one set may get different answers. That does no harm, because only the existence of an answer is needed.
- **Arbitrary formulas, comprehension, choice, induction (3.5, 3.6).** Replacing number quantifiers by set quantifiers (a set stands for its least element) is sound in $(I,\mathcal S)$, since singletons are in $\mathcal S$. The quantifier-free core, computed on prefixes of length $n$, is constant from some $n\in I$ on and equal to its truth value. So it is true exactly when the table shows 1 unboundedly often. The game for choice is defined by a formula, so it is determined by the step before. Side B cannot win it, by the argument given. The winning strategy of A then yields the choice set by a bounded computation. Comprehension is the special case stated. Induction for all formulas follows from comprehension and induction for sets. No step uses comprehension before it is obtained.
- **From fixed $d$ to RW.** Two routes are given and both hold. Section 1: padding with unused moves and running $\max(k,d)$ rounds shows in PA that RW implies each $RW_d$. The first window tests no row, so the changed starting cut does no harm. Section 4, paragraph "A single numerical version": with $d=k$ the tables ignore all but the first $e+2$ tracks, the addresses stay in $I$ because $k\in I$, and the backward induction runs over $e$ moves only.
- **The transfer (section 4).** The witness $a$ and the computation that checks it lie in $I$. The derivation of Con(W) in $T$ is one finite derivation, so a finite list of axioms and one standard $d$ are enough. No step assumes that PA proves compactness or that $M$ is standard.

## Not checked

- `replay-windows.md` section 2 (the upper bound), the second and third subsections of section 4 apart from what is named above, section 5 (memory bounds) and section 6. The direction "every such theorem of PA with the scheme is a theorem of $T$" in equation (3) rests on section 2 and is not needed for the claim.
- `numerical-finitization.md` section 2 (the upper bound for Q).
- `replay-windows-audit.md`, section 2: the equivalence of RW and Q inside PA. The result for Q in `numerical-finitization.md` reaches RW only through it. I relied on none of it, because `replay-windows.md` argues for RW directly.
- No Lean file was read and no build was seen. The repository's own check scripts were not run. `lean-handoff.md` and `research-status.md` were not read.
- The proof of Koellner and Woodin's Theorem 7.10 and the Theorem 6.10 it uses. I looked up the statement only (next section).
- That the ordinary formal sentence for "there is a Woodin cardinal" is the one Koellner and Woodin mean. I took this on trust. The Lean files use a different sentence, with embeddings of rank segments, and the repository calls the comparison a sketch.

## What I verified independently

- **The cited theorem.** I read the printed pages 178 to 187 of Koellner and Woodin, *Large Cardinals from Determinacy*, at the address the draft cites. Theorem 7.10 on page 186 reads: assume $\mathrm{PA}_2$ with boldface $\boldsymbol\Delta^1_2$ determinacy; then for all reals $x$ there is a model $N$ with $x\in N$ that satisfies ZFC and "there is a Woodin cardinal". Page 179 says that $\mathrm{PA}_2$ is the standard axiom system of second-order arithmetic without the axiom of choice. The draft reports all of this correctly. It is also right that Theorems 7.5 and 7.11 are different: they assume the lightface hypothesis and conclude only that ZFC with "the class of ordinals is Woodin" is consistent. The printed proof of 7.10 has four sentences. It gets a countable level $L_\alpha[x_0]$ that satisfies ZFC from the sharps of reals, and then refers to Theorem 6.10.
- **The board of 3.1**, with a script of my own (not added to the repository; it runs in under a second). On 20,000 random inputs with $N\le40$ and up to three whole-word tracks, equal prefixes gave equal output prefixes. On 5,000 inputs the seed returned $y$ on odd and 1 on even positions. On 5,000 inputs the clock branch returned exactly formula (2) from the mark on and zeros before it. On 3,000 inputs the table branch had exactly one matching slot for each length, inside the stated bounds, and showed the payload bit there and zero elsewhere.
- **The four-round lemma** of `numerical-finitization.md` section 3, by exhaustive search for $m=1,2,3$. Side B fails by round 3 for every $i$. Each of the 3, 15 and 255 answer functions that are not constantly 1 is beaten by the challenge the lemma names. With the constant answer 1 and $i=2^m-1$, the second cut is at least $2^m-1$. The count of rounds behind the growth formula is right for $2\le k<40$.
- By hand: the second small board of section 1 ($k=4$, $N=8$, $d=0$) defeats Keeper as stated. The padding argument of section 1 is correct in the direction that the claim uses.

## Findings

Grades: **error** means the step is false. **Gap** means the step is not justified as written. **Minor** means wording, or a slip that is easy to fix. I found no error, one gap and five minor points.

1. Place: `replay-windows.md`, section 4, "The Woodin lower bound", second paragraph ("A coded model of W yields Con(W) ... I am relying on that published theorem, including its formalization"). The same step is in `numerical-finitization.md`, section 5, "Lower bound".
   Grade: gap. The draft itself says that it relies on this.
   Problem: the proof needs one sentence of second-order arithmetic, derivable in $T$, that says: there is a set coding a structure, together with a satisfaction relation for it that obeys the truth clauses at every formula code, in which every axiom code of W holds. "Every code" matters. The model $M$ may hold a derivation $a$ that uses axioms of W with codes larger than every ordinary number, and $(I,\mathcal S)$ must reject that derivation too. The printed theorem says "there is a model $N$ that satisfies ZFC and there is a Woodin cardinal", with a proof of four sentences. It does not say how "satisfies ZFC" is written inside $\mathrm{PA}_2$. If it held only axiom by axiom, the argument would give PA with RW proves Con($W_0$) for each finite part $W_0$ of W, and not Con(W). I think the strong reading is the intended one and is true: the model is a definable part of a countable set $L_\alpha[x_0]$, and the usual proofs are uniform in the formula. But this is written down neither in the paper nor in this repository. The Lean files take exactly this sentence as a hypothesis (`KW`), and the [Lean guide](../lean/replay-windows/ONE-WOODIN.md#what-remains) lists it as remaining.
   Repair: state the coded sentence, for a fixed formal sentence saying "there is a Woodin cardinal". Then derive it in $T$ from the proof of Theorem 7.10, or cite a source that does. Three parts need a uniform argument over all formula codes: that $L_\alpha[x_0]$ satisfies every axiom of ZFC, that the ordinal definable part of it does, and that Theorem 6.10, a single finite derivation, applies inside that set by soundness.

2. Place: `replay-windows.md`, section 3.2, first paragraph ("Take an internal winning Keeper strategy").
   Grade: minor.
   Problem: $R$ is defined by a finite minimax search. The text uses a strategy object inside $M$.
   Repair: either say that PA proves the search succeeds exactly when a strategy code exists, or use only the two facts that a winning position with Keeper to move has a winning move, and that every move of Challenger from a winning position leads to a winning position.

3. Place: `replay-windows.md`, section 3.2, second paragraph, with section 3.3, first sentence, and section 3.4, third paragraph.
   Grade: minor.
   Problem: the list of tasks for the schedule names opponent words and saved boundaries. Sections 3.3 and 3.4 also need the starts: the clock start for every even $c$ and the start for every coded table. These do come from the first task applied to the seed, whose opponent writes $y$. The text leaves this to the reader. It also does not say that $c$ and the tables run over all elements of $M$, although $I$ and $\mathcal S$ are known only after the run.
   Repair: one sentence in 3.2.

4. Place: `replay-windows.md`, section 4, first paragraph, and section 3.4.
   Grade: minor.
   Problem: the paper text does not fix the language of $T$ or the exact form of the determinacy axiom (who moves first; whether the axiom speaks of all opposing plays or all opposing strategies; how the play of a strategy against a word is defined). The argument works for the usual choices.
   Repair: state one form, or point to the one in the Lean files.

5. Place: `replay-windows.md`, section 4, paragraph "A single numerical version even on the explicit operation".
   Grade: minor.
   Problem: eight sentences redo section 3 for a number of whole-word moves that is larger than every ordinary number. Two points are left out. The fill-in words of Challenger in one round must follow one rule that $M$ can state, so that the finished round is an element of $M$. And the points of resumption are at ordinary positions among the first $e$ moves.
   Repair: add the two points. Or take the shorter route, which is already in the file: section 1 shows in PA that RW implies $RW_{d_0}$, and the boxed result for $RW_{d_0}$ then gives the claim.

6. Place: `replay-windows.md`, section 4, first paragraph (bit games and integer games) and second paragraph of "The Woodin lower bound" (soundness).
   Grade: minor.
   Problem: both are sketches of standard facts. They are applied in structures whose numbers go beyond the ordinary ones. There the recursion that builds the satisfaction relation runs over all formula codes. It needs induction for a statement with a set quantifier, which $T$ has.
   Repair: one sentence each.

## Verdict, and how sure I am

**holds with repairs named.** The part of the argument that is written in this repository holds as far as I can see: I found no false step and no step that I could not justify from what is written. The one gap is the form in which the published theorem is used. The repair is named in finding 1.

My confidence, as plain numbers: about 85 to 90 percent that the argument in the repository (steps 1 to 4 above and the transfer) has no real gap that I missed; about 90 percent that Theorem 7.10 holds in the coded form that step 5 needs; about 80 percent that the claim as a whole is a theorem.

What would raise this: a written derivation of the coded sentence in $T$, or a Lean proof of the hypothesis `KW`; a reading of section 3 by a person who works in models of arithmetic. What would lower it to "gap": a reason why Theorem 7.10 gives its model only axiom by axiom. What would make it "wrong": a failure of the closure of $I$ under $2^c$, or of the claim that every set in $\mathcal S$ is tried at every saved boundary. I looked for both and did not find one.

## What the result depends on

- Koellner and Woodin, *Large Cardinals from Determinacy*, Theorem 7.10: published; statement looked up and found to match; proof taken on trust; the coded form is finding 1.
- [replay-windows.md](../results/rw/replay-windows/replay-windows.md), sections 1, 3 and 4: draft. This is the argument read here.
- Not a dependency of the claim for RW: [numerical-finitization.md](../results/rw/replay-windows/numerical-finitization.md) (draft; the same proof for Q), and the equivalence of RW and Q inside PA in [the audit, section 2](../results/rw/replay-windows/replay-windows-audit.md#2-a-finite-test-of-what-the-feedback-rule-buys) (draft; not read).
