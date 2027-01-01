# Report: The exact strength of Replay Windows at each fixed depth, and of the single statement

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/rw/replay-windows/rw-fixed-depth-converse.md](../../results/rw/replay-windows/rw-fixed-depth-converse.md), read before its first commit (SHA-256 of the file begins 2318537af298), on top of commit 4bddb3eef0e9. Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), in a separate instance that took no part in the note (reader a)
other vendor: no. Writer and reader are the same model, so this is not an independent reading.
claim: For each fixed $m\ge1$, PA proves that $RW_{2m-1}$, $RW_{2m}$ and the 1-consistency of $D_m$ are equivalent. $D_{m+1}$ proves $RW_{2m}$. PA proves $RW\leftrightarrow\mathrm{1Con}(Z_2+\mathrm{PD})$. ZFC with the operation $M_{2m-2}^\#$ on all reals proves $RW_{2m}$. The transfer to ZFC with $k$ steps of this operation holds in one direction if (Strat) holds and in the other if (Up) holds.
verdict: holds as written

The verdict covers Lemma 1, Theorem 2, Lemma 3, the corollary on strict increase, Theorem 4, Corollaries 5 and 6, and Theorem 7 as a conditional statement. It does not say that (Strat) or (Up) is true. Theorems 2 and 4 rest on sections 3.1 to 3.4 of [replay-windows.md](../../results/rw/replay-windows/replay-windows.md) and on the standard facts listed under "Not checked".

## Checked

Every step of sections 1 to 6 was read. I looked most closely at the order of quantifiers, at what each base theory proves, and at where a number is a true natural number and where it is nonstandard.

- **Lemma 1.** The count is right for odd and for even $d$. At $m=1$ the outer prefix is empty. At even $d$ the last universal word is removed by compactness, which $\mathrm{ACA}_0$ proves.
- **Theorem 2, from 1-consistency.** $k$ is fixed outside $D_m$, so the $k$ steps are $k$ uses of one fixed proof and no induction for $H_d$ is hidden. Loss of a truncated position passes to smaller $N$, so the boards lost at every size form a tree. (H2) is kept at each of the four kinds of move (side A or B, Keeper or Challenger). (H3) gives every inspection, because a row is inspected only on intervals that begin at or after the cut of its own round. The sentence reached is $\Sigma^0_1$, so 1-consistency is enough.
- **Theorem 2, to 1-consistency.** $e$ is below $K$ and so in the cut. $\mathrm{ACA}_0$ in the cut is obtained from tables that ignore the whole words, before Lemma 1 is used there. So there is no circle. Only a finite list of sentences is checked in the structure, so fact (F) applies.
- **Lemma 3.** The payoff is a Boolean combination of $\Pi^1_{2m-2}$ conditions, so it is $\Sigma^1_{2m-1}$. A's answer comes before B's later bits. This is what makes a wrong answer 0 punishable.
- **Strict increase.** $H_{2m}$ is $\Sigma^1_{2m+1}$: a winning strategy for A against a $\Sigma^1_{2m-1}$ payoff costs one more universal quantifier, and the history one existential quantifier in front. This is exactly the class for which Lemma 3 gives comprehension in $D_{m+1}$. So induction on $j$ is available for variable $k$. Part (b) is then Gödel's theorem for $D_{m+1}$.
- **Theorem 4, upper half.** For a numeral $k$ everything is a formula of fixed length, and the map from $k$ to the proof is a plain recursion.
- **Theorem 4, lower half.** The order of choice is: the proof $\pi$, then $D$, then $d=2D$, then the model with $K$ nonstandard. So $d$ is a true natural number, and $RW$ gives $RW_d$ for it.
  - *Mirror lemma.* I tried to break it with starts of opposite sides and prefixes that differ. At each index exactly one of the two starts has a Challenger word. That start can copy the word that occurs at the other, by (Fair 2). This needs resumption at a recorded prefix, and nothing else. The claim is symmetric in the two starts, so one case is enough. At $i=d$ it is the fact that live rows are unbounded and quiet rows bounded.
  - *(V0) to (V2).* For each side the words that occur are either all words or at least one. Both give the stated equivalence. The mirror lemma is used at $i+1$ with a start that carries $Q_w$. That table is in $\mathcal S$.
  - *Truth definition.* $d-i'\ge2\delta(\varphi^w)$ holds in both cases. The choices coded by a word of $\mathcal S$ become constant at a time in $I$. This also covers a word whose first 1 lies above $I$: it is read as 0 at all times in $I$. The value does not depend on $i$, by one arithmetical induction on $\delta$.
  - *Axioms.* In the comprehension game the announcement $0^n1$ ends at position $n+1$, and A's next bit is the membership bit of $n+1$. So $\chi$ says what is wanted.
- **Corollary 5.** (a) and (b) are right. (c) uses only the inclusion from left to right in equation (3) of replay-windows.md.
- **Theorem 7(a).** "Arithmetical in $y$" is meant inside $\mathcal N$, so the formula may have nonstandard length. This does no harm: $P(a_j)$ is a model of ZFC with the same numbers as $\mathcal N$, so $C_j$ is closed under it. Step 2 uses (Corr) only up to $\Sigma^1_{n+1}$, and only for a real of the one structure $P(a_j)$. Step 3 takes $x=a_{j+1}$ and $y=a_{j+2}$, which is a legal pair. (Strat) and (Corr), if provable in ZFC, are provably so in PA.
- **Theorem 7(b).** This is two uses of 1-consistency. The second clause of (Up), that PA proves the statement for all $k$, is needed and is stated.

**Small computation.** The note has no script. I wrote a short one for 4.3 to 4.5 and did not keep it. It replaces $\mathcal S$ by the four words of length 2 and the numbers by 0 and 1. For 1500 random formulas of depth at most 2, and $d=4$ and $5$, the value read from the padded table was the truth value at every allowed $i$ (6144 cases, no failure). This tests the bookkeeping of writers and skipped words, not the limit argument.

**Outside text.** I opened the [HTML copy of arXiv 1902.05890](https://ar5iv.labs.arxiv.org/html/1902.05890) through a reading tool that returns paraphrases: Definitions 1.15 and 1.16, Lemmas 1.17 to 1.19, Theorem 2.1 and Corollary 2.2. By that account Lemma 1.18(1) asks only for a countable $\omega_1$-iterable $x$-premouse with $n$ Woodin cardinals that satisfies ZFC without Power Set, for even $n$. It speaks of $\Sigma^1_{n+1}$ formulas with real parameters in the premouse, and it does not assume that all reals have mice. Corollary 2.2 is boldface and holds for every $n\ge0$. Both are as the note uses them.

## Not checked

- The proofs in the outside text. Nor did I see its exact wording.
- Taken on trust, as in the source note: the completeness theorem and fact (F) in $\mathrm{ACA}_0$, conservativity of $\mathrm{ACA}_0$ over PA for arithmetical sentences, universal formulas, and the finite axiomatization of $D_m$.
- Sections 3.1 to 3.4 of replay-windows.md were read for what is used here, also with $d$ as a variable. I found no step that needs $d$ fixed, apart from the tail induction, which section 4 avoids. I did not write a formal proof.
- Whether (Strat) or (Up) holds, and whether the results are new.

## Findings

None of these is a gap in a proof. They are changes of wording that I suggest.

1. Place: section 4.6, last paragraph.
   Problem: the formula $\exists b\,D_0(\bar e,b)$ in the relational language has no numeral term, so $\bar e$ is described by a formula whose length grows with $e$. Agreement of $\mathrm{Sat}$ with truth is then not a matter of one fixed formula.
   Repair: say that the clauses give this by an arithmetical induction on the length of the description of $\bar e$. Another way is to keep $e$ as a free number variable and assign it the value $e$.
2. Place: section 3, last sentence ("equivalent and stronger, and so on").
   Problem: that the next pair is strictly stronger needs the consistency of $D_{m+1}$, as in (b). The sentence omits it.
   Repair: add "if the theories $D_m$ are consistent", as in the opening summary.
3. Place: section 5, credits.
   Problem: the sentence credits the direction from mice to determinacy to Neeman for all even $n$. The paper credits the case $n=0$ to Martin, with Harrington for the converse.
   Repair: write "even $n\ge2$" and name Martin and Harrington for $n=0$.
4. Place: section 6, "For $m=1$, (Strat) is Theorem 1 of the source note".
   Problem: that theorem speaks of a well-founded blueprint. Here $y$ is the theory of $M_0^\#(x)$. One more step is needed.
   Repair: say that a blueprint is arithmetical in $y$. The type of the first indiscernibles is read off from the top measure and its finite powers, which are definable over the structure.
5. Place: section 4.4 and the determinacy item of 4.6.
   Problem: $P(x,y,\cdot)$ reads only the first $t$ bits of $x,y$ at time $t$, while $Q_{\varphi,(x,y,s),0}$ has them as assigned sets. These are different tables.
   Repair: one clause. They have the same $\mathrm{Inf}$ along every tuple, and $V_0$ depends only on that, by 4.3.

## What the result depends on

- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 1, 2 and 3.1 to 3.4: draft. Its equation (3), used for Corollary 5(c) only: checked by a second reader.
- [rw-one-word-converse.md](../../results/rw/replay-windows/rw-one-word-converse.md), section 4 and fact (F): checked by a second reader, the same model.
- [fewer-replay-points.md](../../results/rw/replay-windows/fewer-replay-points.md), equation (1) and the normal form lemma in section 5. I read both here and they hold.
- [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md), section 4, for $\mathrm{ACA}_0$ in the cut. I read this part here and it holds.
- Theorem 7: the unproved hypotheses (Strat) for (a) and (Up) for (b), both open here, and for (a) also Lemma 1.18(1) of Müller, Schindler and Woodin. Corollary 6: their Corollary 2.2.
