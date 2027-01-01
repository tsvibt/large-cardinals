# Replay Windows without resumption at three whole words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from the files linked below. Revised the same day by a separate instance of the same model, to answer one report ([section 6](#6-changes-after-review)). Not peer reviewed.

Status:

- The question whether PA proves $RW^0_3\to RW_3$: **open**. This note does not settle it.
- Theorems 1 and 2, Corollary 3 and Proposition 4: **checked by a second reader** (report b, on the present text). Corollary 3 assumes the theorems of one-whole-word.md named below, which are themselves checked by a second reader.
- Section 4: the two arguments with repeated words and the two conditions for an answer are **checked by a second reader** (report b). The rest of that section explains what was tried and proves nothing.

Reports: [report a](../../../reviews/rw-no-resumption-depth-three/review-a.md) on the first text, [report b](../../../reviews/rw-no-resumption-depth-three/review-b.md) on the present text, and a [summary](../../../reviews/rw-no-resumption-depth-three/summary.md). Both readers are Claude (claude-opus-5-6), the same model as the writer, so they are not independent. Nobody from the other vendor has read the note.

Depends on:

- [Replay Windows with fewer replay points](fewer-replay-points.md): the rules $R,R^c,R^0$ of section 1, and Theorem 1 with its registration form and Corollary 4 (checked by a second reader).
- [The audit, section 2](replay-windows-audit.md#2-a-finite-test-of-what-the-feedback-rule-buys): the registration contest $Q_d$ and $\mathrm{PA}\vdash Q_d\leftrightarrow RW_d$ (checked by a second reader). Proposition 4 goes through its construction again.
- [Replay Windows with one whole-word move](one-whole-word.md), Theorems 2 and 3(a) (checked by a second reader): only for Corollary 3.

## 0. What is known and what is shown

$RW_3$ is Replay Windows with three whole words $z_1,z_2,z_3$. Side A writes $z_1,z_3$ and side B writes $z_2$. In $RW^0_3$ every play is fresh: no earlier play may be resumed. PA proves $RW_3\to RW^0_3$. The question is the converse.

- **Theorem 1 (PA).** $RW_3$ is equivalent to a contest without resumption (the registration form, where the Challenger supplies a new table in each round) in which Keeper must obey one more rule: a table that only asks for the rest of a possible play on an earlier table gets the same side as that table. So all that resumption adds at depth three is this consistency of sides.
- **Theorem 2 (ZFC).** With infinite words and infinitely many rounds, resumption makes no difference, for any number of whole words. Both forms are equivalent to determinacy of the same games. This suggests, but does not prove, that a separation of $RW^0_3$ from $RW_3$ would have to use the finite bound. No link between the infinite games and the finite sentences is shown here.
- **Corollary 3.** PA does not prove $RW^0_3$, if PA is consistent. So there is no proof of the form without resumption in first-order arithmetic.
- **Proposition 4 (PA).** $RW^0_d$ is equivalent to its registration form $Q^0_d$, for each $d$. So the question is exactly whether the additional rule in Theorem 1 costs Keeper anything.

## 1. Resumption is the same as consistent sides

Work with the registration contest. In each round the Challenger registers a causal table $P(x,y,z_1,z_2,z_3)$, and Keeper fixes a side and a bit strategy for it. Then one play on a registered table is completed, and Keeper chooses the cut. Write $Q(3,k,N)$ when Keeper wins with the resumption rule $R$, and $Q^0(3,k,N)$ when Keeper wins with fresh plays only. By Theorem 1 of the source note, in its registration form, $R$ may be replaced by $R^c$. For $d=3$ rule $R^c$ has only two kinds of resumption: before $z_2$ when the side is A, and before $z_3$ when the side is B.

**Tail tables.** Let $P$ be a registered table, and let $(x,y)$ be a bit play that agrees with Keeper's fixed strategy for it.

- If the side of $P$ is A, the tail table is $T(x',y',z_1',z_2',z_3')=P(x,y,\,x',\,z_2',\,z_3')$. Side A gives the old $z_1$ in the bit part.
- If the side of $P$ is B, and $z_1$ is any word, the tail table is $T(x',y',z_1',z_2',z_3')=P(x,y,z_1,\,y',\,z_3')$. Side B gives the old $z_2$ in the bit part.

The words $x,y$ (and $z_1$ in the second case) are constants of $T$. So $T$ is causal.

**The coherent contest** $Q^{\mathrm{coh}}(3,k,N)$. All plays are fresh. In the registration step the Challenger either registers any table, called ordinary, or names an ordinary table $P$ registered earlier with data as above and registers its tail table $T$. In the second case Keeper must give $T$ the same side as $P$. The bit strategy for $T$ is free. All else is as in $Q^0$. Put $Q^{\mathrm{coh}}_3:\ \forall k\ge1\,\exists N>k\ Q^{\mathrm{coh}}(3,k,N)$.

**Theorem 1.** PA proves, for all $k\ge1$ and $N>2k$:

1. $Q^{\mathrm{coh}}(3,2k,N)\to Q(3,k,N)$,
2. $Q(3,2k,N)\to Q^{\mathrm{coh}}(3,k,N)$.

Hence PA proves $RW_3\leftrightarrow Q^{\mathrm{coh}}_3$.

*Common part of both proofs.* Keeper plays a contest with $k$ rounds and cuts $t_0=k$, $t_j=s_{2j}$. Keeper runs in imagination a won contest with $2k$ rounds and cuts $s_0=2k<s_1<\cdots<s_{2k}\le N$. Real round $j$ uses imagined rounds $2j-1$ and $2j$. The row of real round $j$ will also be the row of imagined round $2j$, with the same side. Then all inspections succeed. Take $j'>j$. The row is inspected in the imagined rounds $2j'-1$ and $2j'$, because $2j'-1>2j$. If it is live, it has a 1 in $(s_{2j'-2},s_{2j'-1}]$, which is part of $(t_{j'-1},t_{j'}]$ (for $j'\ge2$ we have $t_{j'-1}=s_{2j'-2}$). If it is quiet, it has no 1 in the two imagined intervals, whose union is $(t_{j'-1},t_{j'}]$. "Dummy" means an arbitrary ordinary table or an arbitrary legal play. Rows of dummy plays exist only in the imagined contest and do no harm.

*Proof of 1.* The real contest is $Q$ with rule $R^c$.

- *Registration of $P$.* Register $P$ in imagined round $2j-1$ and take its side and bit strategy. Complete that round with a dummy play.
- *Fresh play on $P$, side A.* The bits give $(x,y)$. In round $2j$ register the tail table $T$ for $P,x,y$. By coherence its side is A. Let $z_1$ be the word $x'$ that its bit strategy writes against $y'=0^N$. In the real play Keeper writes this $z_1$. The Challenger writes $z_2$. In the imagined round make a fresh play on $T$ with $y'=0^N$. Keeper's strategy writes some $z_1'$, which $T$ ignores. Let the Challenger write $z_2'=z_2$. The strategy answers with $z_3'$, and Keeper writes $z_3=z_3'$ in the real play. Both rows are $P(x,y,z_1,z_2,z_3)$.
- *Fresh play on $P$, side B.* The bits give $(x,y)$ and the Challenger writes $z_1$. In round $2j$ register $T$ for $P,x,y,z_1$. Its side is B. Let $z_2$ be the word $y'$ that its bit strategy writes against $x'=0^N$. Keeper writes this $z_2$. The Challenger writes $z_3$. In the imagined round make a fresh play on $T$ with $x'=0^N$, $z_1'=0^N$, any $z_2'$ from the strategy, and $z_3'=z_3$. Both rows are $P(x,y,z_1,z_2,z_3)$.
- *Resumption.* The resumed play has its own tail table $T$ from the round in which its first version was played. The bit strategy for $T$ is permanent. So a fresh play on $T$ against the same zeros gives the same word $z_1$ (side A) or $z_2$ (side B). In round $2j$ register a dummy, and continue on $T$ as above with the new $z_2$ or the new $z_3$.

The cut $s_{2j}$ comes at the end of round $2j$ and is the real cut. $\square$

*Proof of 2.* The real contest is $Q^{\mathrm{coh}}$, and the imagined one is $Q$ with rule $R$.

- *Registration of an ordinary $P$.* Register $P$ in round $2j-1$, take its side and bit strategy, and complete the round with a dummy play.
- *Registration of a tail table $T$ of $P$, side A, with $(x,y)$.* In round $2j-1$ register a dummy, and make a fresh play on $P$ with bits $(x,y)$. Keeper's strategy writes some $z_1$. Finish the play with any $z_2$. In the real contest give $T$ the side A and the bit strategy "write $z_1$, whatever $y'$ is".
- *The same for side B, with $(x,y,z_1)$.* In round $2j-1$ play $P$ with $(x,y)$ and $z_1$. The strategy writes some $z_2$. Finish with any $z_3$. Give $T$ the side B and the bit strategy "write $z_2$, whatever $x'$ is".
- *A fresh play on an ordinary table.* Copy it in round $2j$, with a dummy registration.
- *A fresh play on $T$, side A.* Register a dummy in round $2j$. Then $x'=z_1$. Keeper writes $z_1'=0^N$. The Challenger writes $z_2'$. In round $2j$ resume the saved play on $P$ just before $z_2$ and write $z_2'$. Keeper copies the answer $z_3$ as $z_3'$. Both rows are $P(x,y,z_1,z_2',z_3)$.
- *A fresh play on $T$, side B.* Register a dummy in round $2j$. Then $y'=z_2$. The Challenger writes $z_1'$, Keeper writes $z_2'=0^N$, and the Challenger writes $z_3'$. In round $2j$ resume the saved play on $P$ just before $z_3$ and write $z_3'$. Both rows are $P(x,y,z_1,z_2,z_3')$. $\square$

*In PA.* Here the number of words is three, so a round has a number of moves bounded by a fixed polynomial in $N$ once registrations and strategies are counted as single moves. The translations above are primitive recursive in the won strategy, which is a finite object. The claim "after $j$ rounds the two histories correspond, and the imagined one follows the won strategy" is proved by induction on $j\le k$. It is a bounded statement about codes. For the last sentence of the theorem: if $Q^{\mathrm{coh}}_3$, take $N$ for $2k$ rounds and use 1. The converse uses 2. In both cases $N>2k$ holds by definition. Finally $Q_3\leftrightarrow RW_3$ is the audit's equivalence. $\square$

**What this says about the question.** PA proves the chain $RW_3\to Q^{\mathrm{coh}}_3\to Q^0_3\to RW^0_3$. In the second step the Challenger of $Q^0$ has fewer options than the one of $Q^{\mathrm{coh}}$: he registers every table as an ordinary one, tail tables included. The third is the audit's "easy direction", in which fresh plays go to fresh plays. In $Q^0_3$ the Challenger may register the same tail tables. If Keeper always gives them coherent sides, the proof of 1 works and nothing is lost. The only new freedom of Keeper is to choose, for example, A at $P$ and then B at a tail table of $P$.

The third step can be reversed.

**Proposition 4.** For each $d\ge0$, PA proves $RW^0_d\leftrightarrow Q^0_d$, where $Q^0_d$ is $\forall k\ge1\,\exists N>k\ Q^0(d,k,N)$.

*Proof.* From right to left is the easy direction. For the other direction I use the construction of sections 2.2 to 2.4 of [the audit](replay-windows-audit.md#22-the-explicit-operation-in-the-difficult-direction). It plays one fixed board with $K=\max(12k,d,8)$ rounds in order to win the registration contest with $k$ rounds and the same $N$. It has to be checked that it resumes an earlier play only when the play to be copied is itself resumed. These are all the plays that it makes.

1. *The seed has side A.* If it had side B, one play at the seed would give a row that the next two inspections refute. This play is fresh.
2. *Issuing a start.* The Challenger plays at the seed and writes the wanted word in the odd bits of $y$. At the seed the board ignores the whole words. So each start needs one fresh play.
3. *The jumps.* Here a clock is issued as in 2. Then the Challenger makes at most two plays on it with different bits, or one. The argument compares the answers of the bit strategy in these plays. This strategy was fixed when the clock was born, and it is the same in every fresh play. The board ignores the whole words at a clock, so it does not matter that Keeper may write other words. The remaining rounds are filled with seed plays. All of them are fresh.
4. *Copying the requested play.* The table was issued as a start, whose side and bit strategy are permanent. A fresh play on the table is copied as a fresh play on this start. In $Q^0$ there are no other requests.

The comparison of the inspections in the audit speaks only of finished rows and of cuts. So it is unchanged, and the whole argument stays in PA. $\square$

So $RW^0_3\to RW_3$ is the same question over PA as $Q^0_3\to Q^{\mathrm{coh}}_3$.

## 2. With infinite words and infinitely many rounds there is no difference

Let words be infinite binary sequences. Let $F(s,x,y,z_1,\ldots,z_d)$ be a causal table on them, and let the seed be $0^\omega$. Play infinitely many rounds with cuts $t_0=0<t_1<t_2<\cdots$ in the natural numbers. Each row born before round $j$ must have a 1 in $(t_{j-1},t_j]$ if it is live, and none if it is quiet. Keeper wins when all inspections succeed. Write $R_\omega(F)$ and $R^0_\omega(F)$ when Keeper has a winning strategy with resumption before any whole word, and with fresh plays only. Write $\operatorname{Inf}(r)$ when $r$ has infinitely many 1s. For a causal $P(x,y,z_1,\ldots,z_d)$ let $G(P)$ be the bit game in which A wins when
$$\exists z_1\,\forall z_2\,\exists z_3\cdots\,Q_dz_d\ \operatorname{Inf}P(x,y,z_1,\ldots,z_d).\tag{1}$$

**Theorem 2.** ZFC proves, for each $d\ge0$, that these are equivalent: (i) $R^0_\omega(F)$ for all $F$; (ii) $R_\omega(F)$ for all $F$; (iii) $G(P)$ is determined for all $P$. The steps (ii)$\to$(i)$\to$(iii) need no choice.

*Proof.* (ii)$\to$(i): there are fewer demands.

(i)$\to$(iii): let $P$ be given, and let $F$ ignore $s$ and output $P$. Fix a winning strategy for Keeper under $R^0$. At the seed it chooses a side and a bit strategy $\sigma$. I claim that $\sigma$ wins $G(P)$ for that side. Suppose it does not. Then some bit play against $\sigma$ ends in $(x,y)$ for which (1) has the wrong truth value for Keeper's side. In round 1 the Challenger plays these bits fresh. The remaining $d$ words are a game of finite length. The Challenger keeps the truth value of the remaining formula wrong for Keeper. At a Keeper word it is wrong for every word Keeper can write. At a Challenger word some word keeps it wrong, and the Challenger writes one. This takes at most $d$ single choices along one line of play. At the end, either the side is A and the row has finitely many 1s, or the side is B and the row has infinitely many 1s. The Challenger continues with arbitrary fresh plays. The cuts are strictly increasing natural numbers, so the intervals after round 1 cover everything beyond $t_1$. In the first case some later interval has no 1, and in the second case some later interval has one. An inspection fails. This contradicts the choice of Keeper's strategy.

(iii)$\to$(ii): fix a well-order of the reals. At each start $s$ Keeper takes the side that wins $G(F(s,\cdot))$, with a winning strategy. In the tail Keeper keeps the remaining formula true for its side: at a Keeper word such a word exists, and at a Challenger word every word keeps it true. So it is true at every point of every recorded play, and a play can be resumed anywhere. Hence each live row has infinitely many 1s, and each quiet row has finitely many. In round $j$ Keeper chooses $t_j>t_{j-1}$ beyond all 1s of the finitely many quiet rows present, the new one included, and so that each older live row has a 1 in $(t_{j-1},t_j]$. Then every inspection succeeds. $\square$

So at $d=3$ both infinite forms have the full strength of determinacy for the payoffs $\exists z_1\forall z_2\exists z_3\operatorname{Inf}P$. One single play is enough to punish a wrong side.

**Why this does not answer the finite question.** The Challenger in the proof chooses $z_2$ by looking at whether a row has infinitely many 1s. In a nonstandard model of PA with a strategy for $RW^0_3$, the place of "infinitely many" is taken by "unboundedly many below the cut $I$". The cut $I$ is made by Keeper's later inspection times. A $z_2$ that refutes Keeper's present $z_1$ for the final $I$ exists after the fact, but it has to be written now. On the next visit Keeper may write another $z_1$. With resumption, all $z_2$ are tried against one $z_1$. At depth one this does not arise. At depth two the source note removes it by compactness.

## 3. No elementary proof

**Corollary 3.** If PA is consistent, PA does not prove $RW^0_3$, and it does not prove $RW^0$.

*Proof.* Each of the two sentences implies $RW^0_1$. Given a board with one whole word, add $2$ words, or $k-1$ words, that the board ignores. Keeper's strategy on the longer board, with dummy Challenger words, wins on the given one for the same $k$ and $N$. By Corollary 4 of the source note $RW^0_1$ is $RW_1$. By Theorem 2 of [one-whole-word.md](one-whole-word.md), $\mathrm{PA}+RW_1$ proves every $\Pi^0_2$ theorem of the theory $T_1$ defined there. By Theorem 3(a) there, $T_1$ proves $\Pi^1_1$ comprehension, and so it proves Con(PA), which is $\Pi^0_1$. If PA proved $RW^0_3$ or $RW^0$, it would prove its own consistency, against Gödel's second theorem. $\square$

The question could be answered in three ways: by a proof of $RW^0_3\to RW_3$ in PA, by a model of PA in which it fails, or by a proof of $RW^0_3$ itself in PA, which would show that the converse fails, since PA does not prove $RW_3$. The third way is closed. The lower bounds known here for $RW^0_3$ are exactly those for $RW_1$. In particular Con(ZFC) is one of them, by [one-whole-word.md](one-whole-word.md) under the assumptions stated there. I found no bound for $RW^0_3$ beyond $RW_1$.

## 4. What was tried and where it breaks

*Forcing coherence.* Let Keeper have side A at $P$, reach $(x,y)$, and then choose B at the tail table $T$. Keeper now says at $P$ "some $z_1$ is good against all $z_2$" and at $T$ "every $z_1$ has a bad $z_2$". To use the contradiction, the Challenger plays $P$ with $(x,y)$ and receives $z_1$. The bad $z_2$ for this $z_1$ can be had from Keeper by playing $T$ with $x'=z_1$. But that takes another round, and $z_2$ is due in the present one. When $z_2$ is known, $z_1$ is gone. In the other order the Challenger would have to guess $z_1$. 

What would be enough here is that two words come back unchanged: $z_1$ at $P$, and the word $z_2'$ that Keeper writes as side B at $T$. Then four fresh plays do. Play $P$ and receive $z_1$. Play $T$ with $x'=z_1$ and some $z_1'$, and receive $z_2'$. Play $P$ again, receive the same $z_1$, write $z_2=z_2'$ and receive $z_3$. This row is live. Play $T$ again with the same $x'$ and $z_1'$, receive the same $z_2'$ and write $z_3'=z_3$. This row is quiet. Both rows are $P(x,y,z_1,z_2',z_3)$, and the next inspected round refutes one of them. A repeated $z_1$ alone is not enough for this argument, because the live row and the quiet row can then differ in the last word.

For side B at $P$ and side A at $T$ the obstacle is similar. The Challenger receives $z_2$ and owes at once the $z_3$ that Keeper, as side A at $T$, could supply only in another round. But here one repeated word is enough, namely $z_2$ at $P$ after the same $(x,y,z_1)$. Then three fresh plays do. Play $P$ and receive $z_2$. Play $T$ with $y'=z_2$ and receive $z_3'$. This row is live. Play $P$ again, receive the same $z_2$ and write $z_3=z_3'$. This row is quiet. Both rows are $P(x,y,z_1,z_2,z_3')$. So this case asks less of the Challenger, and it may be the better one to attack first.

Nothing forces Keeper to repeat a word in either case.

*Moving the missing word into the bits.* A bit strategy is permanent, so the Challenger could know its answer in advance. But then the answer to $z_1$ is given bit by bit while $z_1$ is being written. This asks more of the side that answers, and Keeper may refuse that side without contradicting itself.

**Smallest open sub-question.** Does PA prove $Q^0_3\to Q^{\mathrm{coh}}_3$? By Theorem 1 and Proposition 4 this is the whole question in another form. A first piece of it is a pair $P$, $T$ with side B at $P$ and side A at $T$.

- *For a positive answer* it would be enough to have a bound $f(k)$ and a way for the Challenger to punish one incoherent pair within $f(k)$ rounds of fresh plays. This must work from every position in which such a pair can appear, whatever rows and cuts are already there.
- *For a negative answer* one needs a model of PA in which $Q^0_3$ holds and, for some $k$, $Q^{\mathrm{coh}}(3,k,N)$ fails for every $N$. A Keeper strategy that stays incoherent on one pair for many rounds would be a natural ingredient. By itself it would not show this.

## 5. What is not shown

- $RW^0_3\to RW_3$ is neither proved nor refuted over PA, nor is $RW^0\to RW$. I also do not know whether $RW_1\to RW^0_3$, which would show that the form without resumption is weak.
- Theorem 2 is about infinitely many rounds. It says nothing about a fixed finite number of rounds with infinite words.
- Theorem 1 is written for $d=3$ only.
- The bounds in section 3 hold no more firmly than the notes they use. No published work was looked up for this note, and no computation was made.

## 6. Changes after review

Made on 2027-01-01 by Claude (claude-opus-5-6), in a separate session that wrote neither the first text nor the report. The numbers are those of the findings in [report a](../../../reviews/rw-no-resumption-depth-three/review-a.md). The statements of Theorems 1 and 2 and Corollary 3 did not change.

1. *A false inference in section 4.* The first text said that two visits would be enough if Keeper's $z_1$ were the same twice. This does not follow with three whole words, and the sentence is withdrawn. The text now says which words must repeat in each of the two cases, and gives the plays. No theorem depended on the sentence.
2. *The missing step from $RW^0_3$ to $Q^0_3$.* It is now Proposition 4, with a proof that follows the reader's remark. It was new at that time. Report b has since checked it.
3. *The sub-question.* The positive answer now speaks of every position. The first text said that a Keeper who stays incoherent would give the negative answer. That was too strong. It now asks for a model and calls such a Keeper an ingredient only.
4. *"Would have to use the finite bound"* did not follow from Theorem 2. It is now called a suggestion.
5. *The short description of the additional rule* was narrower than the definition. It now speaks of a possible play on an earlier table.
6. *Corollary 3* rested on a draft. It has a new proof from statements that are checked by a second reader.
7. *Wording.* The step $Q^{\mathrm{coh}}_3\to Q^0_3$ is explained by the Challenger's options. The three ways to answer the question are listed. The dummy registrations in the proof of part 2 are named.
