# Report a: Replay Windows without resumption at three whole words

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/rw/replay-windows/rw-no-resumption-depth-three.md](../../results/rw/replay-windows/rw-no-resumption-depth-three.md), read before its first commit, on top of commit b03643d36859. The SHA-256 of the text read begins with ee02eb9088d0. Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), a separate reader who took no part in the note and has not seen the other report
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: (1) PA proves $RW_3\leftrightarrow Q^{\mathrm{coh}}_3$, with the finite forms $Q^{\mathrm{coh}}(3,2k,N)\to Q(3,k,N)$ and $Q(3,2k,N)\to Q^{\mathrm{coh}}(3,k,N)$ for all $k\ge1$, $N>2k$. (2) ZFC proves for each $d$ that, with infinite words and infinitely many rounds, the game without resumption, the game with resumption and determinacy of the games $G(P)$ are equivalent. (3) If PA is consistent, it proves neither $RW^0_3$ nor $RW^0$.
verdict: holds with repairs named

Theorems 1 and 2 hold as written. Corollary 3 holds, given the draft it names. The repairs concern the explanations around them. One sentence in section 4 is wrong (finding 1). The question $RW^0_3\to RW_3$ is open in the note, and stays open here.

## Checked

**Source definitions.** I read sections 1 to 5, 8 and 9 of the source note and sections 1 and 2 of the audit. For $d=3$, rule $R^c$ leaves the resumption before $z_2$ at side A and before $z_3$ at side B, as the note says.

**Theorem 1, the clock.** $N>2k$ makes the imagined contest legal, and $t_k=s_{2k}\le N$. In real round 1 nothing is inspected, so it does no harm that $t_0=k$ and $s_0=2k$ differ. A row born in real round $j$ is born in imagined round $2j$. For $j'>j$ it is inspected in rounds $2j'-1$ and $2j'$. Their intervals have the union $(t_{j'-1},t_{j'}]$. Live and quiet rows both pass.

**Theorem 1, part 1.**

- The tail tables are causal, since the substituted words are constants.
- Order of moves, side A: the bits end, then $T$ is registered. Its permanent bit strategy gives $z_1$ before the Challenger must write $z_2$. So no move is used before it is known.
- Side B: $T$ depends on $z_1$, and is registered after $z_1$ is written. Its strategy gives $z_2$ before $z_3$ is due.
- Substitution gives the same row in both contests: $P(x,y,z_1,z_2,z_3)$ for both sides. The words $z_1'$ (side A), and $z_1'$, $z_2'$ (side B), are ignored by $T$.
- A resumed play, also one resumed from a resumed play, has the same $T$. The bit strategy is a function of the opponent's bits in the same play. So the same zeros return the same saved word. This is the only place where coherence is used, and it is used only for the side.
- $T$ is always the tail of an ordinary table, as the definition of $Q^{\mathrm{coh}}$ demands.

**Theorem 1, part 2.** The bits $(x,y)$ agree with Keeper's strategy for $P$ in both contests, because that strategy was copied. So the play in round $2j-1$ is legal. The constant strategies for $T$ are legal. Each later fresh play on $T$ is one more resumption of the same saved play. The rows agree on both sides. I also checked that the real Challenger may play $T$ in the round in which it is registered. The saved play is then one imagined round old.

**Theorem 1, the base theory.** For $d=3$ each round has a number of moves bounded in $N$. Tables, strategies and histories have codes below a primitive recursive bound in $k,N$. So the induction on $j$ is for a primitive recursive statement, and PA has it, also for nonstandard $k,N$. The last sentence of the theorem uses the registration form of Theorem 1 of the source note (from $R^c$ back to $R$) and the audit's $Q_3\leftrightarrow RW_3$. Both are applied at $d=3$, within what they state. There is no circle.

**The chain** $RW_3\to Q^{\mathrm{coh}}_3\to Q^0_3\to RW^0_3$. Each step holds. The last one sends each section of the board to a registration, at the beginning of the next round, and a fresh play to a fresh play.

**Theorem 2.**

- (ii) to (i): fewer demands.
- (i) to (iii): the side and the bit strategy at the seed are fixed before any play. If they do not win $G(P)$, one fresh play keeps the formula wrong for Keeper, and the one row ends with the wrong kind of infinity. The cuts are strictly increasing natural numbers. So the intervals after round 1 cover all positions beyond $t_1$, and some inspection fails. I checked both sides, the case $d=0$, and the parity of the last quantifier. At most $d$ choices are made, one after the other, so no choice axiom is used.
- (iii) to (ii): the formula stays right for Keeper's side at every boundary of every recorded play. So each resumption starts from a good position. A quiet row is inspected only after the cut at its birth, which lies beyond all its 1s. Only finitely many rows are present in a round, so $t_j$ exists. Choice is used to pick strategies and words.

**Corollary 3.** $\Pi^1_1\text{-}\mathrm{CA}_0$ proves Con(PA), which is $\Pi^0_1$. Proposition 6 of the source note covers $RW^0_3$ and $RW^0$. Gödel's second theorem gives the claim. I read the proof of Proposition 6, but I do not give a verdict on it.

**Attempts to break the theorems.** I tried a resumption of a resumed play, a tail table of a table registered in the same round, a tail table for bits that were never played, a tail table that the Challenger registers as an ordinary table, several tail tables of one $P$ with different $z_1$, $k=1$, and $N=2k+1$. None of them breaks a step.

## Not checked

- The note has no script, so nothing was rerun. I wrote no program.
- The proof of $Q_3\leftrightarrow RW_3$ in the audit was read only as far as finding 2 needs. Its status there is "checked by a second reader".
- Proposition 6 of the source note, and [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md) beyond its statements and its list of assumptions.
- No published work was looked up. Gödel's second theorem and the proof of Con(PA) in $\Pi^1_1\text{-}\mathrm{CA}_0$ were taken as known.

## Findings

1. Place: section 4, *Forcing coherence*, the sentence "If Keeper's $z_1$ at $(x,y)$ were the same twice, two visits would do", and the next paragraph, "it is the same one word later".
   Problem: the first sentence is not justified, and the argument given for it fails at depth three. Let Keeper have A at $P$ and B at $T$, and let $z_1$ always be the same. A play on $T$ with $x'=z_1$ gives a word $z_2'$, but the Challenger must at once write some $z_3'$. The row is $P(x,y,z_1,z_2',z_3')$, and it is quiet. The next play on $P$ with $z_2=z_2'$ gives Keeper's answer $z_3$ and a live row $P(x,y,z_1,z_2',z_3)$. These are two different rows, and there is no contradiction. To get the same row on both sides the Challenger must return to $T$ and write $z_3$. Then Keeper's $z_2'$ on $T$ must also come back unchanged. The sentence is right for two whole words, where $z_3$ is absent. The other case is different. With B at $P$ and A at $T$, one repeated word is enough: play $P$ and receive $z_2$; play $T$ with $y'=z_2$ and receive $z_3$; play $P$ again and write this $z_3$. If $z_2$ is the same, one row is both live and quiet.
   Repair: say that with A at $P$ two words must repeat, $z_1$ at $P$ and $z_2'$ at $T$. Four plays ($P,T,P,T$) and one more inspected round then give a contradiction. With B at $P$ only $z_2$ must repeat, and three plays ($P,T,P$) and one more inspected round do. So the two cases are not the same, and the second may be the easier one to attack.

2. Place: section 4, *Smallest open sub-question*, and section 5, second item.
   Problem: a proof of $Q^0_3\to Q^{\mathrm{coh}}_3$ answers the question of the note only together with $RW^0_3\to Q^0_3$. Section 5 says that this second step is not shown. The sub-question does not mention it.
   Repair: say so there. Better, check the missing step. In sections 2.2 to 2.4 of the audit I see only fresh plays in the forcing of side A at the seed, in the issue of starts, and in the jumps. The plays compared in section 2.3 use only the permanent bit strategy. A replay occurs only when the target play is a replay. So the same construction seems to give $RW^0_d\to Q^0_d$ for each $d$. This is a remark from one reading and not a checked proof. If it holds, $RW^0_3\leftrightarrow Q^0_3$, and the sub-question is exactly the question.

3. Place: section 4, the last two sentences.
   Problem: both are too short to be true as stated. For the positive answer, the Challenger must be able to punish the pair from every position in which it appears, whatever rows and cuts are there, with a bound that depends on $k$ only. For a negative answer over PA one needs a model of PA. In it, for some $k$, $Q^{\mathrm{coh}}(3,k,N)$ fails for every $N$, while $Q^0_3$ holds. A Keeper strategy that is incoherent for many rounds is a natural ingredient, but it does not show this by itself.
   Repair: add "from every position", and call the last sentence a heuristic.

4. Place: section 0, Theorem 2, "So a separation of $RW^0_3$ from $RW_3$ would have to use the finite bound".
   Problem: this does not follow. Theorem 2 is an equivalence in ZFC between infinite games. The note proves no link between the infinite forms and the finite sentences. Nor does it show that PA, or a second-order theory near it, proves the infinite equivalence.
   Repair: "This suggests that a separation would have to use the finite bound."

5. Place: section 0, Theorem 1, "a table that only asks for the rest of an earlier play".
   Problem: in the definition in section 1 the bits $(x,y)$ need only agree with Keeper's strategy. They need not come from an earlier play. At side B the word $z_1$ is arbitrary as well. The proof of part 1 registers the tail of the play that is under way. So the short description is narrower than the contest that is defined.
   Repair: "the rest of a possible play on an earlier table".

6. Place: section 3, Corollary 3.
   Problem: none in the argument. The dependence on a draft can be avoided. $RW^0_3$ and $RW^0$ each imply $RW^0_1$ by adding words that the board ignores, and $RW^0_1$ is $RW_1$ by Corollary 4 of the source note. Theorem 2 of [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md) says that $\mathrm{PA}+RW_1$ proves every $\Pi^0_2$ theorem of $T_1$, and Theorem 3(a) there says that $T_1$ proves $\Pi^1_1$-comprehension. Those statements are marked "checked by a second reader" there, and the list of outside results there names none for these two.
   Repair: give this route in place of Proposition 6, or beside it.

7. Place: section 1, "The second step forgets the additional rule, since a tail table is also a legal ordinary table"; section 3, "the third way to answer the question"; section 1, the two items for a fresh play on $T$.
   Problem: three small points of wording. The step $Q^{\mathrm{coh}}_3\to Q^0_3$ holds because the Challenger has fewer options: it registers every table as ordinary. The first and second ways are never listed. In the two items the imagined round $2j$ also needs a dummy registration, which only the item before them mentions.
   Repair: reword the three places.

## What the result depends on

- [Replay Windows with fewer replay points](../../results/rw/replay-windows/fewer-replay-points.md), Theorem 1 with its registration form and Corollary 4: checked by a second reader. Proposition 6 there: draft.
- [The audit, section 2](../../results/rw/replay-windows/replay-windows-audit.md#2-a-finite-test-of-what-the-feedback-rule-buys), $\mathrm{PA}\vdash Q_d\leftrightarrow RW_d$: checked by a second reader.
- Theorem 2 depends on no other result of this repository.
