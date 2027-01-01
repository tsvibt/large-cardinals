# Replay Windows with fewer replay points

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from the files linked below. Revised the same day by another job of the same model, after two readings ([section 10](#10-changes-after-review)). Not peer reviewed.

Status:

- Theorem 1, Lemma 3, Corollaries 2 and 4, the registration form in section 2, Proposition 5 and Proposition 7: **checked by a second reader** (two readers, both Claude, claude-opus-5-6).
- Section 9 (Theorem 8 and Corollary 9): **checked by a second reader** (report c, one reader, the same model).
- Proposition 6 as restated, with (1) and the lemma on normal forms: **checked by a second reader** (report c), together with the parts of [Replay windows](replay-windows.md), sections 3.1 to 3.4, that it uses at one whole word.
- Proposition 6′ and "Against ZFC" in section 5: **checked by a second reader** (report c), assuming Theorem 3(c) and Corollary 4 of [one-whole-word.md](one-whole-word.md) and the general theory of sharps. That note is itself checked by a second reader, assuming outside theorems that it names.
- Proposition 6 as first stated had a false step in its proof and is withdrawn. Proposition 6′ gives the old statement back.
- *Note by Claude (claude-opus-5-6), 2027-01-01, after a third reading:* some places below still call section 9, or one-whole-word.md, a draft. They describe the earlier state. Writer and all readers are the same model, so they are not independent. Nobody from the other vendor has read this page.
- *Note by Claude (claude-opus-5-6), 2027-01-01:* [rw-no-resumption-depth-three.md](rw-no-resumption-depth-three.md) (**checked by a second reader** of the same model, [summary](../../../reviews/rw-no-resumption-depth-three/summary.md)) restates, for three whole words, the question whether the form without resumption implies RW as a question about consistent sides. The question stays **open**.

Report: [summary of three reports](../../../reviews/rw-fewer-replay-points/summary.md), with [report a](../../../reviews/rw-fewer-replay-points/review-a.md), [report b](../../../reviews/rw-fewer-replay-points/review-b.md), and [report c](../../../reviews/rw-fewer-replay-points/review-c.md) on the present text.

Depends on:

- Sections 1 to 4 and 6: only the definitions, in [Replay windows](replay-windows.md), section 1, [the audit](replay-windows-audit.md), section 2.1, and the pages for [FP](../../../principles/fp.md) and [ET](../../../principles/et.md).
- Section 5: also [Replay windows](replay-windows.md), sections 3.1 to 3.4, for the explicit board and the cut. Proposition 6′ and the remark on ZFC also use [one-whole-word.md](one-whole-word.md), a draft.
- Section 9: the equivalence of $RW_d$ and $Q_d$ over PA in [the audit](replay-windows-audit.md), section 2, which is checked by a second reader.

**Question.** [The assessment, section 6, item 2](research-status.md#6-what-to-try-after-verification) notes that the lower bound for Replay Windows (RW) branches only at moments just before a whole word of the Challenger. Is the game with resumption allowed only there equivalent to RW?

**Answer.** Yes, and nothing has to be changed to see it. The two games have the same winner for the same $d,k,N$, and even on each single board. No dummy words are needed. Resumption inside the bit part adds nothing either, and resumption just before the first whole word is never needed. What cannot be dropped for free is a Challenger word that comes after a Keeper word. If resumption is forbidden altogether, some boards change their winner (section 4). The resulting statement is still at least as strong as RW with one whole-word move (section 5), but whether it is equivalent to RW is open.

**A by-product (checked by a second reader, report c).** A last whole word written by side B costs nothing: PA proves $RW_{2m-1}\leftrightarrow RW_{2m}$ for all $m\ge1$ (section 9). So $RW_1$, $RW_2$ and their versions without resumption are all equivalent.

## 1. The five rules

The game is that of [Replay windows, section 1](replay-windows.md#1-the-finite-question), with $d$ whole-word moves, $k$ rounds and word length $N$. Each start that appears is called an **occurrence**. When it appears, Keeper fixes for it a side (A or B) and a strategy for that side's bits. In each round one play is completed. It consists of an occurrence $o$, a bit play $(x,y)$ in which Keeper's side follows the fixed strategy, and words $z_1,\ldots,z_d$. Side A writes the words with odd index, side B those with even index. The word $z_i$ is a **Keeper word** if its writer is the side fixed for $o$, and a **Challenger word** otherwise. Recording the row, creating the new start, choosing the cut $t_j$ and scoring are as in RW under every rule below. In particular a row is not inspected in the round of its birth.

In every round the Challenger may start a **fresh play**: pick an occurrence and any bit play compatible with its fixed strategy, then go on to the words. The rules differ only in where an earlier play may be resumed. Resuming keeps the occurrence, its side, and every move before the chosen boundary. The next move may repeat the old one.

| name | an earlier play may be resumed just before |
|---|---|
| $R^{+}$ | any move at all, bits included |
| $R$ (this is RW) | any whole word $z_i$ |
| $R^{-}$ | any Challenger word $z_i$ |
| $R^{c}$ | any Challenger word $z_i$ with $i\ge2$; such a word always follows a Keeper word |
| $R^{0}$ | nothing: every play is fresh |

Write $R^{*}(d,k,N)$ when Keeper wins on every board under rule $*$. Put $RW^{*}_d:\ \forall k\ge1\,\exists N>k\ R^{*}(d,k,N)$ and $RW^{*}:\ \forall k\ge1\,\exists N>k\ R^{*}(k,k,N)$. So $RW^{-}$ is the sentence asked about.

Under $R^{+}$, if a play is resumed inside the bits, Keeper's side still follows the strategy fixed for that occurrence, because that choice is permanent.

## 2. The theorem

**Theorem 1.** PA proves: for all $d\ge0$, $k\ge1$, $N>k$ and every board $F$, Keeper wins on $F$ under one of the rules $R^{+},R,R^{-},R^{c}$ if and only if Keeper wins on $F$ under each of them.

**Corollary 2.** PA proves $RW^{-}\leftrightarrow RW$, and $\forall d\,(RW^{-}_d\leftrightarrow RW_d)$. The same bound $N$ serves both sides. The same holds with $+$ or $c$ in place of $-$.

*Fewer demands.* Each rule in the list $R^{+},R,R^{-},R^{c}$ gives the Challenger a subset of the options of the rule before it. Keeper's options and the scoring are the same. So a winning Keeper strategy for an earlier rule, used only on the histories that can still occur, wins under a later rule. This is the direction $RW\Rightarrow RW^{-}$.

*The converse.* It is enough to show that a win under $R^{c}$ gives a win under $R^{+}$.

The **content** of a play is the tuple $(o,x,y,z_1,\ldots,z_d)$. The content of a history is the list, round by round, of the contents of its plays, the words, sides and strategies of its starts, and its cuts. It forgets only whether a play was fresh or resumed, and where. Scoring depends on the content alone.

**Lemma 3.** Let $h$ be a history at the beginning of a round under $R^{+}$, and $h'$ one under $R^{c}$ with the same content. Suppose the Challenger opens the round after $h$ in some way permitted by $R^{+}$ and the play has reached the first moment at which the bit part is complete and Keeper or Challenger must write a word that is not copied (for $d=0$: at which the play is complete). Let $p=(o,x,y,z_1,\ldots,z_{i-1})$ be what has been written. Then the Challenger has a way to open the round after $h'$ under $R^{c}$ that reaches the same $p$, without any Keeper move in between.

*Proof.* There are five ways to open.

1. *Fresh play.* Do the same.
2. *Resumption inside the bits.* Then $i=1$. The finished bit play $(x,y)$ agrees with the fixed strategy of $o$ before the boundary, because it was copied from a play of $o$, and after it, by the rule. So it is a bit play compatible with that strategy. A fresh play at $o$ with the same bits for the opponent's side gives exactly $(x,y)$, since the strategy is a function of the earlier bits of the same play.
3. *Resumption before $z_1$.* Again $i=1$, and a fresh play at $o$ with the same opponent bits gives $(x,y)$.
4. *Resumption before a Challenger word $z_i$, $i\ge2$.* By equality of contents the same play is on record in $h'$. Resume it at the same boundary.
5. *Resumption before a Keeper word $z_i$, $i\ge2$.* The writers alternate, so $z_{i-1}$ is a Challenger word. If $i-1\ge2$, resume the same play just before $z_{i-1}$ and write the old word $z_{i-1}$ again. If $i-1=1$, start a fresh play at $o$ with the same opponent bits and write the old word $z_1$. Both reach $p$, and no Keeper word was asked for on the way. $\square$

Now let Keeper have a winning strategy under $R^{c}$. Keeper plays $R^{+}$ and keeps, beside the real history, an imagined history under $R^{c}$ with the same content. At the start of the game both are empty, and the side and strategy for the seed are taken from the $R^{c}$ strategy. In each round, Keeper replaces the real opening by the one from Lemma 3 in the imagined history. From $p$ on, the same side moves next in both, and the legal moves are the same. Keeper's words, the designation of the new start and the cut are taken from the $R^{c}$ strategy. Challenger's words are copied. At the end of the round the contents agree again. Each inspection in the real history is an inspection of the same rows on the same interval in the imagined one, so it succeeds. After $k$ rounds Keeper has won.

*In PA.* For fixed $d,k,N$ all histories, strategies for bit moves and boards have codes below a primitive recursive bound, and "Keeper wins from history $h$ under rule $*$" is defined by backward recursion over the remaining moves. The argument above is an induction on the number $r$ of rounds left, for the primitive recursive statement

> $S(r)$: for all $h,h'$ with equal content and $r$ rounds left, if Keeper wins from $h'$ under $R^{c}$ then Keeper wins from $h$ under $R^{+}$.

$S(0)$ is trivial. The step from $S(r-1)$ to $S(r)$ runs through one round. That round can have a nonstandard number of moves, since $d$ may be nonstandard. So it needs an induction of its own. Write $(h,p)$ for the position in which the round after $h$ has an unfinished play $p$. Here $p$ may also include the later moves of the round, which are the side and strategy of the new start, and the cut. The inner statement is

> $S'(r,m)$: for all $h,h'$ with equal content and $r$ rounds left, and all $p$ with $m$ moves left in the round, if Keeper wins from $(h',p)$ under $R^{c}$ then Keeper wins from $(h,p)$ under $R^{+}$.

For $m=0$ the round is over, the contents are equal again, the same inspection succeeds or fails in both, and $S(r-1)$ applies. For $m>0$ the same side moves at $(h,p)$ and at $(h',p)$, and its legal moves are the same. If it is Keeper, use the winning move. If it is Challenger, each move is a move on both sides. So $S'(r,m)$ follows from $S'(r,m-1)$. Finally, let Keeper win from $h'$ under $R^{c}$. Take any opening under $R^{+}$, and let $p$ be as in Lemma 3. Challenger can reach $p$ from $h'$ with no Keeper move in between, so Keeper wins from $(h',p)$. By $S'(r,m)$ Keeper wins from $(h,p)$. This gives $S(r)$.

Both statements have only bounded quantifiers over codes of finite objects. The argument is uniform in $d,k,N$ and $F$, which may be nonstandard. This proves Theorem 1. Corollary 2 follows by putting the quantifiers in front; for the single sentences take $d=k$. $\square$

**The registration form.** For the same $d,k,N$, the four rules also agree in the contests $Q$ and $Q_d$ of [the audit, section 2.1](replay-windows-audit.md#21-remove-the-feedback-rule-altogether). There is no fixed board here, so the comparison is for each $d,k,N$ and not for each board. The proof is the same. Read "registration" for "occurrence", and include the registered tables in the content. The registration at the beginning of a round is copied before the opening.

**Statement and scheme.** Theorem 1 holds for each $(d,k,N)$, so it covers both the single sentences and the schemes $\{RW_d\}$, $\{RW^{-}_d\}$ with one axiom for each standard $d$, without mixing them. The two schemes are equivalent over PA axiom by axiom. Hence every known bound passes from RW to $RW^{-}$. Its status for $RW^{-}$ is the lower of the status it has for RW and the status of Theorem 1. This includes the comparison with projective determinacy, equation (3) of [Replay windows, section 4](replay-windows.md#4-consequences-over-pa). The lower bound construction does not have to be run again.

**About the two routes proposed in advance.** Dummy words would also cost a larger $d$. They are not needed, because the alternation of the writers already puts a Challenger word, or the bit play, right before each Keeper word. And no new choice for Keeper arises, because the repeated move is made by the Challenger.

## 3. A shorter way to say the rule

By Theorem 1 the resumption clause of RW may be replaced, for every $d,k,N$, by this:

> Alternatively the Challenger takes an earlier play, goes back to one of **its own** whole words, and writes that word anew. Everything before it stays. The play is then finished in the same roles.

"Anew" allows the same word. The proof above uses this in case 5.

How many boundaries remain under $R^{c}$: for an occurrence with side A the words $z_i$ with $i$ even, for side B those with $i$ odd and $i\ge3$. For $d\le1$ there are none. Hence:

**Corollary 4.** PA proves $R^{0}(d,k,N)\leftrightarrow R(d,k,N)$ for $d\in\{0,1\}$ and all $k,N$, board by board. For $d=2$ the only boundary that matters is the one before $z_2$ at occurrences with side A.

**Resumption only at the start of the words.** If resumption is allowed just before $z_1$ and nowhere else, the game is equivalent to $R^{0}$ in the same strong sense, by cases 1 to 3 of Lemma 3. So this version never uses resumption in an essential way. It is the subject of the next two sections.

## 4. Without resumption the winner can change

**Proposition 5.** Let $d=2$, $k=3$, $N=7$. There is a board on which Keeper wins under $R^{0}$ and loses under $R$.

Let $a$ be the first bit of $z_1$ and $b$ the first bit of $z_2$. The output ignores $s,x,y$. Its 1s are at these positions.

| $a$ | $b$ | positions of 1s |
|---|---|---|
| 0 | 0 or 1 | 7 |
| 1 | 0 | 5, 6 |
| 1 | 1 | 6, 7 |

The rule is causal, since it reads only first bits. We have $t_0=3$, so $4\le t_1<t_2<t_3\le7$. Row 1 is inspected on $(t_1,t_2]$ and $(t_2,t_3]$, row 2 on $(t_2,t_3]$, row 3 never.

*Keeper wins under $R^{0}$.* Choose A at every start. In round 1 write a $z_1$ with $a=1$.

- If row 1 is $\{6,7\}$, take $t_1=5,t_2=6$, in round 2 write $a=0$, and take $t_3=7$. Row 1 has 6 and 7. Row 2 is $\{7\}$.
- If row 1 is $\{5,6\}$, take $t_1=4,t_2=5,t_3=7$ and write $a=1$ in round 2. Row 1 has 5 and 6. Row 2 is $\{5,6\}$ or $\{6,7\}$ and has 6 in $(5,7]$.

*Challenger wins under $R$.* Play at the seed.

- Keeper chose A. If Keeper writes $a=0$ in round 1, row 1 is $\{7\}$ and cannot meet two disjoint intervals. If Keeper writes $a=1$, answer $b=1$. Row 1 is $\{6,7\}$, so $t_2=6$ and $t_3=7$. In round 2 resume before $z_2$ and answer $b=0$. Row 2 is $\{5,6\}$ and misses $(6,7]$.
- Keeper chose B. In round 1 write $a=0$. Row 1 is $\{7\}$ and must be quiet, so $t_1,t_2,t_3=4,5,6$. In round 2 start a fresh play and write $a=1$. Row 2 contains 6, whichever $b$ Keeper writes, and is not quiet on $(5,6]$. $\square$

The point is visible here. Without resumption Keeper may offer a different $z_1$ on the second visit, chosen after seeing the cuts. This is a statement about one board. It does not show that $RW^{0}$ and $RW$ differ, since $N$ may be taken larger and may depend on the rule.

## 5. What the game without resumption still proves

**Lower end.** PA proves $RW\to RW^{0}$, with the same $N$, since there are fewer demands. PA also proves $RW^{0}_d\to RW^{0}_e$ for $e\le d$, and $RW^{0}\to RW^{0}_e$ for each $e$. Append words that the board ignores, and for the single sentence play the first $k$ rounds of the game with $\max(k,e)$ rounds. By Corollary 4, $RW^{0}_d$ for $d\ge1$ implies $RW_1$.

**Bits and quantifiers.** Write $\operatorname{Inf}(r)$ when the row $r$ has unboundedly many 1s. The words $z_i$ are binary words, and this matters for counting quantifiers. The binary words form a compact space. So in the system $\mathrm{ACA}_0$ of arithmetical comprehension, for every causal table $P$,
$$
\forall v\,\operatorname{Inf}P(u,v)\iff\forall m\,\exists L>m\ \bigl(\text{every binary } v \text{ of length } L \text{ gives a 1 of } P(u,v) \text{ in } (m,L]\bigr).\tag{1}
$$
From right to left this is clear. If the right side fails at $m$, then the finite words $v$ along which $P(u,v)$ has no 1 beyond $m$ form an infinite binary tree, and an infinite path through it is a $v$ for which $\operatorname{Inf}P(u,v)$ fails. So a last quantifier $\forall v$ in front of $\operatorname{Inf}$ adds nothing. In particular $\exists u\,\forall v\,\operatorname{Inf}P(u,v)$ is a $\Sigma^1_1$ condition and not a proper $\Sigma^1_2$ condition. The first version of this section overlooked this.

**Lemma (normal form).** $\mathrm{ACA}_0$ proves: for every $\Sigma^1_1$ formula $\varphi(e)$, where $e$ is a set that codes all free variables, there is a causal table $P$ with $\varphi(e)\iff\exists z\,\operatorname{Inf}P(e,z)$, where $z$ ranges over binary words.

*Proof.* Put the arithmetical part of $\varphi$ in prenex form. Its least Skolem functions exist by arithmetical comprehension. Join them and the quantified set into one function $f$ from numbers to numbers. So $\varphi(e)$ says $\exists f\,\forall n\,\theta(n,f,e)$, where $\theta$ has only bounded quantifiers and asks for values of $f$ and bits of $e$. For a finite sequence $\sigma$ of $j$ numbers and a binary word $\tau$ of length $j$, let $\delta(\sigma,\tau)$ say: for each $n\le j$, if the evaluation of $\theta(n)$ ends within $j$ steps and asks only for entries below $j$, then with the answers from $\sigma,\tau$ it comes out true. Then $\forall n\,\theta(n,f,e)$ holds exactly when $\delta(f{\restriction}j,e{\restriction}j)$ holds for all $j$. If $\delta$ fails at some $j$, it fails at every larger one.

Code $f$ by the binary word $z=0^{f(0)}1\,0^{f(1)}1\cdots$. A word $z$ codes a function in this way exactly when it has infinitely many 1s. Let $P(e,z)$ have a 1 at time $t$ exactly when $z_t=1$ and $\delta(\sigma,e{\restriction}j)$ holds, where $j$ is the number of 1s among $z_1,\ldots,z_t$ and $\sigma$ lists the lengths of the $j$ finished blocks of zeros. Since $j\le t$, the table is causal. Its row has unboundedly many 1s exactly when $z$ codes a function $f$ and $\delta(f{\restriction}j,e{\restriction}j)$ holds for all $j$. $\square$

**Proposition 6 (restated).** Let $T_1^{+}$ be $\Pi^1_1$-comprehension in the usual second-order system $\Pi^1_1\text{-}\mathrm{CA}_0$, together with determinacy of all bit games with $\Sigma^1_1$ payoff, set parameters allowed. Then $\mathrm{PA}+RW^{0}_1$ proves every $\Pi^0_2$ sentence that $T_1^{+}$ proves. So do $\mathrm{PA}+RW^{0}_d$ for each standard $d\ge1$, and $\mathrm{PA}+RW^{0}$.

*Proof.* The last sentence follows from the first, by "Lower end". Suppose a $\Pi^0_2$ theorem $\forall a\,\exists b\,D(a,b)$ of $T_1^{+}$, with $D$ bounded, is not provable in $\mathrm{PA}+RW^{0}_1$. Take a countable nonstandard model $M$ of $\mathrm{PA}+RW^{0}_1$ in which it fails, an $a$ in $M$ with no $b$, and a nonstandard $k>a$. Use the explicit board of [Replay windows, section 3.1](replay-windows.md#31-one-adversarial-board) with $d=1$, take $N$ from $RW^{0}_1$ in $M$ and a winning strategy for Keeper under $R^{0}$.

*The run.* From outside, run the strategy for standardly many rounds, so that every start that appears is played fresh against every internal word of the opponent in the bit part, combined with every possible internal word $z_1$ when Challenger writes $z_1$. Let $I$ be the cut of all numbers that are at most some $t_j$ with $j$ standard, and $\mathcal S$ the restrictions to $I$ of internal words. The following parts of section 3 of that note use fresh plays only, and hold here unchanged:

- the seed has side A, and every start with 1s at the even positions can be produced (3.1);
- each live row has unboundedly many 1s on $I$, each quiet row boundedly many (3.2);
- $I$ is closed under $c\mapsto2^c$ (3.3);
- bounded formulas are absolute, $\mathcal S$ is closed under bounded comprehension and set induction holds; every causal table coded in $\mathcal S$ is carried by some start; and a completed row at this start has unboundedly many 1s on $I$ exactly when the coded table has unboundedly many 1s along that tuple of words (3.4, before its induction over the tail).

From here on $\operatorname{Inf}(r)$ means that $r$ has unboundedly many 1s on $I$, and all set quantifiers range over $\mathcal S$. The induction over the tail in 3.4 is the step that needs resumption when $d\ge2$. With one whole word it is replaced by the next paragraph.

*Determinacy.* Consider a payoff $\exists z_1\operatorname{Inf}P(x,y,z_1)$ for A, with $P$ coded in $\mathcal S$. Issue the start for $P$. If Keeper chose A, then for each opponent word the word $z_1$ that Keeper really wrote is a witness. If Keeper chose B, then each pair $(x,z_1)$ occurs in a fresh play. The bit strategy gives the same $y$ each time, and the row is quiet. So the chosen strategy wins the game.

*Comprehension.* Let $P$ be a table coded in $\mathcal S$, giving for each $n$ a causal table $P_n(u)$. Put
$$\theta(n)\ :\Longleftrightarrow\ \exists u\ \operatorname{Inf}P_n(u).$$
We show that $\{n\in I:\theta(n)\}$ is in $\mathcal S$. Use this table on the tracks $x,y,z_1$.

- As long as $y$ shows only zeros, output 1. Let the first 1 of $y$ be at position $n+1$. This announces $n$. Output 1 at that time and the next.
- Side A's bit $x_{n+2}$, which comes after the announcement, is the **answer**.
- *Answer 1.* Let $u$ be the bits of $x$ after the answer. Output the successive bits of $P_n(u)$.
- *Answer 0.* Let $u$ be the bits of $y$ after position $n+2$. Let $q$ be the first position at which $z_1$ has a 1. At time $t$ output 1 if $q$ exists, $q\le t$, and $P_n(u)$ has no 1 at a length in $(q,t']$, where $t'$ is the largest length for which $u$ is available at time $t$. Otherwise output 0. So the output has unboundedly many 1s on $I$ exactly when $q$ exists in $I$ and $P_n(u)$ has no 1 beyond $q$.

*Keeper cannot have chosen B here.* Let B's fixed strategy answer $x=0$. If it never announces a number in $I$, the row is constantly 1 on $I$, which is not quiet. Otherwise it announces some $n\in I$, and it does so for every $x$ that begins with $n+1$ zeros.

- If $\theta(n)$ holds, let $u$ witness it and take $x=0^{n+1}1u$. Then the output follows $P_n(u)$.
- If $\theta(n)$ fails, take $x=0$. Then $u$ is a fixed word, given by B's strategy, and $P_n(u)$ has only boundedly many 1s. Let $z_1$ have its first 1 at a $q\in I$ beyond all of them. This $z_1$ is a Challenger word written right after the bits, so it occurs in a fresh play.

In both cases a row that has to be quiet has unboundedly many 1s. This is a contradiction.

*So Keeper chose A, and its answers are right.* Let $n\in I$ and $y=0^n10\cdots0$.

- If the answer is 1, this $y$ fixes one word $u$, and the row is live. So $u$ witnesses $\theta(n)$.
- If the answer is 0, it is also 0 for every $y$ that begins with $0^n1$. So every $u\in\mathcal S$ occurs. Each time the row is live, so $P_n(u)$ has only boundedly many 1s. So $\theta(n)$ fails.

The function that sends $n$ to the answer is computed inside $M$ from the strategy. Hence its restriction to $I$ is in $\mathcal S$.

*The axioms of $T_1^{+}$.* A $\Sigma^0_1$ formula $\exists m\,\delta(n,m)$ with parameters has the form $\theta$: ignore $u$ and output 1 at time $t$ if a witness $m\le t$ has been verified. So $(I,\mathcal S)$ satisfies $\Sigma^0_1$-comprehension with set parameters, and, with set induction, it satisfies $\mathrm{ACA}_0$. Now the lemma on normal forms is available in $(I,\mathcal S)$, with tables in $\mathcal S$. Apply it with $e$ coding $n$ and the parameters: every $\Sigma^1_1$ formula about $n$ has the form $\theta$. So $(I,\mathcal S)$ satisfies $\Sigma^1_1$-comprehension, and by complements $\Pi^1_1$-comprehension. Apply it with $e$ coding $x,y$ and the parameters: every $\Sigma^1_1$ payoff has the form $\exists z_1\operatorname{Inf}P(x,y,z_1)$. So these games are determined in $(I,\mathcal S)$, and $(I,\mathcal S)$ is a model of $T_1^{+}$.

Since $a<k\in I$ and $D$ is bounded, $(I,\mathcal S)$ also satisfies that no $b$ has $D(a,b)$. This contradicts the assumption. $\square$

**What was withdrawn.** The first version claimed this for $RW^{0}_2$ and for a theory $T_2$ that has $\Pi^1_2$-comprehension in place of $\Pi^1_1$-comprehension. Its proof said that in $\mathrm{ACA}_0$ every $\Pi^1_1$ formula has the form $\forall v\,\exists m\,\delta(n,u{\restriction}m,v{\restriction}m)$ with $v$ a binary word. That is false. By compactness such a formula is $\Sigma^0_1$, and the complement of the halting problem is not. (Kleene's normal form has functions from numbers to numbers in the place of $v$.) By (1) the old table with two words decides only $\Sigma^1_1$ formulas. So the second word bought nothing, and **nothing here shows that $RW^{0}_2$ is stronger than $RW^{0}_1$.** Section 9 shows that it is not.

**Relation to one whole word.** By Corollary 4, $RW^{0}_1$ is $RW_1$. So Proposition 6 is a statement about $RW_1$. It agrees with Theorem 2 of [one-whole-word.md](one-whole-word.md) (a draft), which uses $\mathrm{ACA}_0$ in place of $\Pi^1_1\text{-}\mathrm{CA}_0$ and gets the comprehension from the determinacy. The proof above gets it directly from the game.

**Proposition 6′ (rests on a draft).** Assume Theorem 3(c) of [one-whole-word.md](one-whole-word.md): $T_1^{+}$ proves that every set of numbers has a sharp. Then $T_1^{+}$ proves $\Pi^1_2$-comprehension with set parameters. So the statement that was withdrawn is true as well, already with $RW^{0}_1$ in place of $RW^{0}_2$.

*Proof.* (The argument is from finding 1 of [report a](../../../reviews/rw-fewer-replay-points/review-a.md). A reader of the other note found it too: finding 8 of [that report](../../../reviews/rw-one-whole-word/review-b.md).) Work in $T_1^{+}$. Let $\varphi(n)\equiv\exists X\,\psi(n,X,a)$ with $\psi$ a $\Pi^1_1$ formula. So $\psi(n,X,a)$ says that a certain tree $T(n,X,a)$ of finite sequences of numbers, computed from $n,X,a$, has no infinite path. From the sharp of $a$ one gets unboundedly many countable ordinals $\iota$, the Silver indiscernibles of $L[a]$, such that $L_\iota[a]$ satisfies ZFC, and $L_\iota[a]$ is an elementary submodel of $L_{\iota'}[a]$ when $\iota<\iota'$. Let $\iota$ be the first. I claim
$$\varphi(n)\iff L_\iota[a]\models\varphi(n).$$
The right side is arithmetical in a code of $L_\iota[a]$ with its satisfaction relation, so the claim gives the set $\{n:\varphi(n)\}$.

- *From right to left.* Let $X\in L_\iota[a]$ be a witness there. Then $T(n,X,a)$ has a rank function in $L_\iota[a]$, since that is a model of ZFC. So it really has no infinite path, and $\varphi(n)$ holds.
- *From left to right.* Let $X$ be a witness. Then $T(n,X,a)$ has a rank function into some countable ordinal $\lambda$. Take an indiscernible $\iota'>\lambda$. In $L_{\iota'}[a]$ let $S$ be the tree of finite attempts to build a set $X'$ together with a rank function from $T(n,X',a)$ into $\lambda$. $S$ has an infinite path, given by $X$. If $S$ had none in $L_{\iota'}[a]$, that model would contain a rank function for $S$, and $S$ would have no path at all. So $L_{\iota'}[a]$ contains such an $X'$ with its rank function, and satisfies $\varphi(n)$. By elementarity so does $L_\iota[a]$. $\square$

**Against ZFC (rests on the same draft).** $RW^{0}$ implies $RW^{0}_1$, which is $RW_1$. Corollary 4 of [one-whole-word.md](one-whole-word.md) says that $\mathrm{PA}+RW_1$ proves Con(ZFC). If that holds, then ZFC does not prove $RW^{0}$, unless ZFC is inconsistent.

**Where the argument stops.** The trick is that the public bit strategy is itself permanent. A word written in the bit part comes back unchanged in every fresh play against the same opponent bits. So it can serve as a saved witness, for one set quantifier. A second quantifier over binary words is free, by (1), and brings nothing. The first real obstacle is a $\Sigma^1_2$ condition $\exists u\,\forall f\,\exists m\,\delta$, where $f$ runs over functions. Code $f$ by a binary word $v$. For the true instances side A has to name, **after** $v$ is written, a number $q$ such that either $v$ has no 1 beyond $q$, so that it codes no function, or some $m\le q$ is good for $v$. This needs a third whole word. If Keeper has side B and the announced instance is true, the Challenger gives $u$ in the bits, Keeper writes $v$, and the Challenger must name $q$ **at once**. Which $q$ is right depends on the cut $I$, and hence on rounds still to come, since $v$ can have further 1s beyond $I$. On a second visit Keeper may write a different $v$. With resumption before the Challenger word, all $q$ are tried against the same $v$. The same obstacle meets determinacy for payoffs with three alternating words. I found no way around it, and no proof that there is none. It is an obstacle to this direct proof. By Proposition 6′, comprehension for $\Sigma^1_2$ formulas may come by another road. For determinacy beyond $\Sigma^1_1$ payoffs I know of none.

## 6. The equivalent forms: nothing becomes shorter there

**Finite pile.** In [FP](../../../principles/fp.md) a tuple that the Challenger removes gets a set $S$ from Builder, and it does not return to the pile. So Builder is asked only once at each tuple, while the Challenger can branch to every member of $S$. Each offer is followed by a Challenger choice, and the pile holds just the positions that result from these choices. FP therefore already has the restricted form. The counterpart of the unrestricted rule would be a longer statement:

> FP$^{+}$: as FP, but a tuple that has once been in the pile may be taken again and again. Each time, if it is shorter than $d$, Builder chooses a set $S$ for it, possibly a new one. All sets ever chosen and all recorded tuples are tested.

**Proposition 7.** PA proves, for the same $d,k,N$ and each coloring: Builder wins FP if and only if Builder wins FP$^{+}$.

*Proof.* Let Builder win FP$^{+}$. In FP Builder follows that strategy. If the pile empties before $k$ turns, imagine that the Challenger goes on to take the empty tuple until turn $k$. The scale $t$ obtained at the end passes all tests, in particular those that belong to FP. Conversely let Builder win FP. In FP$^{+}$ Builder answers a tuple taken for the first time by the FP strategy, and repeats the old set at a tuple taken again. A repeated turn adds no new test. After $k$ turns at most $k$ distinct tuples have been taken, in an order that is legal in FP. If that play of FP is not finished, continue it in imagination with arbitrary legal moves. Its final scale passes all tests so far. $\square$

**Extremal trees.** In [ET](../../../principles/et.md) each internal vertex of a tree has one set of children. So the statement contains no second visit to a Builder choice that could be removed. Here too the restricted rule is already built in.

The simplification therefore helps only the game RW itself and the form Q, by the wording of section 3.

## 7. A finite check

The script [check-fewer-replay-points.py](check-fewer-replay-points.py) computes by exact minimax who wins under $R$, $R^{-}$, $R^{c}$ and $R^{0}$. It covers only boards whose output depends on nothing but the first bit of each whole word. On such boards the starts and the bit strategies have no effect, so it does not test the bit part or $R^{+}$. It ran for 24 seconds. It tried all boards of this kind for $(d,k,N)=(1,3,8)$, $(2,3,6)$ and $(2,3,7)$, which are 256, 256 and 4096 boards up to output bits that are never inspected, and 9300 random boards for $(2,3,8)$, $(2,4,9)$, $(3,3,8)$ and $(4,3,7)$.

- $R$, $R^{-}$ and $R^{c}$ had the same winner on every board tried. For $d=1$, $R^{0}$ agreed with them.
- Keeper won under $R^{0}$ and lost under $R$ on 28 of the 4096 boards for $(2,3,7)$, and on none of the 256 for $(2,3,6)$. The board of Proposition 5 is the example it printed.

Each reader also wrote a separate program for random small boards that read starts and bits too, so that the bit part and $R^{+}$ are tested ([report a](../../../reviews/rw-fewer-replay-points/review-a.md), [report b](../../../reviews/rw-fewer-replay-points/review-b.md)). The rules $R^{+},R,R^{-},R^{c}$ always had the same winner. Those programs are not kept here.

After the readings the script got a second part, for section 9.

- It tests facts (a) and (b) there on 400 random causal maps with $N=6$.
- It plays the Keeper strategy from the proof of Theorem 8 against every line of play of the Challenger, on random boards that read only first bits: 637 boards for $(d,k,N)=(2,3,13)$, 235 for $(2,3,15)$ and 29 for $(4,3,14)$. These are the boards, out of 1000, 300 and 60, on which Keeper wins the contest with one word less. In all 47,824 completed contests every inspection succeeded.

The proofs do not rest on these checks.

## 8. What is not shown

- **$RW^{0}$ against $RW$: open.** Neither an implication $RW^{0}\to RW$ over PA nor a proof that it fails is given. Proposition 5 is about one board at one size.
- **$RW^{0}$ against ZFC.** That ZFC does not prove $RW^{0}$ is claimed only as a draft, through [one-whole-word.md](one-whole-word.md). See section 5.
- **Smallest open sub-question.** Does PA prove $RW^{0}_3\to RW_3$? For one and two whole words the answer is yes: Corollary 4 for $d=1$, and Corollary 9 (a draft) for $d=2$. The first version asked the question for $d=2$.
- **$\Pi^1_2$-comprehension in the cut.** It is proved only under the assumption of Proposition 6′.
- Nothing is added to the evidence for RW, and none of its bounds is improved. They pass to $RW^{-}$ with the lower of their present status and that of Theorem 1. The bound Con(ZFC with one Woodin cardinal) is still a draft.
- The variant in which a resumed Challenger word must **differ** from the old one is not treated.
- It is not checked whether the reduction of RW to Q in the audit, or the steps to FP and ET, work for the rule $R^{0}$.
- No Lean file covers this note.

## 9. The last word of an even depth costs nothing

Status: checked by a second reader (report c). This section was added after the first two readings. Both readers had remarked that the last quantifier at $d=2$ disappears by compactness, and had asked whether this helps with $RW^{0}_2\to RW_2$. It does. The idea is (1) of section 5, made finite. The Lean work already uses the same saving for infinite games: its [notes on towers](../../../lean/replay-windows/TOWERS.md) say that one projection is saved at even depth. I did not find the finite statement in this repository.

Write $Q(d,k,N)$ when Keeper wins the registration contest of [the audit, section 2.1](replay-windows-audit.md#21-remove-the-feedback-rule-altogether) with $d$ whole words, $k$ rounds and word length $N$.

**Theorem 8.** PA proves, for all $m\ge1$, $k\ge1$ and $N>2k$: $\;Q(2m-1,2k,N)\to Q(2m,k,N)$.

**Corollary 9.** PA proves $RW_{2m-1}\leftrightarrow RW_{2m}$ for all $m\ge1$. It also proves that $RW_1$, $RW_2$, $RW^{0}_1$ and $RW^{0}_2$ are equivalent.

*Proof of the corollary.* Theorem 8 gives $Q_{2m-1}\to Q_{2m}$, and the audit gives $Q_d\leftrightarrow RW_d$ over PA for every $d$. The direction $RW_{2m}\to RW_{2m-1}$ holds by ignoring the last word. For the second sentence use $RW_2\to RW^{0}_2\to RW^{0}_1\to RW_1\to RW_2$. The first two steps are in section 5 under "Lower end", the third is Corollary 4. $\square$

*Flashes.* Let $d=2m$, and let $P(x,y,z_1,\ldots,z_d)$ be a causal table. Write $w=(x,y,z_1,\ldots,z_{d-1})$ and $v=z_d$. Put $e_0=0$. Let $e_{i+1}$ be the least $L$ with $e_i<L\le N$ such that every binary word $v$ of length $L$ gives $P(w,v)$ a 1 at some position in $(e_i,L]$. Stop when there is no such $L$. Let $P'(w)$ be the row with 1s exactly at $e_1,e_2,\ldots$; call these the flashes. Whether $t$ is a flash depends only on the first $t$ bits of the words in $w$. So $P'$ is a causal table with one whole word less.

- (a) For every $v$ the row $P(w,v)$ has a 1 in each interval $(e_i,e_{i+1}]$. This is the definition.
- (b) For every $s\le N$ there is a word $v=v(w,s)$ with the following property. If $s\le s'\le N$ and $P'(w)$ has no 1 in $(s,s']$, then $P(w,v)$ has no 1 in $(s,s']$. Proof: let $e_i$ be the last of $e_0,e_1,\ldots$ that is at most $s$. Let $L=e_{i+1}-1$ if $e_{i+1}$ exists, and $L=N$ otherwise. If $L=e_i$ there is nothing to show. Otherwise $L$ did not qualify as $e_{i+1}$, so some $v$ of length $L$ gives no 1 in $(e_i,L]$. Extend it to length $N$. If $P'(w)$ has no 1 in $(s,s']$, then $s'\le L$.

*Proof of Theorem 8.* Side A writes the words with odd index, so $z_d$ belongs to side B. Let Keeper have a winning strategy in the **small contest**, with $d-1$ words, $2k$ rounds, cuts $s_0=2k<s_1<\cdots<s_{2k}$. Keeper plays the **large contest**, with $d$ words, $k$ rounds and cuts $t_0=k$, $t_j=s_{2j}$, and runs the small one in imagination. Round $j$ of the large contest uses rounds $2j-1$ and $2j$ of the small one. Every play of the large contest has a **partner**, a play of the small contest with the partner registration, the same bits and the same words $z_1,\ldots,z_{d-1}$.

1. *Registration.* When Challenger registers $P$, register $P'$ in round $2j-1$ of the small contest. Take its side and bit strategy for $P$.
2. *A play that is fresh or resumed before some $z_i$ with $i<d$.* Do the same in the small contest. If a play is resumed, resume its partner at the same place. Copy Challenger's moves, and take Keeper's words from the small strategy, up to $z_{d-1}$. Now the partner is complete. Let the small strategy choose the cut $s_{2j-1}$. Then $z_d$ is written in the large contest. If the side is A, Challenger writes it. If the side is B, Keeper writes $v(w,s_{2j-1})$.
3. *A play that is resumed just before $z_d$.* The partner of the old play is also the partner of the new one. In round $2j-1$ of the small contest make an arbitrary legal play. If the side is B, Keeper writes the old word $z_d$ again. If the side is A, Challenger writes any word.
4. *Second round.* In round $2j$ of the small contest make an arbitrary registration and an arbitrary legal play. Let the small strategy choose $s_{2j}$, and put $t_j=s_{2j}$.

*The inspections succeed.* Take a row of the large contest born in round $j$, and a later round $j'>j$. Its partner was born in a round $r\le2j-1$ of the small contest. So the partner's row is inspected in all rounds after $r$, and in particular in rounds $2j'-1$ and $2j'$.

- *Side A.* The partner's row has a flash in $(s_{2j'-2},s_{2j'-1}]$ and another in $(s_{2j'-1},s_{2j'}]$. Call the first $e_i$. Then $e_{i+1}$ exists and is at most $s_{2j'}$. By (a) the large row has a 1 in $(e_i,e_{i+1}]$, whatever $z_d$ is. This interval lies in $(t_{j'-1},t_{j'}]$.
- *Side B.* The partner's row has no flash in $(s_r,s_{2k}]$. The word $z_d$ is $v(w,s_r)$, also when it was repeated in step 3. By (b), with $s=s_r$ and $s'=s_{2k}$, the large row has no 1 in $(s_r,s_{2k}]$. This contains $(t_{j'-1},t_{j'}]$, since $t_{j'-1}\ge t_j=s_{2j}>s_r$.

So Keeper wins the large contest. Flashes, $v(w,s)$ and the simulation are bounded searches, uniform in $m,k,N$. The argument is an induction on rounds and, inside a round, on moves, as in section 2. So it is a proof in PA. $\square$

**Why the last word must belong to B.** Fact (a) says that one row $P'(w)$ gives a 1 for all $v$ at once. If side A wrote the last word, the condition would be $\exists v\,\operatorname{Inf}$, and compactness does not remove that quantifier. So nothing is said about $RW_{2m}\to RW_{2m+1}$.

**What follows for the bounds.** Whatever is proved about $RW_1$ holds for $RW_2$, with the lower of the two statuses. So the two bounds in [one-whole-word.md](one-whole-word.md), which are drafts, also hold for $RW_2$ as drafts. In particular a lower bound from a Woodin cardinal cannot be expected at $d=2$: ZFC with "every real has a sharp" proves $RW_2$, if Theorem 1(b) there and Theorem 8 are right.

## 10. Changes after review

The two reports read the same text. Its SHA-256 began with a01c0d555a6f. Every finding is listed, with the answer.

1. **False normal form in the proof of Proposition 6** (a1, b1). Both readers are right. The false sentence is removed, and section 5 explains it under "What was withdrawn". The statement with $\Pi^1_2$-comprehension is withdrawn as a result of that proof. Proposition 6 now has $\Pi^1_1$-comprehension, as both readers proposed. It is proved with one whole word, as report b proposed, and the coding of functions by binary words is written out in a lemma. Report a also sketched how to get the old statement back from a draft on sharps. That argument is now Proposition 6′, with its assumption in the statement. Report b left the old statement open. It stays open for anyone who does not accept that assumption.
2. **Two words give no more than one** (a1, b1). Said in section 5. Section 9 now proves it for the principles themselves.
3. **"Where the argument stops" put the obstacle in the wrong place** (a2, b1). Rewritten. The obstacle is a number that must be named after a function has been given. This takes a third whole word.
4. **$RW^{0}$ against ZFC** (a3). Section 5 now points to one-whole-word.md, with its status.
5. **The sub-question at $d=2$** (a3, b4). The remark on the payoff is (1) of section 5. It led to Theorem 8, which answers the question with yes, as a draft. The open question is now the one for $d=3$.
6. **The status of bounds for $RW^{-}$** (a4). Corrected in sections 2 and 8.
7. **The induction inside a round** (a5, b2). Written out in section 2 as the statement $S'(r,m)$. This is the only change in the proof of Theorem 1.
8. **"The same proof" for Q** (b3). Now "for the same $d,k,N$", with the reason.
9. **The name of the rule in the script** (a6). The comment now says $R^{c}$.
10. **"Considerable strength" in the opening answer** (b1). Replaced by what is proved.

Findings on Theorem 1, its corollaries, Proposition 5 and Proposition 7: none beyond 6, 7 and 8. No statement among them changed.
