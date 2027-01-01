> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-three-colors, commit 640fcc1b1ecb, path jobs/2026-12-27-rw-three-colors/WOODINS.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The claim in section 4 ("A direct compactness argument") that ZFC with infinitely many Woodin cardinals proves Three Questions, by way of projective determinacy, is checked by a second reader (Claude, claude-opus-5-6), assuming the published Martin–Steel theorem. Changes at import: 2 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-three-questions-upper-woodin-summary.md](../../../reviews/2026-12-31-claude-three-questions-upper-woodin-summary.md), for that claim only.

# How Three Questions comes from Woodin cardinals

28 December 2026 · [Finite statements](STATEMENTS.md) · [Reductions](QUESTIONS.md) · [Replay Windows][rw]

**Three Questions is the formulation where I can most clearly see the Woodin connection.** The players build the matrix by rows. The referee judges it by columns. To see what this buys, let each row be infinitely long.

## 1. Three Questions as a game of changing one's mind

Imagine a referee watching the matrix being revealed column by column. The referee provisionally declares Even the winner. Every time another question becomes settled, the referee switches the verdict. If two questions settle together, the verdict stays the same.

Thus the referee changes its mind at most three times. This gives an equivalent finite question.

> For every $k\ge1$, is there an $n\ge1$ such that, given any referee who starts with Even and changes its mind at most three times, you can choose a side and play so that, at some common column of yours, the referee declares you the winner in every play?

Use the [same rules for the $k$ plays and the public row strategies](STATEMENTS.md#common-rules). The referee is a single public rule. Its verdict at $t$ depends only on the first $t$ columns of the current matrix. The bound on changes holds along each possible matrix. Require $1\le t<2n$.

Why exclude the last column? In Three Questions all three answers are settled there, so the verdict is Odd at an even column. It can never win. Conversely, given a referee, count the changes through each proper prefix, starting at zero, and set the count to three at the end. This is a nondecreasing profile in $\{0,1,2,3\}$. The [realization lemma](QUESTIONS.md#why-the-reformulation-is-exact) supplies three actual questions with exactly these settled counts.

## 2. Take the infinite version

Play a single matrix with $k$ rows, each infinitely long. Players alternate writing bits, completing each infinite row before starting the next. Odd starts each row. There are no strategy announcements or repeated plays.

The winner is whoever the referee eventually declares the winner. This is well-defined because the referee changes its mind only finitely often.

**Determinacy of these games for all finite $k$ is equivalent to projective determinacy (PD).** Here is a paper argument. The related classical result for clopen games of length $\omega\cdot k$ is recorded by [Aguilera, Müller and Schlicht, Theorem 2.1](https://arxiv.org/pdf/2011.04947#page=2).

An arbitrary projective payoff for an infinite bit game can be put in the form

$$
\exists z_1\ \forall z_2\ \exists z_3\cdots \mathcal Q_d z_d\
\forall m\ \exists t>m\quad P(x,y,z_1,\ldots,z_d)_t=1,
$$

where the $z_i$ are binary reals and output bit $t$ of $P$ uses only the first $t$ input columns. This is the [recurrence test in the registration game][num]. To see the normal form, write a projective set using real quantifiers over a Borel relation. Express the Borel relation as a projection of a $G_\delta$ relation on binary reals, adding an existential real if needed. For a countable intersection of open conditions, emit a 1 whenever the input prefix verifies a longer initial list of conditions, checking at most the first $t$ at step $t$. Infinitely many 1s mean that every condition holds.

Now realize this payoff using rows.

- **First row.** The players play the original bit game, producing $x,y$.
- **Next $d$ rows.** Each row implements one real quantifier. Only Odd's bits matter on an existential row and only Even's on a universal row.
- **Last row.** Even can challenge the assertion that the output of $P$ contains infinitely many ones.

The referee follows four instructions.

1. Start with Even.
2. At column 1 switch to Odd.
3. If Even writes a first 1 in the last row, switch to Even at that column $m$.
4. Switch back to Odd at the first $t>m$ with $P_t=1$.

That's it. Three changes of mind. If the output flashes infinitely often, Odd wins regardless of the challenge. If it flashes finitely often, Even has already seen all the data rows and can challenge beyond the last flash. Declining to challenge leaves Odd the winner.

Working backwards through the quantifier rows now gives precisely the original payoff. A winning strategy in the longer game therefore wins the original game on its first row.

Conversely, the eventual verdict is Borel in the completed rows. Work backwards one row at a time. The assertion that Odd can win the next row has the form “there exists a strategy such that every compatible play wins.” Both the strategy for that row and a play can be coded by reals. The resulting payoff on the earlier rows is still projective, so PD determines each successive game.

## 3. Where the Woodins enter

In the Martin–Steel proof of projective determinacy, a crucial operation is **taking the complement of a projection while recovering a homogeneous tree representation**. Woodin cardinals enable this step. Iteration takes the proof through the projective hierarchy. See [Martin, *Determinacy of Infinitely Long Games*, chapter 8][martin] and [*Large Cardinals, Inner Models and Determinacy*, pp. 27–28][lectures].

What is a complemented projection?

$$
A(x)\iff\neg\exists y\ B(x,y).
$$

In the game, give the other player a whole row to write. You must defeat every choice of that row.

| Set-theoretic operation | Game interpretation |
|---|---|
| Projection | Give a player an entire real to choose |
| Complementation | Exchange which side wants the condition |
| Iterated complemented projections | Successive rows with alternating effective ownership |
| Homogeneous tree representation | Structure sufficient to establish a winning strategy |
| Infinitely many Woodins | Determinacy through arbitrarily many finite stages of this construction |

**The number of rows is where I would look for the large-cardinal hierarchy.** The three changes of mind provide an expressive enough terminal condition. The argument identifies an operation that uses Woodins in the classical proof. It gives no one-to-one count of rows and Woodins.

## 4. Why the finite version looks the way it does

In the infinite game, a winning strategy guarantees that on every compatible play the referee eventually settles on your side.

**Given any finite collection of compatible plays, there is a common column beyond which the referee agrees that you won all of them.** Just take the maximum of their stabilization times.

This is the phenomenon Three Questions finitizes. Repeated plays supply the finite collection. Binding row strategies let several continuations test the same earlier decisions. The common column witnesses simultaneous correctness. Choosing a side corresponds to determinacy.

### A direct compactness argument

Fix $k$. Suppose there were counterexamples at arbitrarily large even widths. At each width choose a losing instance for the player who chooses a side, together with an opponent's winning strategy in that finite contest. Pass to a subsequence of increasing widths on which the referees eventually agree on every fixed finite column prefix. Their limit still changes its mind at most three times on each matrix, since four changes would have a finite witness.

Choose a winning side and strategy in the limiting infinite game. Use that side throughout the finite contests. Proceed through their $k$ plays, one row at a time.

At each row, the preceding rows of the current play have limits along the subsequence already chosen. Announce the finite truncations of the infinite strategy for the next row at that limiting history. If two limiting histories differ, their finite versions eventually differ too. Discard finitely many widths to ensure this. If the limiting histories agree, the same infinite row strategy supplies both announcements. Thus all earlier commitments are respected. Let the finite opponents complete that row and pass to a subsequence on which it converges bit by bit.

After $k^2$ such steps the $k$ limiting plays all follow the infinite winning strategy. Choose a common column of its side's parity after every verdict has stabilized. At sufficiently large remaining widths the column is interior, the plays agree with their limits through it, and the referees give the same verdicts. This contradicts the finite opponents' wins.

This gives a direct upper argument for Three Questions. The equivalence with PD above concerns the **infinite** games. The [finite RW bounds][rw] and their qualifications remain separate. This note gives a paper argument for the referee presentation.

## 5. Which formulation shows what?

| Formulation | What it makes most visible |
|---|---|
| [Three Questions](STATEMENTS.md) with the changing referee | The infinite determinacy phenomenon being finitized |
| [Registration game $Q$][num] | The real quantifiers and recurrence condition |
| [Original Replay Windows][rw] | The replay and common inspections used in the lower bound |
| [Irrelevant Arguments](STATEMENTS.md) | The elementary Boolean structure of the problem |
| [Arithmetic and Fourier formulations](PRECISION.md) | Connections to other finite mathematics |

If I were explaining why someone thinking about Woodin cardinals might arrive at this finite problem, I'd start with the referee. The order in which the players make their decisions and the order in which the outcome becomes knowable are radically different. **You play by rows and judge by columns.**

[rw]: ../replay-windows/README.md
[num]: ../replay-windows/numerical-finitization.md
[martin]: https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=420
[lectures]: https://people.maths.bris.ac.uk/~mapdw/tutor2.pdf#page=28
