> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-three-colors, commit 640fcc1b1ecb, path jobs/2026-12-27-rw-three-colors/STATEMENTS.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Three Questions and Irrelevant Arguments

Each version asks the following question separately.

> For every positive integer $k$, is there a positive integer $n$ such that, for every choice of the specified functions, you have a winning strategy?

## Common rules

The functions are public. Choose Odd or Even once for the whole game.

Play $k$ times. In each play, you and your opponent fill a fresh binary $k\times 2n$ matrix row by row, from left to right. Odd writes the odd-numbered columns and Even the even-numbered columns, starting at column 1.

Before starting a row, look at the complete rows above it in the current matrix. The first time you see this ordered sequence, **announce your strategy for the next row**. It specifies your bit at each of your turns as a function of the preceding bits in that row. You may use the entire game history when choosing the strategy. You must reuse it whenever the same sequence of rows recurs. The empty sequence counts, so your first-row strategy is common to all plays.

Let $M=\{0,1\}^{k\times 2n}$. For $X\in M$, let $C_t(X)$ consist of **all** matrices in $M$ agreeing with $X$ in the first $t$ columns, including those incompatible with your strategy.

You win if, after all plays, you can choose **one column** $t\in\{1,\ldots,2n\}$ of your parity such that the score below has your parity for **every** matrix $X$ played.

## Version 1 — Three Questions

Given three functions $f_1,f_2,f_3:M\to\{0,1\}$, score the number of questions settled by the first $t$ columns of $X$. That is, count the indices $i\in\{1,2,3\}$ for which $f_i$ is constant on $C_t(X)$.

## Version 2 — Irrelevant Arguments

Given one function $f:M\to\{0,1\}$, score the number of rows that $f$ ignores once the first $t$ columns of $X$ are fixed. Count row $i$ if $f(Y)=f(Z)$ for every pair $Y,Z\in C_t(X)$ agreeing outside row $i$.

## Example

Take $k=3$ and $n=2$. Choose Odd and write 1 in the first column of the first two rows and 0 in the first column of the third. Always write 0 in column 3.

- **Three Questions.** Ask for the parity of column 1, the parity of column 4, and whether column 4 has a majority of ones. Column 1 settles exactly the first question.
- **Irrelevant Arguments.** Take the parity of the last bits of the rows that start with 1. After column 1, exactly the third row is irrelevant.

In both examples $t=1$ works in every play.

## Symmetry and proofs

Either version can also be asked with every function required to be invariant under permutations of the rows. The order of play and the rule for reusing strategies stay the same.

The [finite reductions](QUESTIONS.md) and [symmetry argument](SYMMETRY.md) give paper proofs that all four statements are equivalent over PA to the diagonal Replay Windows principle.
