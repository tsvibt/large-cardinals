# Report: Replay Windows with the scale chosen last, and the version that scores at once

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/rw/choose-scale-last/README.md` and `results/program/quantifier-tradeoffs/RW.md` at commit 52d517c586dd. The file name keeps the date of the batch. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version), for both files
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes
claim: over PA, RW is equivalent to the integer game with one computable four-coloring and a precision and parity chosen before play, and to the pile game on all natural numbers with the scale chosen after play; the pile game in which every full tuple is scored as soon as it enters the pile is false, already in dimension two with two removals
verdict: holds as written

No error, no gap, five minor points. Status lines, proofs and principle pages are untouched.

## The claim as I understood it

All colorings are computable, with at most four colors, on tuples of natural numbers. The class of a tuple modulo $2^t$ is taken coordinate by coordinate.

- **Integer game (I).** For every $k\ge3$ and every coloring of $\mathbb N^k$ there are $n\ge1$ and a parity $p$, fixed before play, with which you win. You build $k$ samples of length $k$ modulo $4^n$. For each new prefix you offer a maximal set of residues whose differences all have 2-adic valuation of parity $p$. A repeated prefix gets the same offer. You win if one $t$ of parity $p$ with $0<t<2n$ gives every sample a class with a number of colors of parity $p$.
- **Pile game (P).** For every $d\ge1$, every number of turns and every coloring of $\mathbb N^d$ you win the following. The opponent removes tuples from a pile. For each short one you add all its extensions by a nonempty finite set $S$ that you choose. At the end you need one $t\ge1$. Each $S$ must split at bit index $i<t$ exactly when $t-i$ is even. Each full tuple that was removed must have a class modulo $2^t$ with a number of colors of the parity of $t$.
- **Equivalence.** PA proves that RW, I and P are equivalent as whole sentences. The parameters change along the way.
- **Refutation.** Change P so that the color condition applies to every full tuple that enters the pile. Then one computable coloring of pairs defeats every strategy with two removals.

## Read

- Both files named above, in full, and `principles/fp.md`.
- `results/rw/three-questions/MATRIX.md`, sections 1 to 3 in full. Only the game $V_4$ and its upper reduction in section 2 are needed here.
- `results/rw/three-questions/UNIFORM.md`, the parts "From registration to uniform offers" and "From one coloring back to feedback".
- `results/rw/replay-windows/replay-windows-audit.md`, sections 2.1 to 2.4, and the statement of RW in `principles/rw.md`.

After reaching my verdict I read the top of the earlier [summary on other equivalent forms](2026-12-31-claude-rw-equivalent-forms-summary.md). I did not look at any other report on the present claim.

## Checked

**Pile game from the integer game.** One simulated sample per removal is enough, because the prefixes of a removed tuple were offered before. An offer of size $2^n$ must split at every index of parity $p$ below $2n$, above every occupied prefix. So every $t<2n$ of parity $p$ meets the set condition on every set played. Ignoring the added coordinates does not change a number of colors.

**Integer game from the pile game.** This is the step where a hidden guess of the final scale could enter. It does not.

- The strategy has a finite tree of plays, so one $2n$ exceeds all final scales. It depends only on the coloring and the strategy, and is known before play.
- Whether a set meets one or two classes modulo 2 fixes the parity of all its admissible lengths. Any finished continuation gives a length that is admissible for the root set and for the new set. So one parity $p$ serves every set.
- $j$ is the largest admissible length of $S$ below $2n$. It depends on $S$ alone. Each later final scale is admissible for $S$ and below $2n$, so it is at most $j$. Hence the representative is right at every possible final scale.
- The extension splits exactly at the $n$ indices of parity $p$, so it is a legal offer of size $2^n$.
- Different real prefixes may share a pile prefix, but equal real prefixes never separate. The budget $k(k+1)$ covers $k$ paths with $k+1$ prefixes each. If the pile runs out, everything needed is already stored.

**Integer game from RW.** The theorem used is $V_4(k,k,n)$, for some $n$ that serves all colorings. Actual numbers of colors are weakly decreasing in depth. The value 1 at depth $2n$ makes that column fail for Even, which gives $t<2n$. I followed the source of $V_4$ back to RW through uniform offers and the registration game, and found no failure.

**RW from the integer game.**

- *The counts.* Each count is determined at its depth and weakly decreasing. The output bit $w_i$ is needed only from scale $i+1$, which allows for the tag on word 1 and the shift on word 3 under claim B.
- *The coloring.* The cyclic rule gives exactly the prescribed numbers on integer tuples. The first color of a node is kept by adding zeros, and each of its at most four colors starts some child. The coloring is primitive recursive.
- *Even is impossible.* Under opposite claims each track is fixed on one path and free on the other. The candidates $t=2j$ have $j\le n-1$, so only the first $n-2$ output bits matter. These are identical on both paths, and the two counts have opposite parity.
- *Odd gives a strategy.* I checked the initial deletions, $m=n-2>r$, the strategies read from word 3, the bound from a new quiet row, the forced late test for older live rows, and the invariant $p+1\le j$ after each advance. The marker $b=p+1$ always fits. Older live rows hit and older quiet rows miss.
- *The cost.* The sum is $2(r+1)+3r+\binom r2\le k$. The $r+5$ words used fit in dimension $k$.
- *One coloring for all widths.* The board in the audit does not mention its length, so its restriction to each length is the board for that length. A win on this board for every $r$ gives the registration game and then RW. I rechecked the forced jumps and the covering of slots there.

**Base theory and quantifiers.** Every strategy is a finite object. Every induction is on a finite budget or a finite table. A true table of colors for one computable coloring is a finite piece of a $\Sigma_1$ set, and PA has it. The $\Pi^0_3$ form is right, including the clause for programs that fail.

**The tiling form.** Both directions hold. The product of the two polynomials vanishes at the chosen root of unity, and only the factor from $S$ can vanish there. The size of $S$ modulo $2^t$ leaves no room for an extra split.

**The refutation.** Let $b$ be the index of the first 1 among the even positions of the second coordinate.

- At $t=1$ the count is 4. At even $t\ge2$ it is 3 or 1. All of these have the wrong parity.
- At $t=2j+1\ge3$ the count is 3, 2 or 1 as $b>j$, $b=j$ or $b<j$.
- A set that is admissible at $t=2j+1$ splits exactly at positions $2,4,\dots,2j$, above every occupied prefix. So some member has zeros at the first $j-1$ of these positions and a 1 at position $2j$. Its count is 2, which is even.

After the root and any child are removed, all members of the second set score. So no $t$ works, whatever was played. The first coordinate and the first set play no part. This is a full refutation, and PA proves it.

**The other simplifications.** The singleton strategy when required splits are dropped is correct. So is the argument for three colors with $t\in\{1,2,3\}$. The counterexample to offers fixed in advance, at the end of `RW.md`, is also correct, in the finite and the infinite form.

**Small computations, with my own script.** I did not run `check.py`.

- For the refuting coloring, the numbers of colors on all classes modulo $2^t$, $t\le6$, agree with the prescription. They were counted on pairs below 128.
- For all 65,535 nonempty subsets of $[0,16)$ and $t\le6$, there are 1,554 admissible pairs of set and scale. None wins when all members score.
- The three forms of the set condition agree on all 262,140 cases with $t\le4$. There are 1,410 sets with an admissible scale there. Both numbers match the note.
- The extension step passed on 3,000 random sets. The table of counts passed on 20,000 random rows, with opposite parities for opposite claims. The counterexample with fixed offers passed for $2\le n\le8$.

## Not checked

- No formal derivation in PA was written out. I checked that the arguments are finite and uniform.
- The Lean file cited in `UNIFORM.md` was not opened. It is not needed, since section 2 of the audit gives the comparison used here.
- Nothing about Woodin cardinals, and none of the bounds taken over from RW.
- No theorem from outside the repository carries any step here, so no web search was made. Claims about prior work were not checked.

## Findings

All five are minor. None affects the truth of a step.

1. Place: `choose-scale-last/README.md`, "Where simplification stops", third bullet, last sentence.
   Problem: minor. It says that the same example works in dimension three, without giving a number of removals. Two removals, the number set at the start of the bullet, do not suffice. After them only tuples of length at most two have entered the pile, so nothing scores.
   Repair: say "with three removals".
2. Place: the same bullet, first sentence.
   Problem: minor. The refuted statement is not written out. The reader must infer that the set condition stays and that the color condition covers every full tuple that ever entered the pile.
   Repair: one sentence with the changed condition 2.
3. Place: `choose-scale-last/README.md`, "From the previous game", "For a complete tuple simply pad it".
   Problem: minor. The added coordinates cannot be arbitrary numbers. They must be chosen from the simulated offers, as for short tuples.
   Repair: "complete the simulated play arbitrarily".
4. Place: `quantifier-tradeoffs/RW.md`, "Why the reverse needs a construction", ordinary branch.
   Problem: minor. The number $b$ of leading zeros has no stated value when the track has no 1. On the infinite tree this happens for every tuple whose track is zero. The value must be infinity, as in the auxiliary branch. Then $E_j$ is always true and $H_j$ always false, and the counts stay valid.
   Repair: add "default infinity".
5. Place: `quantifier-tradeoffs/RW.md`, "Finite RW implies the question".
   Problem: minor. The actual numbers of colors are used as a finite table. Inside PA this table exists by bounded $\Sigma_1$ comprehension, since membership in a palette is only an existential fact. The text does not say so at this step.
   Repair: one clause.

## What the result depends on

- The upper reduction to $V_4$ in [MATRIX.md](../results/rw/three-questions/MATRIX.md) and [UNIFORM.md](../results/rw/three-questions/UNIFORM.md). It is marked there as checked by a second reader as a step toward three other equivalences. I reread it for this report.
- Section 2 of the [Replay Windows audit](../results/rw/replay-windows/replay-windows-audit.md), for RW and its registration form, and for the one board used in the reverse direction. I reread it too.
- The refutation depends on nothing else in the repository.

## Confidence

About 97 percent for the equivalence, and above 99 percent for the refutation. The equivalence rests on a long chain of simulations, and the budgets and offsets were checked by hand. My view would change if someone showed one of these: a continuing history whose final scale exceeds the projection length $j$; a scale in the ordinary branch that needs an output bit not yet visible; or a board family in the audit that changes with its length. For the refutation, only a different reading of the scoring rule could change it.
