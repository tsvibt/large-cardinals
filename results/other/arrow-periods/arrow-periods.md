> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/arrow-periods.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: open. Changes at import: none. Not peer reviewed.

# Reverse the arrows, then toggle the two-step hits

Research note · December 24, 2026

**Question.** Start on the points 0 through n−1 with every arrow from a smaller point to a larger one. Repeat the following move.

1. Reverse every arrow.
2. Toggle the arrow from i to j if, **before the move**, there was a walk i → k → j with k ≤ j.

Apply every toggle simultaneously, once per ordered pair, however many walks qualify. Loops are allowed. **Can the eventual period of the arrow from the first point to the last be arbitrarily large?**

For example, on three points the first move produces all three downward arrows and restores the arrow 0 → 2, since the old graph had 0 → 1 → 2. The successive bits for 0 → 2 are 1, 1, 1, 0, repeating.

The size is the only input. This question is unresolved here. I have no implication in either direction connecting it to a large cardinal, consistency, or arithmetic soundness. The point of this investigation is to find out what the operations themselves do.

## Why this move

In the earlier extender investigation, the restricted product of two tables tested for a two-step walk with the middle point in the original closed incoming neighborhood of the destination. On the strict order, that neighborhood is exactly the points k ≤ j. Call the product of a table A with itself W(A). In Boolean matrix notation, W(A) = A U(A), where U keeps the upper triangle including the diagonal. Matrix multiplication uses OR of ANDs.

The new rule is A′ = Aᵀ ⊕ W(A), where ⊕ is exclusive OR. Both reversal and exclusive OR are available from the old reversed NAND product. Indeed, applying it to the initial strict order twice as the two inputs gives the all-ones table. Using all ones on one side or the other gives complement or complemented transpose, and ordinary NAND follows. I chose to toggle and reverse as an experiment. The extender characterization does not single out this iteration.

## Exact observations

The preperiod is the first time the entire graph is on its eventual cycle, starting at time zero. Each period is the least positive period on that cycle. The last two columns watch only arrows out of point 0.

| Points | Preperiod | Full period | Factor over previous size | First row | First → last |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | — | 1 | 1 |
| 2 | 0 | 2 | 2 | 2 | 2 |
| 3 | 0 | 4 | 2 | 4 | 4 |
| 4 | 0 | 8 | 2 | 4 | 4 |
| 5 | 2 | 8 | 1 | 4 | 2 |
| 6 | 85 | 8 | 1 | 4 | 4 |
| 7 | 117 | 136 | 17 | 136 | 136 |
| 8 | 565 | 952 | 7 | 952 | 952 |
| 9 | 2,822 | 21,896 | 23 | 21,896 | 21,896 |
| 10 | 38,386 | 21,896 | 1 | 21,896 | 21,896 |
| 11 | 74,499 | 21,896 | 1 | 21,896 | 21,896 |
| 12 | 190,001 | 240,856 | 11 | 240,856 | 240,856 |
| 13 | 3,533,457 | 240,856 | 1 | 240,856 | 1 |
| 14 | 12,537,127 | 5,057,976 | 21 | 5,057,976 | 5,057,976 |
| 15 | 117,165,947 | 5,057,976 | 1 | 5,057,976 | 1 |

At sizes 10 and 11 the last two points eventually have identical rows and identical columns. Duplicating a point next to itself this way commutes with the rule. Collapsing the adjacent copies preserves the order of the other points, and every allowed intermediate point in the collapsed walk has an allowed representative, even when the middle and end points coincide.

At sizes 13 and 15 the last point becomes isolated, which is permanent at that size. At size 14, point 12 is still isolated **within the first 13 points** on the cycle, yet interacts with point 13. The first-to-last arrow records the full period again. Thus the single-arrow question is genuinely less straightforward than following the first row, whose period can only increase by divisibility.

## A fact about which arrows carry the period

**Theorem.** For every prime power dividing the eventual period of the graph, some pair of distinct points exhibits that prime power in the individual periods of **both** opposite arrows. The pair can depend on the prime power.

Equivalently, for n ≥ 2, take the greatest common divisor of the two arrow periods at each unordered pair, then take the least common multiple over all pairs. The answer is exactly the full period. Thus unbounded full periods are equivalent to arbitrarily large shared factors on a single pair, allowing the pair to vary. The theorem leaves open whether the two endpoints suffice.

**Proof.** Work on the cycle and compare it with a time shift. A bit is fixed if its entire time sequence agrees with its shifted sequence. Process the points in increasing order. For each new point j, first examine its pairs with i < j in increasing order of i, then its loop.

For a pair write rᵢ for j → i and cᵢ for i → j. Write B for the graph on the earlier points. The update of rᵢ is

    rᵢ′ = cᵢ XOR ( OR over k ≤ i of (rₖ AND Bₖᵢ) ).

Suppose all earlier items are fixed. If rᵢ is fixed, this equation immediately fixes cᵢ. Conversely, if cᵢ is fixed, any discrepancy in rᵢ can persist to the next step only when Bᵢᵢ is 1. A loop can never be 1 twice running, since it supplies its own qualifying walk. Thus a discrepancy disappears within two steps and cannot recur. On a cycle this means there was none. The first pair to differ must differ in both directions.

Could the first difference be a loop? Its update is

    d′ = (NOT d) AND ( OR over i < j of (rᵢ AND cᵢ) ).

If all preceding pairs are fixed by the shift, the forcing term in parentheses is fixed. A zero in that term resets both loop histories together. If the term is always one, the loop alternates, so every even shift fixes it.

Let P be the full period. At n ≥ 3 the first three points cycle with period 4, since their updates never use a later point. Consequently 4 divides P. For any prime q dividing P, the shift P/q is even and fails to fix the graph. By the argument above, its first failure is an opposite pair, and both arrow periods divide P but fail to divide P/q. Both therefore contain the full power of q in P. For n = 2 the two arrows simply alternate, and n = 1 is vacuous. This proves the theorem.

## Where the jumps come from

Every initial square evolves independently because k ≤ j. The old period divides the new one, and the old preperiod bounds the new one from below. Once the old square cycles, inspect the enlarged graph once per old cycle. Only the new row, column and loop can vary. The length of their eventual cycle under this sampling is exactly the factor by which the period grows.

There can be multiple cycles. In the table below I held the old square at its first cyclic state, tried every possible new row, column and loop there, and counted which cycle lengths they eventually reached. These are diagnostic experiments only. The question at the top uses the strict order throughout at time zero.

| New size | Possible factors | Factor from the prescribed start | Borders leading to that factor |
|---:|---|---:|---:|
| 5 | 1, 2, 3, 4 | 1 | 421 of 512 |
| 6 | 1, 2, 19 | 1 | 1,077 of 2,048 |
| 7 | 1, 2, 3, 4, 8, 17 | 17 | 3,387 of 8,192 |
| 8 | 1, 7, 12 | 7 | 12,398 of 32,768 |
| 9 | 1, 2, 3, 23 | 23 | 87,173 of 131,072 |

For a concrete check, delete just 2 → 5 from the starting graph on six points, keeping the same update. The preperiod changes from 85 to 41 and the period from 8 to 152. So proving that long cycles are available would leave a substantial question about which ones the prescribed start reaches.

## Control experiment with a complete answer

Omit the reversal. The rule becomes A′ = A ⊕ W(A). For n ≥ 2 the exact period is 2^(n−2), with no transient. It visits every possible set of positive gaps containing 1 exactly once per cycle.

Indeed the graph remains upward, and an arrow depends only on its gap. Write N = n−1. Start with all gaps 1 through N. Toggle a gap if it is a sum of two occupied gaps, allowing repetition. Gap 1 stays present. Assume the smaller gaps visit every subset containing 1 once in a cycle, as is immediate at N = 1. Gap N toggles according only to those smaller gaps.

For N = 2 it toggles every step. For N ≥ 3 count the smaller states in which N cannot be formed. Gap N−1 must be absent, as must the midpoint if integral. Each remaining complementary pair has three choices. The count is odd. There are an even number of smaller states in total, so the number of toggles is odd as well. One circuit of the smaller gaps flips the last bit. Two circuits visit every extended state and return to the start.

This settles the control by elementary counting. It also illustrates why even spectacular period growth would be insufficient evidence of proof-theoretic strength.

## What to try next

The first target is to explain when the prescribed start reaches a cycle with a new factor. A useful intermediate question is whether infinitely many sizes introduce a factor visible on the arrow 0 → n−1. A precise sufficient version asks whether its least eventual period fails to divide the previous full period infinitely often. That would force unbounded endpoint periods, because previous full periods already absorb all earlier endpoint periods. A weaker question is whether the full period ever stops increasing permanently. No extra witnesses or closure conditions are part of any of these questions.

## Reproduction

Compile the companion file with GCC and run it as follows.

```sh
g++ -std=c++17 -O3 arrow-orbits.cpp -o arrows
./arrows 15
```

The program samples at the old period until a border repeats. This is a full-state repeat because the old phase is fixed. The first repeated cycle state in the sample gives the exact period by divisibility. The program then compares two copies one period apart to locate the first cyclic time, checks every divisor for the observed row and arrow, and exhausts the small border experiments. The default without an argument stops at 12. The larger sizes take longer.
