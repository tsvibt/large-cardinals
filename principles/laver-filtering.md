# Simultaneous filtering of Laver rows (Conjecture F of the filtering note)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the write-up in `results/laver/simultaneous-filtering/`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction.

**In one sentence.** Write down the levels at which a row of the Laver tables doubles its period. Does filtering the record of a product $a*b$ by the record of $a$ give back the record of $b$?

This statement has no entry of its own in the atlas. It is the step between the Laver tables and [delayed deletion](dd.md). The source calls it "Conjecture F". It has nothing to do with the atlas principle F, [Full-domain triples](f.md).

## Statement

Quoted from [Filtering and flipping, §3](../results/laver/simultaneous-filtering/filtering-and-flipping.md):

> In the classical table $A_N$ use residues $0,\ldots,2^N-1$, with 0 standing for the final element. Row 0 is the identity, $a*0=0$, $a*1=a+1$ modulo $2^N$, and $a*(b+1)=(a*b)*(a+1)$. Write $S_a$ for the set of levels $i<N$ at which the period of row $a$ doubles from $A_i$ to $A_{i+1}$, reducing indices at each level. The starting table $A_0$ is trivial.
>
> **Conjecture F.** Keep only the positions in $S_a$ in the bit string for $S_{a*b}$. What remains is exactly the first $|S_a|$ bits of the string for $S_b$.

## Definitions

- **Laver table, row, period, LT**: see [lt.md](lt.md).
- **Bit string for a set of levels**: 1 at each level in the set, 0 elsewhere.
- **Example**, from the source: in $A_6$, row 1 has the record 011010 and row $1*1=2$ has the record 101010. Reading the second at positions 1, 2, 4 gives 011, the beginning of the first.
- **Logical form.** A universal statement with a finite check, so $\Pi^0_1$.

## Equivalent description

- **Ranges.** Let $f_a(i)$ be the position of the $i$th 1 in the record of $a$, counting from zero, with value $N$ when there is none. Put $f_a(N)=N$. Left distributivity gives $f_{a*b}\circ f_a=f_a\circ f_b$, and hence one inclusion. The conjecture is equivalent to this: whenever $f_{a*b}(x)<N$, we have $f_{a*b}(x)\in S_a$ exactly if $x\in S_a$. (Draft, same section.)
- **Self-products, if LT holds.** Assuming LT, the conjecture follows from a test on each row and its product with itself. The reverse needs no assumption. (Draft, same section.)

## Where it came from

From [hugeness](../definitions/huge.md), by extracting a rule. A huge embedding gives sets of ordinals that, listed in order, filter one another and shift a chain of cardinals down one step. The source first turned this into a puzzle about freely chosen strings of bits, and solved that puzzle completely. It then asked the same question about the strings that the Laver tables produce.

Delayed deletion came next. It keeps one direction of the filtering rule and asks that every answer can serve as a filter in turn.

## Status and bounds

| Bound | Kind | Status | Where |
|---|---|---|---|
| The conjecture | conjectured | open | [§3](../results/laver/simultaneous-filtering/filtering-and-flipping.md) |
| One inclusion: $f_a[S_b]\setminus\{N\}\subseteq S_a\cap S_{a*b}$ | paper proof | draft | [§3](../results/laver/simultaneous-filtering/filtering-and-flipping.md) |
| Both directions for levels up to 18 | reported computer check, not rerun for this page | draft | [§5](../results/laver/simultaneous-filtering/filtering-and-flipping.md), [code](../results/laver/simultaneous-filtering/check-filtering.py) |
| Consistency or soundness strength | none claimed. The source says that none of its arguments gives a new bound | open | [Introduction](../results/laver/simultaneous-filtering/filtering-and-flipping.md) |
| Anything checked in Lean | none | none | |

## Variants

- **Freely chosen strings.** With $r$ rows and any positive number of rounds, the least starting width is $0!+1!+\cdots+(r-1)!$. This is an elementary result without large-cardinal strength (draft, [§2](../results/laver/simultaneous-filtering/filtering-and-flipping.md)).
- **Preserve only the 1s.** For at least two rows the least width drops to $2(r-1)$ (draft, same section).
- **[Delayed deletion](dd.md).**

## Known problems

- No counterexample and no retraction is recorded.
- The source warns that even a proof would leave open the main question, which is to find a growth statement with independent strength.
- A fixed order of the columns can block an extension of the free puzzle. The source gives a small example in §2.

## Corrections by the second reader

- Equivalent description, ranges: the definition of $f_a$ did not say that the 1s are counted from zero, nor that $f_a(N)=N$. Both are in §3 of the source. With a count from one, the displayed law and the test on $x$ would be wrong.
