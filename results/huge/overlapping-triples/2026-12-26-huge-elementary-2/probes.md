> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-2/probes.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# How long until two elements look different?

[Five-mark construction](README.md) · [Checker](probes.py) · [General lower-bound argument][lower]

Two rows of the 2,932-element example can survive **every sequence of three right multiplications** with identical masks. A fourth detects the difference. Restrict the allowed arguments to the three generators and the worst case becomes **28**.

These are exact values for this particular algebra. A mask is the entire action of a row on levels. Reading the mask at the end is equivalent to allowing one further unrestricted right argument and reading just the final level. Thus the corresponding worst case with only a final level reading and unrestricted arguments throughout is **five**.

## How to measure this

For each unknown $x$ in the table, choose arguments $y_1,\ldots,y_d$ in a fixed allowed set $D$. Form the left-associated product
$$
((x*y_1)*y_2)\cdots*y_d
$$
and inspect its mask. Two inputs are equivalent at depth $d$ if every such test of length at most $d$ gives the same answer on the two inputs.

Start with classes $C_0$ given by masks. Refine a class by grouping elements with identical signatures
$$
C_{d+1}(x)=\big(C_d(x),(C_d(x*y))_{y\in D}\big).
$$
Each round gives exactly the desired equivalence by splitting a nonempty test at its first argument. We stop once every class is a singleton. Thus no search through long words is needed. The checker stores one argument per residue modulo the period of the row. This preserves the comparisons since equal masks give equal periods, namely two raised to the number of visible outputs.

| Allowed arguments | Depth 0 | 1 | 2 | 3 | 4 | First depth separating all elements |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Whole algebra | 906 | 2,140 | 2,790 | 2,926 | 2,932 | 4 |
| Three generators | 906 | 1,400 | 1,773 | 1,932 | 2,085 | 28 |

## Two examples

**All arguments.** Start with 44556 and 77324. They have the same mask $(0,1,4,5)$ and are still equivalent at depth 3. Use the arguments $131042,131065,65488,64768$ in order. The two products end at 45056 and 77824. Their masks agree through input 12 and then send input 13 to 16 and 15 respectively.

**Generator arguments.** Let $a=131065$, $b=131042$, $c=12$. The pair 24576 and 90112 is still equivalent at depth 27. Apply these four groups of seven right arguments in order.

```
cbbcbac cbbcbab cbbcbaa cbbcbaa
```

The two final labels are 28672 and 94208. Input 13 now gives 16 and the top level.

Run `python3 probes.py` in the same directory as [check.py](check.py). It verifies all class counts through depth four for the first experiment, the separation thresholds for both, and the explicit pairs and words above.

The two examples measure differences between elements inside one solution. They give no uniform lower bound across all solutions of the five-mark problem. The [general argument][lower] uses varying domains for its unconditional statement. The tester here keeps the domain fixed.

[lower]: ../2026-12-26-huge-lower-2/README.md
