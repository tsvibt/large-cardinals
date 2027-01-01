> **Provenance.** Imported 2026-12-31. Source: branch cardinals/star-histories, commit 5d222c142e0f, path jobs/2026-12-26-star-histories/CHECKS.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: one link label reworded. Not peer reviewed.

# Reproducing the finite checks

[Summary](README.md) · [Current proof](free-patterns-general.md)

Run these commands from the directory containing this file. The run recorded here used GCC 14.2.0 with C++17 and Python 3.12.16. The programs require only standard libraries. Keep assertions enabled. The output directory below keeps binaries out of the working tree.

## Current proof

~~~sh
out=$(mktemp -d)
g++ -O3 -Wall -Wextra -std=c++17 check-free-orders.cpp -o "$out/orders"
for d in 4 5 6
do
    "$out/orders" "$d"
done
python3 -I check-mixed-star.py
~~~

[check-free-orders.cpp](check-free-orders.cpp) enumerates all words on $0,F,T$ of positive lengths up to the given bound, using a dot for zero. It interleaves both increasing lists of base marks, allowing coincidences. Each pair of distinct templates gets separate slots, with both possible priority comparisons covered by the enumeration. The same-template comparison uses shared slots. Only strict inequalities of maxima contribute to the comparison counts.

| Bound | Words | Ordered placements | Same template | Different templates | Cost equal to source |
|---:|---:|---:|---:|---:|---:|
| 4 | 120 | 528,480 | 3,284 | 510,720 | 697 |
| 5 | 363 | 16,178,177 | 37,606 | 15,649,456 | 11,148 |
| 6 | 1,092 | 504,084,504 | 437,422 | 487,905,600 | 204,957 |

The last column counts mixed comparisons only. Each equality had a later source. The bound-six run also found 5,479,926 mixed comparisons with the same word as the target and 5,953,966 with a smaller word but equal target cost. These results check the comparison lemma in §4 for the indicated lengths. The proof of selection for any number of labels is in §5.

[check-mixed-star.py](check-mixed-star.py) constructs the example from §8, runs the greedy rule and compares its assignment with the predicted one. It also checks every pair of equally large nonempty selections, including the literal equality of letters below the first difference. The last column records how many parent assignments change if the order of the fresh slots and private dates is reversed.

| Marks | Board size | Matches | Selection comparisons | Changed parents |
|---:|---:|---:|---:|---:|
| 3 | 37 | 12 | 6 | 2 |
| 4 | 86 | 30 | 27 | 7 |
| 5 | 165 | 60 | 110 | 16 |
| 6 | 281 | 105 | 430 | 30 |
| 7 | 441 | 168 | 1,652 | 50 |
| 8 | 652 | 252 | 6,307 | 77 |

Changing the order tests a particular proposed play. It gives no impossibility theorem for other constructions.

## Earlier constructions

These programs reproduce the finite experiments in the three earlier notes. None is required to run the two checks above. The full binary replay and the length-six comparison above can each take several minutes.

~~~sh
out=$(mktemp -d)
python3 -I background/check-star-histories.py
python3 -I background/check-free-patterns.py 7
for d in 2 3 4 5
do
    g++ -O3 -std=c++17 -DARITY="$d" background/check-two-labels.cpp -o "$out/two-$d"
    "$out/two-$d"
done
g++ -O3 -std=c++17 background/check-star-reduction.cpp -o "$out/binary"
"$out/binary" 4
g++ -O3 -std=c++17 -DFULL_CHECK background/check-star-reduction.cpp -o "$out/full"
"$out/full" 5
~~~

* [Star histories](background/check-star-histories.py) checked 11,011 selection pairs per version in the seven size examples, 32,586 for the binary reuse construction, 4,100 circuit signals and 8,532 additional history comparisons.
* [One-label descent](background/check-free-patterns.py) reached 19,825 patterns and 5,612,320 comparisons at arity seven. The forward-order control raised weight from 6 to 9.
* [Two-label elimination](background/check-two-labels.cpp) covered 25, 625, 16,641 and 463,761 pattern pairs at arities two through five. Maximum pass counts were 2, 3, 4 and 5. The current proof uses a different selection algorithm.
* [Two-letter reductions](background/check-star-reduction.cpp) partition the $2^{29}$ possible rules into 1,459,976 groups and replay the endpoints of each group. The four-mark run checked adjacent omissions and used at most 55 words. The five-mark run checked all 110 pairs of equal-sized nonempty selections per group and used at most 91 words. [The grouping argument](background/star-histories-construction.md#6-computation-and-decision) explains coverage.

The general proof remains subject to mathematical review. Finite enumeration covers neither all lengths nor the consistency arguments in the historical notes.
