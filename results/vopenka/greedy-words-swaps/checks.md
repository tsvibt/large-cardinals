> **Provenance.** Imported 2026-12-31. Source: branch cardinals/greedy-words-swaps, commit 6f395a6d4be8, path jobs/2026-12-30-greedy-words-swaps/checks.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, title restated. Not peer reviewed.

# Checks, limitations and next questions

## Files and reproduction

Start with [the statement](README.md), then read [the equivalence](swaps.md) and [the restriction to seven occurrences](sparse.md). The first part of [quantifiers.md](quantifiers.md) supplies the countable bridge to GW. [strength.md](strength.md) handles the set theory. The second part of quantifiers.md and [lower.md](lower.md) are comparison results with explicit coding by neighborhoods. [graphs.md](graphs.md) gives the alternative with an exact count, retaining the original partial table.

Run with Python 3 and assertions enabled. Both scripts use only the standard library.

```sh
python3 check_swaps.py
python3 graphs_check.py
```

Observed output on 30 December 2026

```text
two equalities 14641
three literals and chains (480, 340)
sparse equality, anchors, conditionals (20000, 12000, 20000)
kept words, moves, preservation checks (742, 6, 2126)
score cases 4244
clone cases 3840
root simulations 32768
```

The first script tests the equality-disjunction construction over eleven letters, the three-alternative intersection test and chains of up to four transitions. It checks the short equality test, control copies and conditional constraints over every system of earlier-letter matchings on five ordered letters. The second tests the arithmetic and graph identities of the other finite reduction. These computations do not establish the general equivalences.

## An actual finite witness

Take $m=d=2$, $n=3$, $F=\{(1,2,3),(1,2,4)\}$ with positions starting at one. Use the two intervals $[0,19]$ and $[20,39]$. In each take the four prefixes ending at offsets $1,2,6,19$. For each base $z=0,20$ use the following swaps at offsets relative to $z$.

| Label | Pairs |
| --- | --- |
| 5 | $(1,3),(2,4)$ |
| 18 | $(x,x+6)$ for $1\le x\le6$ |
| 19 | $(x,x+11)$ for $2\le x\le6$ |

Other matchings are empty. Take $K=\{(0,0)\}\cup\{(x,y):0<x<y<40\}$. The script checks global independence, the stage equations, closure, and invariance on all required words including old letters above the moved interval. The example is deliberately small. Its kernel has a simple order description and it makes no claim to witness the lower-bound mechanism. These matchings use the offsets of [the original GW illustration](../../unf/copying-jumps/Vopenka-greedy-words.md#2-a-checked-example).

## Why these variants

* The original single outside letter was the key to coding arbitrary small relations. Closing under sections allowed every old parameter to be used anywhere. Combining that observation with the jump's disjoint moving domain and range turned partial multiplication into ordinary transpositions.
* Trying to preserve only one implication in the move condition works by querying both signs. A bounded number of errors can be absorbed too. Letting that bound depend on the height with no further restriction would trivialize the error requirement. The number of tested words is finite.
* The natural idea of insisting on a complete greedy scan of the entire final power has a boundary problem. A formula detecting the largest letter can force an endpoint into the sampled core if its true least witness is demanded there. We use a one-step local equation. No impossibility theorem about all full-power variants is claimed.
* The single conjunction is still able to encode alternatives. Ten low source letters suffice for the disjunction construction. Its use of repeated references can itself be replaced by local equalities. This makes a syntactically simple rule compatible with considerable hidden expressive power.
* The upper argument after deletion of external parameters in [swaps §6](swaps.md) applies to the base assertion. It is important there that the matchings not used for moves may cross internal interval cuts. The full upper argument permits all matchings to respect the cuts.

## Nearby work

Friedman's [Order invariant graphs and finite incompleteness](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf) and [maximal clique formulation](https://fomarchive.ugent.be/2014-July/018027.html) are particularly relevant for comparing finite approximations, independent sets, and invariance on sections. The present triple graph depends on internal named matchings in addition to order. For example, a triple with three different letters of the same relative order can pass or fail depending on the first letter's matching. Moving the same three positions in two words can therefore change adjacency even when order type is preserved. No identification with, or separation in proof strength from, every Friedman variant is claimed.

For the language of expressing relations by conjunctions with auxiliary variables see Bodirsky and Kára, [The complexity of equality constraint languages](https://www.lix.polytechnique.fr/page/index.php?path=publications%2Fecsps.html&username=bodirsky). The local constructions here are proved directly. The equality-only part uses fixed distinct tags at the source, and the full triple relation also accesses matchings. The source is background, not a published proof of these gadgets. The external set-theoretic input is linked at the start of [strength.md](strength.md). This was a targeted comparison and does not settle priority.

## Further checks worth doing

The core countable equivalence and the cardinal argument received separate paper reviews during the investigation. The sparse-triple restriction was added afterward and has local computational tests. No proof in this folder has been formalized. In particular review the finite compilation into a single test, compactness with parameterized greedy kernels, and uniformity in the number of named cuts before relying on the calibration in other projects. For formal work begin with the restrictions on triples, which use only finite case distinctions, and the separate PA-oriented transformation in graphs.md.

The next structural question is whether position degree two already suffices, or whether that fragment admits a direct weak construction. The current seven-occurrence proof pays for two adjacent equality links and one use of the value. Even with bounded degree the number of positions is unbounded. No explicit tiny test realizing the full strength was obtained.
