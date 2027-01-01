> **Provenance.** Imported 2026-12-31. Source: local working notes of the Codex sessions, file notes/2026-12-30-finitary-audit.md. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 6 links remapped, notes on local search tools restated. Not peer reviewed.

# How deep was the search for finite large-cardinal principles?

## Verdict

**Deep on the nearest precedents for F and Replay Windows. Selective across the field.** I would rely on the reviews to choose comparisons and to avoid rediscovering familiar constructions. I would not cite them to claim priority, an empty interval of strengths, or a verified reversal for every entry.

The [atlas review](finitary-literature.md) counts 30 reports. Its 14 published entries include **11 weaker benchmarks** in the closing table alone. Some of the remaining entries are different tests of the same principle. The strongest evidence of depth is elsewhere. The [F review](f-hugeness/F-hugeness-literature-review.md) identifies the algebra already studied, then separates the marked configuration from the algebra. The [Replay Windows audit, §4](../results/rw/replay-windows/replay-windows-audit.md) compares the rules with earlier games move by move. The [Woodin and hugeness review](woodin-hugeness/woodin-hugeness-prior-art.md) already considered Shelah.

I counted principles whose instances, plays and proposed witnesses can be checked using finite data. The size of a witness can be unbounded. I set aside direct encodings of proofs or machines searching for contradictions, since those give examples for essentially any effective axiom system.

## What survives outside Friedman

**The strongest lead is still Laver tables.** I found no comparably well-supported second independent family at large-cardinal strength outside the Friedman and Laver lines. Three distinctions matter.

- **A finite word test with a known equivalence.** Evaluate any one-generator left-distributive term at 1. Must it be nonzero in some finite table? Even testing just the sequence starting at 1 and repeatedly multiplying by 1 on the left suffices. [Dougherty and Jech, Theorem 4.4](https://arxiv.org/pdf/math/9209202#page=14) prove equivalence with unbounded first-row periods over primitive recursive arithmetic. [Hu, Theorem A](https://hexagonmath.org/pdf/2612.03816v1#page=2) claims the much stronger calibration over PA to arithmetic $\Sigma_1$ reflection for ZFC with an $n$-huge cardinal for each standard positive $n$. Reflection here says provable existential numerical claims with decidable bounded tests have genuine witnesses. I have not audited that manuscript's proof.
- **A different, very short finite law.** At every level, is the period of row 1 at most the period of row 2? One bad table would refute it. [Volynkin asks about unprovability](https://mathoverflow.net/questions/519793/are-there-any-unprovability-results-for-inequality-between-laver-table-periods). The [project already noticed it](../results/laver/period-inequality-machine/README.md). I found no lower bound. Hu's result on unbounded growth does not supply one. [Van Name, Conjectures 10.9–10.10](https://arxiv.org/pdf/1812.02761#page=131) gives further finite tests about where letters in a product come from, already in the atlas.
- **Closest to Replay Windows.** [Taranovsky, §6](https://taranovsky.github.io/FinitismPaper.html) uses finite tests to approximate quantification over reals. Which tests are sufficiently good depends on external data. His subsequent axiomatization has conjectured consistency comparisons. I would keep the game design as prior art and exclude Theorem 6.7 from the list of self-contained finite principles.

## What Shelah contributes

**Kojman and Shelah give a genuine finite result.** Color the pairs $i<j$ of positive integers up to $N$ with a color less than $i$. Seek $k$ points on which the color depends only on the smaller endpoint. [Kojman and Shelah, Theorem 2(3)](https://shelah.logic.at/files/180814/649.pdf#page=1) give an elementary proof that the least sufficient $N$ eventually beats every primitive recursive function of $k$. The unprovability in Peano arithmetic cited there concerns Kanamori–McAloon with **variable arity**. Neither finding establishes a large-cardinal lower bound.

For designing finite variants, [Kojman, Lee, Omri and Weiermann, Theorem 2.18](https://formal.hknu.ac.kr/Publi/ackermann_ramsey.pdf) is particularly useful. They vary the palette bound at $i$ through $\lfloor i^{1/B^{-1}(i)}\rfloor$ for positive, unbounded, nondecreasing $B$. The resulting pair numbers are Ackermannian exactly when $B$ is. This gives a way to test how much growth comes from the allowed number of replies. In the other direction [Shelah's primitive recursive upper bounds](https://shelah.logic.at/files/95445/329.pdf#page=1) include Hales–Jewett and van der Waerden.

**The identity papers explain why the obvious finite translation loses strength.** [Shelah, Question 0.9](https://arxiv.org/pdf/math/0404149#page=6) even asks about nonrecursive spectra. An identity lists equalities between colors on a finite pattern. Deciding whether every coloring at a given pair of infinite cardinals realizes it is the extra condition. [Gilchrist and Shelah, Definition 13](https://shelah.logic.at/files/95927/491.pdf#page=8) give finite operations to combine patterns. Their conclusions about which patterns must occur still use infinite colorings.

There is already a good [project test in §7 of the five-vertex note](../results/other/edge-identities/five-vertex-identities.md). Seek $a<b<d<x<y$ with $c(a,x)=c(b,y)$ and $c(b,x)=c(d,y)$. With $q$ colors, $6q+1$ vertices suffice. In each of the last $3q+1$ columns, mark occurrences among the first $3q$ rows except the first and last of each color. Each column leaves at least $q$ marks. There are only $3q^2$ row–color pairs, so some row and color repeat in two columns. Take a preceding occurrence in the earlier column and a following one in the later column. All four colors agree. **This specific finite version collapses to counting.** It says little about variants with a changing palette or with extra obligations on later moves.

## The clearest missing finite example

**Williamson's multivariate selection rule, as treated by Friedman.** This is a particularly informative omission from the atlas because the rule only copies earlier answers. See [Applications of Large Cardinals to Graph Theory, §4, recursion II and Proposition B](https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/AppLCtoGT97-1ogyghd.pdf). The letter B here is local to that manuscript.

1. Give positive $k,r,p$ and a finite table. It sees the order and ties among the coordinates of a point $x$, of $r$ earlier points $y_i$, and their labels. It can reject or select one of those labels.
2. Find a finite set $A$ of $k$-tuples of naturals. Label its points in increasing order of their maximum. For $x$, try all lists of $r$ points of $A$ with strictly smaller maxima. Use the least selected label, defaulting to $\min x$ if no list succeeds.
3. Require $E^k\subseteq A$ for some $p$-element $E$. On each coordinate order type in that grid, either every label is at least its point's minimum, or all labels equal one value below $\min E$.

**Why the finite table suffices.** In II the predicate $D$ uses only Boolean combinations of comparisons. For each input order type choose the least offered label satisfying $D$, breaking ties by first index. Taking the least across lists now gives exactly II. Conversely a table is a disjunction of order types with the output equal to the selected label. Even $A$ can be compressed to consecutive coordinate ranks, since comparisons, copying and minima commute with increasing relabeling. This gives a finite search by board size. No arbitrary infinite selector is needed.

**Strength and caveat.** The manuscript's Theorem 4.4 gives the upper route by allowing arbitrary selectors. Its Theorem 4.15 claims the converse reduction already from Proposition B to Proposition A, targeting [Lemma 5.3 of the Annals paper](https://arxiv.org/pdf/math/9811187#page=38) and hence the hierarchy of finite degrees of subtlety. I checked the finite restatement and the stated chain, not every reduction in §§4–5. Keep this as a manuscript claim. The paper's introduction credits Williamson and describes how Buss and Williamson obtained ordinary Ramsey proofs for some simpler applications. The lower bound cannot be transferred to a fixed number of predecessors by inspection.

**Best next comparison for F.** Hold the tuple dimension variable and restrict the number of earlier labels read jointly, starting with one and two. Can the simulation of Proposition A still be carried out? This separates the cost of inspecting several answers simultaneously from that of copying a single answer. I found no reduction between this problem and F.

## Two high claims to keep off a verified chart

- [FOM 406, Proposition 3.1 and Theorem 3.2](https://www.fomarchive.ugent.be/2010-March/014488.html) announces a lower bound of consistency of a Ramsey cardinal and an upper bound of consistency of a measurable. As printed, $r$ in “at least $r$ elements” is unbound, $A_4$ is used for lengths $p<4$, and the $A_i$ are written as subsets of $\mathbb N^k$ even though only the relation has an explicit finite box. A corrected statement is needed before assigning it an exact finite test.
- [FOM 761, §6](https://fomarchive.ugent.be/2017-April/020444.html) announces equivalence of finite up-greedy emulation with an extra section constraint to consistency of the HUGE scheme. It describes a size estimate without giving it there. The earlier project review already flagged this family. I did not find a complete proof in that posting.

## Scope of this check

I checked the project's atlas, its targeted reviews and its notes of December 25–29, and followed selected author papers, preprints, the FOM archive and MathOverflow. I looked specifically for Shelah's identities and finite bounds, games, Laver variants and follow-ups to Friedman's finite functions. This was a targeted second pass. I did not systematically trace every citing paper, locate all corrections to the announcement series, or verify the unpublished reversals.
