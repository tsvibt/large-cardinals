> **Provenance.** Imported 2026-12-31. Source: branch cardinals/woodin-multiple-reaches, commit ec225533b749, path jobs/2026-12-26-woodin-multiple-reaches/earlier/woodin-deals-audit.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Where the strength of the dealing game comes from

26 December 2026 · Follow-up to [First hits and increasing piles](woodin-deals.md)

**Assessment.** The witnesses for $G$ contain an ordered set, a hereditary family of allowed supports, and marked positions. No part of the witness has to interpret membership, satisfy a fragment of set theory, or carry an externally adequate satisfaction relation. There is nevertheless a direct reason the known lower bound is unsurprising. The observation rule incorporates a general recursive search from an existing independence proof.

* Keep only the first scan, unrestricted windows, the first key and the requirement on low answers for hands of the same order type. The reduction to the conclusion of Friedman's Lemma 5.3 still works. A first lower row nominates the proposed key. The other lower rows are the existential witnesses. The arbitrary order-pattern test implements the Boolean comparisons with their earlier scores. Pad the tested tuples with higher cards when comparing hands. See §4 of the original note and [Friedman, pp. 839–840](https://arxiv.org/pdf/math/9811187#page=37).
* Conversely, remove only the ability of a pattern to inspect the scores of the lower rows. Keep the entire adaptive process. There is then a primitive recursive construction of winning boards, proved below.

Together these observations locate the established lower bound. They do not show that the adaptive game and the first scan have equal strength. The remaining question is whether the adaptive part contributes anything beyond the existing lower bound. The upper proof for the full game already works below a Woodin.

## The variant with no recursive score

In the notation of §1 of the original note change the pattern test to

$$
\operatorname{pat}(a,b_1,\ldots,b_t)\in P.
$$

Keep all choices of $P$, including arbitrary unions of order patterns with ties. Keep every interval, the whole first packet, all previous positions as possible future inputs, the increase in arity with the number of cards dealt, the replay requirement and the stopping rule.

**Proposition.** For each $k\ge1$ there is a winning board for this variant with all subsets allowed and the marks equally spaced. Its size is bounded by a primitive recursive function of $k$. The proof uses finite induction and can be carried out in PA.

### 1. The new positions in a scan

Work on consecutive integers starting at 0. Let $D$ be the nonempty pending set, $h=\max D$, and $s$ the number of cards dealt. Write $U_s(D)$ for the union of the packet entries returned by the scan. Then

$$
U_s(D)\setminus D
=\left(\bigcup_{d\in D\cup\{-1\}}\{d+1,\ldots,d+s^2\}\right)
  \cap [0,h)\setminus D.
$$

For the upper inclusion fix a query. Refine each successful packet to its complete order pattern relative to all of $D$. This determines the interval test too. In any gap between successive pending positions, the least realization of that refined pattern uses consecutive positions starting at the left of the gap. Otherwise one can shift the distinct new positions left in order while preserving every comparison, producing a lexicographically smaller packet. The initial gap starts at 0. There are at most $rt\le s^2$ packet coordinates. This proves the upper inclusion.

For the reverse inclusion use $r=t=s$, take the input row constantly $h$, and ask that the flattened packet have exactly $j$ successive strictly increasing values, repeating the final value as needed to fill the packet, for $1\le j\le s^2$. Take the key interval $(d,+\infty)$, using the left outer boundary when $d=-1$. If $d+j<h$, the first packet has last coordinate $d+j$. This also explains why the formula concerns new positions. Hits can return positions already in $D$.

### 2. Replaying with widely spaced marks

For a deck of $m$ cards put

$$
A(n)=\sum_{i<n}(k+i)^2,\qquad B=2+A(m+1).
$$

Use $X=\{0,\ldots,(m+1)B-1\}$, with marks $B,2B,\ldots,mB$. Call 0 and the individual marks bases. Each position has a unique expression as a base plus an offset in $[0,B)$.

After $n$ turns every pending position lies at an offset at most $A(n)$ from base 0 or an already dealt mark. This holds initially and follows by §1 since the next scan advances at most $(k+n)^2$ further positions. A dealt mark starts at offset zero. This covers even the scan at which a missing card might be requested.

For two partial deals of the same order pattern, match bases by the dealt marks and match 0 to itself. Keep offsets identical. For each proposed packet pattern relative to $D$, gaps within a base have matching lengths. Gaps crossing bases have enough space on both sides for all $rt$ fresh coordinates, since $B-1-A(n)\ge (k+n)^2$ at a scan with $k+n\le m$. The initial gap is either identical in size or long enough by the same estimate. No coordinate beyond the pending maximum is needed. Thus the realizable refined patterns agree, and their lexicographically least representatives correspond, including their comparisons across different queries. The least of those representatives gives the actual answer. The pending updates agree by induction.

Every point below the smaller of the first differing marks belongs to base zero or a shared earlier base, with its offset unchanged. This proves the literal part of replaying as well.

### 3. A uniform bound on the turns

Partition the deal into $k$ increasing piles. The removed maxima strictly decrease. Consequently their bases are nonincreasing, and all turns with one maximum base form a single consecutive run. If a run starts after $n$ completed turns, it has at most $1+A(n)$ turns by the offset bound. Put $F(n)=n+1+A(n)$.

Mark a pile as soon as one of its cards becomes the base of a removed maximum. Every later draw from that pile is at least one full block higher than that base and therefore above the removed maximum. Such a draw can never become pending. By §1 a new base can enter the pending set only by a draw, apart from base 0.

Split the turns into phases, ending a phase at the first turn that marks a previously unmarked pile. There are at most $k+1$ phases, counting a possible final phase. In a phase beginning after $n$ completed turns, every maximum base except the possible last new one must be 0 or among the $k+n$ cards already dealt. Indeed a later draw from an already marked pile is too high, and the first use of any other pile ends the phase. Thus at most $k+n+2$ runs are needed in that phase. The same argument bounds an attempted final turn even if the card it requests is missing.

Set

$$
T_0=0,\qquad T_{i+1}=F^{\,k+T_i+2}(T_i),
\qquad m=k+T_{k+1},
$$

where the exponent denotes iteration. Monotonicity gives the claimed bound by induction on the phases. An attempt to draw beyond this deck would require at least $T_{k+1}+1$ turns, contradicting the bound. The formulas for $m,B$ and the full board are primitive recursive. This completes the construction.

### Check and limits

An exhaustive small check of the new-position formula covered all 1,004 triples of a length from 1 through 8, a nonempty pending subset of that length, and $s=1,2$. For each query and each exact input-packet pattern one need only consider its first successful representative, since the first hit for any union of patterns is the least of those representatives. This is a check of the formula on small cases. The general bound is the proof above.

The proof breaks at a specific point in the original game. Shifting a lower row left while preserving comparisons among its coordinates can change the answer previously computed at that row. The shifted packet may fail the test. This accounts for the failure of the spacing argument and isolates the operation already used in the Friedman reduction.
