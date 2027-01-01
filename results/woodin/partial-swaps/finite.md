> **Provenance.** Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/finite.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# One pattern suffices · finite equivalences for moving words

The [moving words problem](words.md) has variants that look different both combinatorially and in quantifier order. Here is a **direct finite** comparison. The reductions are designed for PA. They do not depend on virtual Woodin cardinals, ultraproducts, or the proposed set interpretation. No Lean verification.

Use the chain, dates, blocks, legal triples, records, intervals, deadline and move rules in [the definition](words.md#the-question). Write $H$ for legal triples. Each version has the same $\Pi^0_1$ size allowance. Consider five versions.

1. **Separate.** For each $n$ and each single pattern $p$ choose everything separately, including the alphabet, dates and edges.
2. **Shared.** Choose the alphabet, dates and edges once at $n$. Choose the independent set and intervals for each pattern. This is $W$.
3. **Common.** Also use common intervals for every pattern.
4. **Strong.** In Common require every selected row to be the graph of a strictly increasing partial function. On the allowed letters with images, the action must preserve and reflect both $H$ and every independent set. Treat malformed words as outside every independent set.
5. **One graph.** Use all pairs $(s,w)$ where $s$ is **any** string of $6n$ letters and $w$ a legal word of $n$ triples. Join $(s,w)$ to $(s,z)$, $w>z$, exactly if some function on the alphabet sends $s$ to $wz$ letterwise. Use just one independent set with the usual deadline. Move all positions, including the string. Use the original one-way move, with no assumed functionality.

**Claim.** The universal assertions in 1–5 are equivalent by finite changes of size. Thus the one-graph formulation need not distinguish two kinds of letters. A variant of 5 with only day-zero strings is also equivalent. Allowing every string is what makes the injectivity check in the forward reduction necessary.

## The easy arrows

Strong gives One graph at the same size. In each fiber use the independent set for the equality pattern of the string. Any earlier blocker has the same string, already available. On the allowed domain the partial action is injective. Moved letters go strictly beyond $v$ within its block, fixed letters in this block lie below $u$, and fixed letters in other blocks stay there. Thus the equality pattern of the string is preserved even when it moves. All fibers use the same rows.

One graph implies the day-zero version by restriction, since every blocker has the same string and day-zero letters are fixed. The day-zero version gives Common via the [padding and merging reduction](words.md#one-fixed-graph-by-a-finite-reduction) using size $6n$ for the host. Strong implies Common implies Shared implies Separate by forgetting data. It remains to get Strong from Separate.

For One graph the size argument also works directly. The number of vertices available on $q$ letters is at most $q^{9n}$. Each earlier blocker needs at most $3n$ new letters because the first string is fixed along edges. Use
$$
 q_0=n,\qquad q_{l+1}=q_l+n+3n q_l^{9n}+2n^3+2n^3q_l^2\le q_l^{24n}.
$$
On a retained pair of vertices existence of the letter function depends only on equalities of entries. Thus thinning works with the same stated bound.

## Separate gives Strong

Fix the desired $n$. We exhibit **one** pattern at a sufficiently large size $N$ obtained effectively from $n$. It must simulate every desired pattern at size $n$ and a few simple predicates. Use [the six-tag construction and storage triples](words.md#lower-bound). A finite list of head transitions specified by conjunctions of equality and $H$ tests can be implemented by one pattern, provided every transition changes its head. For this reduction it is enough to use the following precise features.

* The head has copied day-zero tags, a component identifier, and data and control slots. All controls come from the tags. Each slot is stored as a repeated triple. A canonical representative has constant ignored suffix. All padding is tied to the first tag. Every legal representative used has this format.
* For a formatted source the earlier neighbors represent exactly the permitted earlier target heads. For any such target one adjacent representative can be made over the letters of the two heads and the tags. Ignored legal suffixes do not affect these neighborhoods. This uses the fresh symbols on the source side of each extra target test. All variable storage triples on both sides are enforced to be constant by the pattern. Auxiliary storage in the source uses a private symbol per triple and the ignored copies of tests use a private symbol per position.
* Consequently any two representatives of the same head present before the last host day have equal bits. If one is rejected its earlier kept neighbor is also adjacent to the other. Independence rules out a discrepancy. For a transition to a specific earlier head already available, the witness for adjacency costs no new letters.

Allocate enough tags and triples for all components below and choose $N$ at least their required counts and at least $n+4$. The list of components is finite, determined from $n$ before setting $N$. Unused triples are padded. Thus the host pattern, including all auxiliary witnesses for positive disjunctions, is primitive recursively determined without reference to its solution.

### One component per desired pattern

Use the [three-head construction](graph.md#3-three-heads-remove-the-tie-problem). With identifier fixed, the lexicographically significant fields are the first data word $w$, a gate taking values $R>B>C$, and a second data word $z$, filled by tags at $R$. Write $P_p(w,z)$ for legality of both words and constancy of $wz$ on each symbol class of $p$. There is no order test in $P_p$. Allow
$$
 R(w)\to B(w,z)\quad\text{if }P_p(w,z),\qquad
 B(w,z)\to C(w,z),\qquad C(w,z)\to R(z).
$$
The first two transitions decrease the head. The third decreases it precisely when $z<w$, including the correct outcome on a tie. Add a gate above $R$ with the unique transition $\bar R(w)\to R(w)$. It records the complementary bit.

Let $X_l$ be the host letters available by day $l$. On legal $w$ over $X_n$ use the canonical $R(w)$ bit for the new independent set. Here is the full finite check of the last-day issue.

* If $R(w)$ is rejected over $X_l$, $l<n$, an earlier kept $B(w,z)$ is present by $l+1$. A corresponding $C(w,z)$ over those letters is rejected and hence has an earlier kept neighbor $R(z)$ by $l+2$. Thus $z<w$ and $P_p(w,z)$. The data $z$ were already available by $l+1$. Its canonical root has the same bit since even $l+2<N$.
* If $z<w$ are both kept over $X_n$ and $P_p(w,z)$, then a $B(w,z)$ over $X_n$ adjacent to $R(w)$ is rejected. Its earlier kept neighbor is a $C(w,z)$ by $n+1$. This has an earlier adjacent representative of $R(z)$ over $X_{n+1}$, kept by equality of bits before $N$. This violates independence. The argument includes words first available at $n$.
* On $X_n$ the $\bar R$ bit is the complement of the root bit. A kept root blocks the extra gate, and if the extra gate is rejected its only possible earlier blocker has the root head and occurs by $n+1<N$.

### Three more components

Test equality, strict order, and $H$. For equality and $H$ use a gate with a transition to a lower terminal precisely on success. For order $x<y$ put $y$ in a comparison slot and target $x$ in that slot, with a higher terminal flag in the following slot. Keep the arguments in separate data slots. An earlier transition therefore exists precisely on success. Terminal heads have no transitions. Add a higher gate with just one outgoing transition to the test gate to give the positive bit. All heads and their uniquely specified targets use only the data and tags. Terminal heads present before day $N$ must be kept. The test gates through day $n+1$ therefore have the negative bits and the higher gates through day $n$ have the positive bits, by independence, the next-day rule and the spare days. This uses neither recursion nor a well-founded limit.

### Transfer the action and trim

Use $X_n$ as the new alphabet. Merge the first $N-n+1$ blocks to one, keeping the remaining $n-1$ unchanged. Keep only block starts on day zero and otherwise keep $X_l$ for $1\le l\le n$. Keep the induced edges. Records of the last $n$ host blocks on positive days are precisely the new ones. Every required interval retains its two endpoints. Trace each interval and its rows to the alphabet. Extension still holds because both the responding label and the value were due no later than day $n$. The new day-zero words were old day-zero words. From day 1 the availability sets agree. Every allowed fixed letter for a new move is allowed for the old one.

All control tags are fixed by the relevant host moves, even the ones reborn on day 1. Take any traced row. Each eligible input and each output under consideration is in $X_n$. In the kept equality query at $(x,x)$, choose any two offered images independently in the two argument slots, repeating each choice within its own storage triple. Preservation of that positive query forces equality of the two images. The order query gives strict increase. The two signs of the $H$ query give preservation and reflection of legality. The canonical representatives for $R$ and $\bar R$ commute with this action, since their ignored positions are fixed tags. Preservation of both gates therefore gives preservation and reflection for each independent set. All components use the **same** intervals from the one host pattern.

Finally apply the thinning proof to restore the bound at the requested $n$. Restriction cannot change legality on retained triples, create a new row pair, or enlarge a destination set. This proves the claim. Every arrow preserves a fixed cap on the number of destinations per letter, when imposed uniformly across the sizes in question.

## Limits of the conclusion

These reductions concern the word problem in its different forms. The comparison to the original arbitrary matching problem with its separate closure rule still uses the proposed consistency calibration. The original matching problem has its own [finite graph reductions](graph.md). Keeping the two claims separate avoids inferring a PA equivalence between the two large-cardinal interpretations.
