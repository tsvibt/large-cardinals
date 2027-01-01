> **Provenance.** Imported 2026-12-31. Source: branch cardinals/greedy-words-swaps, commit 6f395a6d4be8, path jobs/2026-12-30-greedy-words-swaps/strength.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Vopěnka bounds through the countable order

Paper argument, 30 December 2026. This is a fresh derivation using the order and greedy rule of [quantifiers.md](quantifiers.md). The pairing, reservation of ordinals and ordinal criterion come from [Greedy Words §§6–8](../../unf/copying-jumps/Vopenka-greedy-words.md). The new organization separates the combinatorial equivalences from the metamathematics. It supplies a single interpretation for recursive relations regardless of the choice of frozen parameter. All lower arguments are for review.

Let $C_m$ denote the countable assertion with the whole order and $m-1$ proper principal initial segments good. Write $T_m$ for ZFC with at least $m$ Vopěnka cardinals in the inaccessible, set-sized sense, $T_0$ for ZFC, and $T_{\rm fin}$ for their union with a separate axiom per numeral.

## Upper direction

Assume $\delta_1<\cdots<\delta_m=\lambda$ are Vopěnka cardinals. Use $L=\lambda$ and all relations of each finite arity. On each power the lexicographic order is a well-order, so any graph has its greedy set. Choose one ternary relation $H$ listing as sections all strictly increasing maps of closed bounded prefixes into $\lambda$. There are at most $\lambda$ such maps. Each has bounded range by regularity and the number at any fixed pair of bounds is below $\lambda$ by strong limit.

For each $\delta_i$ and each single test, code the restriction of that relation as a predicate on $V_{\delta_i}$. By [Hamkins, Theorem 8, particularly (4)](https://arxiv.org/pdf/1606.03778#page=7), there are unboundedly many critical points extendible for that predicate below $\delta_i$. Also see [Brooke-Taylor, Proposition 7](https://arxiv.org/pdf/1003.4707#page=4). Use a source rank sufficiently above the endpoint to handle the finite tuple coding. The ordinal restriction gives the map required in goodness, with a name in $H$.

For countability use a many-sorted language with points, relations of each positive finite arity, and evaluation. Closure and goodness are first-order schemes, or one can use the already closed family and quantify over each arity. Take a countable elementary substructure retaining the cuts, $H$ and the order. All tests still have their kernels in the resulting family. In particular no assertion about a well-order being externally preserved by compactness is needed in the reverse argument. This proves $T_m\vdash C_m$ for each fixed $m$. The same upper proof for finite matchings can simply sample the original order as in [swaps §1](swaps.md).

## Bounded coding by compactness

Suppose $C_m$. Enlarge the family to its tests. We will use the following consequences of its one closure rule.

* Every relation first-order definable over points from finitely many available relations with point parameters is available. Every nonempty definable class of points has a least member.
* Any finite system of first-order recursive clauses calling itself only at smaller point indices has a solution in this family, by greedy closure on vertices ordered by index and then gate. Simultaneous output predicates can use different gate tags. No induction along the external order is assumed.
* There is a pairing injection $p$ ordered by maximum, then lexicographically, with available graph. See the pair-index proof in [quantifiers.md](quantifiers.md). For each $z$, $p(t,z)$ is unbounded as $t$ varies. In fact if $c$ is a good critical point for the pairing graph and $t\ge c$, then $p(t,z)\ge c$. Otherwise a jump through both arguments would move $t$ and fix the code.
* A finite list of relations can be preserved together, by using distinct fixed low tags. We use goodness for the whole order as well as for each specified cut.

Use the letter language with $<,H,p$ (pairing as a graph), and new predicates $A,E$. For the ordinal reserve put $o(r)=p(r,0)$ with $0$ least. This is increasing and cofinal. We seek the following additional properties.

1. $E(x,y)$ implies $x,y\in A$ and $x<y$. On $A$ the columns are extensional. Each $o(r)$ is active, meaning in $A$, and has exactly the $o(s)$ for $s<r$ as members.
2. Every bounded subclass of $A$ defined by a formula in the letter language with any point parameters is the column of an active letter.

Require $A,E$ in the available family. The second condition is a scheme over **fixed ordinary formulas**, with no quantification over relation objects. Keep the closure and goodness axioms and the elementary facts about $p$. We show finite satisfiability. This avoids requiring a single satisfaction predicate for the full language.

Normalize formulas to existential quantifiers, conjunction and negation. Take the finitely many requested formulas $\phi(x,\vec q)$. At stage $\alpha$ in one guarded recursion define whether $\alpha$ is active and its membership column. At a reserved index follow rule 1. At an unreserved index of the form $p(t,z)$ decode $z$ by iterated pairing as a choice of formula, a bound $b$ and a parameter tuple $\vec q$. Use different nonzero tags and ensure $z\ne0$ by using tags distinct from any first coordinate of a pair coding zero. Require $\vec q<b<\alpha$ and place all the fixed payload, including intermediate codes, below $\alpha$. The padding $t$ is exempt. Invalid instructions do nothing. Each fixed valid payload occurs arbitrarily late by unbounded padding.

For a valid instruction propose the column
$$
B=\{x<b:A(x)\ \text{and}\ \phi^{<b}(x,\vec q)\}.
$$
All quantifiers in the displayed relativization are bounded to points below $b$ and formulas use relational atoms. Activate $\alpha$ with this column unless it duplicates a previous active column or consists of a downward closed set of reserved points alone. These tests use only earlier $A,E$, comparing earlier columns in full. Every rejected column is still represented. In the reserved case the indices of its members form a bounded initial segment. The least missing index exists by the least-point property for the available relation defined by this particular bounded computation. Membership decreases the point index and extensionality follows by construction, including for future reserved indices. Any negative bits can simply be set false. Thus these are legitimate guarded clauses.

To turn the bounded computations into unrestricted definitions, take each existential subformula in the finite list. Its least witness, when it exists, is a definable partial function. Take a single sufficiently high critical point $b$ for the whole order preserving the graphs of all such functions, above the desired parameters and bound. On arguments below $b$ a value cannot be at or above $b$. A jump through it would fix its arguments and move that unique value. Induction on this finite list of subformulas gives agreement below $b$ between the relativized and original evaluations on arguments there. The instruction with that bound, repeated later, therefore codes exactly the desired bounded class. The auxiliary witness functions require preservation, not new column instructions.

All these constructions are in the original closed family for the given finite list. Compactness gives one structure satisfying the whole column scheme and the other conditions. The new order need not be the original one. In particular the argument never requires a coherent choice of recursively built columns as the finite list grows.

## The internal universe

Put $M=(A,E)$ in that structure. Any definable partial function in the letter language takes tuples below a sufficiently high critical point for its graph to values below that point, by the same uniqueness argument. This holds simultaneously for any fixed finite collection. Parameters can be incorporated as extra inputs.

Extensionality and Foundation follow from the construction and least selection. Bounded coding gives the empty set, pairs, unions and separation. Images of a set under a definable function are bounded by taking a critical point above its code and all parameters. Bounded coding gives Replacement, also for definitions in the larger letter language. Least selection gives choice functions. For Infinity take a critical point above the empty set closed under the successor function on active codes. The active points below it constitute a coded inductive set.

For Power Set let $x$ be active. Take a critical point $c>x$ preserving membership, activity and the subset relation on active letters. If $y\subseteq_M x$ had code at or above $c$, a jump through it would take it to a different active subset of $x$. Every possible member of either subset lies below $x$ and is fixed. Both directions of preservation of membership now contradict extensionality. Thus all subsets are bounded and their collection is coded. This proves ZFC in $M$.

The reserved points are exactly the internal ordinals. Each has the required transitivity and membership order. A least nonreserved ordinal would have a bounded initial segment of reserved points as members. By the least missing index this is already a reserved column. Thus $o$ identifies the entire point order with the internal ordinals.

Every jump through $t$ is a set map in ordinal coordinates in $M$. Indeed it is the section with some name $a$ of the very same $H$ in the letter language. From $o(t)+1$ use the unique inverse ordinal index, apply $H(a,-,-)$ on the prefix, and return to ordinal codes. Expanded Replacement on the internal domain gives its graph. This names actual internal maps even in an externally ill-founded model. An external collection of order injections alone would leave a gap here.

## The internal cardinal criterion

Let $h$ be a proper cut point and $\delta=o(h)$. For each internal $R\subseteq\delta^5$ its pullback to the point order by $o$ is an available test with the code of $R$ as a fixed parameter. Goodness below $h$ and the internal-map argument prove in $M$ that there are unboundedly many $\gamma<\delta$ such that for **every** $\gamma\le\beta<\delta$ an increasing map $g:\beta+1\to\delta$ fixes the points below $\gamma$, sends $\gamma$ above $\beta$, and preserves and reflects $R$ on its domain. The parameter is fixed even when its code lies above the cut.

Here is the internal ZFC argument.

1. Pad binary relations by repeated entries. For successor, a positive critical point cannot be a successor. Since the cut is nonempty without a last point, this excludes $\omega$ and all smaller ordinals. A cofinal function from any smaller ordinal is ruled out by preserving its graph with the arguments fixed and moving a value at least the critical point. In particular $\delta$ is a regular uncountable cardinal. Likewise an injection into the power set of a smaller ordinal is ruled out by preserving its incidence bits while moving a point. Thus $\delta$ is strongly inaccessible.
2. Enumerate $V_\delta$ by $\delta$. For a family of $\delta$ structures in a common small language in $V_\delta$, code the family, carriers, valid finite assignment tuples, lengths, evaluation and satisfaction in a tagged five-place relation on indices. For instance satisfaction uses structure, formula and assignment, and evaluation can use structure, tuple, position and value. Positions and lengths use fixed natural indices. Formula indices and all tags form a bounded set by regularity.
3. Take a critical point beyond these indices, then a family member indexed at or above it. Choose an endpoint covering that index, its carrier and all its finite assignments. This is possible by inaccessibility. The image index gives a different family member. The image of every assignment has the right length and entries by the coded tests. Satisfaction in both directions gives an elementary embedding by restricting the map to the carrier. This uses the internal finite assignments and formulas of $M$.

This proves that the $m-1$ interior cuts supply distinct Vopěnka cardinals. For $m=1$ the set model of ZFC was already obtained. Consequently $C_m$ implies $\operatorname{Con}(T_{m-1})$ over ZFC.

## Diagonal and proof status

The compactness argument is uniform in a finite list of named cuts. Alternatively, from all $C_m$ obtain a single structure with a named increasing sequence of good cuts by compactness. In the bounded coding step retain those cut constants and the schemes of goodness. Every finite part uses only finitely many cuts. The interpreted set model then satisfies every standard numeral axiom of $T_{\rm fin}$. The argument with the recursion on ordinary finite formulas and first-order completeness is in ZFC.

Conversely the strengthened finite matching questions have primitive recursive witness bounds as in [swaps §1](swaps.md). A failed instance gives an arithmetic verification that there is no bounded witness. The upper proof constructs one within that bound from the corresponding finite list of Vopěnka cardinals. This is a uniform proof with the length of the list as parameter, specialized by inserting the appropriate numeral axiom. Therefore consistency of $T_{\rm fin}$ alone gives the diagonal assertion. No inference from consistency to general existential arithmetic truth is involved.

The conclusions are paper proofs. The model construction, its uniformity and the finite simulation deserve independent checks. In particular no reduction of this compactness argument to PA is asserted. An implication to a stronger principle would need to respect the diagonal upper bound.
