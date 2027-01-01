> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/moving-digits.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Two arrows, moving digits, and a finite descent principle

Research draft · December 24, 2026

**Main result proposed here.** Replacing one arrow with two in the insertion game changes its arithmetic calibration from 1-consistency of PA to 1-consistency of ATR₀. Allowing arrows inside exponents leads to primitive recursive descent at the Bachmann–Howard ordinal. I give the reductions below. They are pen-and-paper arguments with finite checks. I have not machine-verified the formalizations or established priority.

This is progress on simple finite principles, still far below the intended large-cardinal strength. The rule arose from asking how a new position below a transported bound could become an input to later operations. The proof uses ordinal analysis. I have not identified a specifically Woodin feature in the resulting rule.

## 1. The short statement

Start with n tokens in a line. Each token except the first points twice to its immediate predecessor. Think of the two arrows as red and blue, in that order.

Choose a token Y. Insert a new token just before Y. Copy Y’s arrows onto it, then do the following to the **copy**.

- If blue can move one token left, move it one token left.
- Otherwise move red one token left and reset blue to point to the token immediately before the new token.

If neither arrow can move left, the move is illegal. The first token cannot be chosen. Old arrows stay attached to their targets.

Make two moves per round. Mark the second new token. Each mark after the first must lie strictly left of the previous mark.

> **For each n there is a bound on the number of rounds.**

That is the entire principle. One may play forever without the condition on marks. For example, keep choosing the same original third token. If every insertion must be marked, the maximum number of moves is just the sum of b²−1 over the original positions b from 2 to n−1. Within each original gap one counts down without ever changing the available positions on the left. Exhaust the gaps from right to left to attain the bound. The unmarked move makes the difference.

### A small example

Number positions starting at 0. The third token initially points to (1,1). Inserting before it produces a token pointing to (1,0). Inserting before that new token produces (0,1). The second arrow has reset. Old targets do not move relative to each other.

Starting with three tokens, the counts of legal histories of one through four complete rounds are 2, 11, 79 and 854. Different choices leading to the same final position count separately.

## 2. Three variations with the same timing

With k arrows, compare the targets lexicographically, most significant first. Take the immediate predecessor in this ordering. Equivalently, move the rightmost arrow that can move left, then reset all arrows after it to the nearest left neighbor of the new token. Initially all arrows point to the immediate predecessor. With one arrow this is the earlier Goodstein example.

There is also a version using ordinary integers. **Number the positions 0,1,2,… and leave positions 0 and 1 inert.** A token in position b ≥ 2 carries a nonnegative integer written in base b. Its digits name tokens to its left. An insertion before position b copies its positive integer minus one into the new position b. On all old tokens shifted from position j to j+1, change the base j to j+1 and increase every digit ≥ b by 1. This simply keeps each digit attached to the same old token. For k arrows the initial integer at position b is bᵏ−1. The zero at position 1 in the arrow version never moves.

**Hereditary version.** Start with n tokens, each active token carrying n. Use the same integer rule, but write every exponent in the same base recursively, and perform the digit changes there too. Write zero as zero. Thus if the old number in position j is written as a sum of powers of j with positive coefficients, move every coefficient d to d+1 if d ≥ b, and recursively transform every exponent by this same operation. The new copy gets the old integer minus one in the old base, before shifting anything. Keep the two-move marking rule unchanged.

For example, if a token carrying 10 moves from position 3 to 4 on inserting at 2, its old expression is 3²+1. Ordinary digits give 4²+1 = 17. Hereditary digits give 4³+1 = 65 because the exponent 2 names the old position 2.

### Calibration

Write PRWO(D) for the single arithmetical assertion that every primitive recursive sequence of terms of D eventually fails to decrease strictly. Quantify over primitive recursive program codes, with invalid outputs counted as failures. We use PA as base theory. The finite statement for each variant has form ∀n ∃r with a primitive recursive test, namely that there is no legal play of r rounds.

| Version | Proposed equivalent over PA | Interpretation |
|---|---|---|
| One arrow | PRWO(ε₀) | 1-consistency of PA |
| Two arrows | PRWO(Γ₀) | 1-consistency of ATR₀ |
| n arrows on n initial tokens | PRWO(ϑ(Ω^ω)) | Small Veblen ordinal |
| Hereditary digits | PRWO(ϑ(ε_{Ω+1})) | Bachmann–Howard ordinal |

Here 1-consistency means that every provable first-order existential sentence with a bounded matrix is true, equivalently uniform Σ₁ soundness. ATR₀ is the standard subsystem of second-order arithmetic with arithmetical transfinite recursion. The third row uses all finite arities at once. In the fourth row I give a reduction from the greedy fractal Goodstein theorem independent of Kripke–Platek set theory with infinity. I am not claiming an exact KP soundness equivalence.

The first row was treated separately in the earlier insertion note. Sections 3–7 below prove the remaining rows using the same construction.

## 3. Order arithmetic used in the proof

Use Ω for the first uncountable ordinal. An argument P is a finite hereditary base-Ω expression, with countable coefficients. The coefficients occurring at all depths, including those inside exponents, form its support. Include 0. Write P* for their maximum. For the polynomial version exponents are finite constants. For two arrows an argument is just Ω·a+b. In all cases arguments split uniquely as P=A+b where A has no constant term and b is countable. I call A the header.

Use the principal-valued collapsing function ϑ. Its value at P is the least power of ω strictly above P* and closed under all earlier applications whose coefficients are below that value. In particular

- ϑ(P) > P*.
- For P < Q, one has ϑ(P) < ϑ(Q) exactly when P* < ϑ(Q).

These are the definition and comparison lemma in [Fernández-Duque and Weiermann, Fundamental sequences and fast-growing hierarchies for the Bachmann–Howard ordinal, §3](https://backoffice.biblio.ugent.be/download/01HYG0C6ZKPRAA1R2AJQXGQD38/01HYG150QAHG8SXTHHBW4GJXKA). In particular ϑ is injective, and its restriction to countable arguments is strictly increasing. We will call a principal term ϑ(A+b) high if A is positive and low otherwise. A high term is a limit ordinal, bigger than 1. If t is high and d < t, then ϑ(d) < t by comparison.

Use finite terms consisting of zero or a nonincreasing sum of principal terms ϑ(P), with smaller terms for all coefficients in P. Terms are compared lexicographically by their summands. Compare principal terms by the rule above and its converse with the arguments exchanged. Argument comparison is lexicographic in hereditary base Ω. All comparisons reduce to smaller expressions. The finite comparison laws follow by induction on expression sizes, so using them in the arithmetic reductions does not presuppose well-foundedness of the entire ordering.

The argument bounds are Ω², Ω^ω and ε_{Ω+1}, respectively. For an argument bound Ωᵏ, k ≥ 2, the resulting terms give the ordinals below ϑ(Ωᵏ). Indeed ϑ(Ωᵏ) is closed under sums of smaller ordinals and under all allowed applications with smaller coefficients. Conversely any principal p below it has a name. For p > k take the least argument Q with Q* < p and ϑ(Q) ≥ p, using Ωᵏ as an initial witness. Minimality makes p itself a candidate for ϑ(Q), forcing equality and Q < Ωᵏ. Small principal p can be handled by the same argument with Ω if p > 1, and 1 = ϑ(0). Recurse on the strictly smaller coefficients. At Ω^ω take the union over finite arities. At the full hereditary bound use the analogous union over finite Ω-towers, as in Lemma 3.4 and Corollary 3.5 of the cited paper.

**Why two arrows give exactly Γ₀.** Here is a way of avoiding reliance on names for ordinals when changing notation. Use ordinary Veblen terms, writing φ₀(b)=ωᵇ and using common fixed points for higher indices. In normal form both arguments of a principal term are smaller than the term. Embed these terms into the two-digit system by sending φₐ(b) to ϑ(Ω·f(a)+f(b)), recursively translating coefficients and preserving sums. In the reverse direction send ϑ(Ω·a+b) to φ_{g(a)}(g(b)+1). The successor prevents an argument from being a fixed point of the function being applied. Both maps are primitive recursive order embeddings. For equal indices use strict growth in the second coordinate. For a smaller index versus a larger one, comparison on the Veblen side tests the smaller-index term’s argument against the whole larger-index term, a limit fixed point. On the ϑ side the smaller index is automatically below that whole term, so only the final coefficient matters. The extra successor makes no difference against a limit. This proves preservation by induction on the two term sizes. Thus the PRWO statements are equivalent for these particular notations.

## 4. Upper bound — a rank that survives repeated copies

Interpret each token’s digits as the ranks of the tokens they name. Use 0 and 1 at the inert positions. In the polynomial version only the coefficients refer to tokens, with the exponents held fixed. In the hereditary version interpret the exponents recursively as well. This gives an argument P=A+b for a token. Shifting a token by insertion does not change P. At any one gap, comparison of integers agrees with comparison of arguments, since the existing ranks increase strictly along the line.

**A tempting rank fails.** Adding ϑ(P) to the rank of the immediate left neighbor can put two occurrences of one high principal t at t and t+t. In the gap between them, a new low digit can point to the first t. Then ϑ(t) already exceeds t+t. A proof must handle that gap. The companion program reproduces a failure starting from three tokens by inserting at positions 2, 2, 2, 3, 5, 6, 8, 8 using zero-based numbering. This tests the local rank invariant with no restriction on marks.

### Corrected rank

Let L be the rank immediately to the left at creation. Look at all principal subterms ϑ(C+d) of L, including its summands and those inside coefficients at every depth. For the header A of the new token collect the following numbers.

- Collect 0.
- If C=A, collect d.
- If C>A and ϑ(C+d)>A*, collect the whole principal ϑ(C+d).

Let m be their maximum. Give the new token the permanent rank

> R = ϑ(A+u), where u = m + ϑ(b+1).

All addition here is ordinal addition. Compute the initial ranks by the same rule from left to right. Each collected number is ≤ L. The last summand of u is low, so u cannot equal a high principal. This last detail is useful when the same header appears twice.

**R exceeds L.** Induct over principal subterms of L. With the same header their final coefficient was collected and is strictly below u. With larger header the subterm is either ≤ A* or was itself collected. With smaller header all its coefficients are below R by induction and closure of a principal ordinal under finite sums of smaller terms. Comparison then puts the subterm below R. This also handles the whole sum L.

**R lies below the right neighbor.** Let that neighbor have argument C+d and rank Y = ϑ(C+v) with v = m′ + ϑ(d+1). The copied and decremented numeral has argument A+b < C+d. All coefficients referring to tokens on the left are below Y. For fixed polynomial powers the finite exponent constants are below Y too, since Y is an infinite principal.

If A<C, the low term ϑ(b+1) is below Y, since b<Y and Y is a high limit. As m ≤ L < Y, we have u < Y and comparison gives R < Y.

If A=C, then b<d. We show m<v. For a matching-header subterm of L, strict comparison with Y puts its final coefficient below v. For a collected larger-header subterm t, we have t < Y. Comparing the arguments in reverse order gives t ≤ max(A*,v), so t ≤ v by the collection rule. Equality is impossible since t is high and v ends in a low summand. Also 0<v. Thus m<v. Since ϑ(b+1)<ϑ(d+1), adding the former to any ordinal below m′+ϑ(d+1) still leaves it strictly below that sum. Hence u<v and R<Y.

This proves the invariant. Ranks of old tokens never change. The ranks of successive marks therefore descend strictly.

### Why a uniform finite bound follows arithmetically

One cannot just appeal to an infinite branch through an unbounded tree of plays when working over PA. Instead enumerate the finite list of histories of each complete length. For every history with last mark of rank r put one summand ϑ(r) in a sum, sorted in decreasing order with repetitions. An empty list gives zero. Every history is replaced at the next level by finitely many children of strictly smaller weight. If the old list was nonempty, its largest weight strictly decreases or disappears, and the next sum is strictly smaller. This supplies one primitive recursive sequence of terms, starting at level one. PRWO forces some level to be empty.

All operations at a finite stage are primitive recursive. In particular evaluating a finite hereditary expression with new coefficients is recursion over a finite tree using exponentiation. The sizes may be enormous. One can bound intermediate values by iterating an elementary majorant once per syntax node. No unbounded search for a terminating run is involved.

## 5. Reverse direction — putting arbitrary terms on the line

We first allow a new token to carry **any** numeral below the right neighbor’s numeral. We also permit any finite initial labels within the appropriate digit limits. To recover the prescribed rule replay the same gaps from the maximal initial labels, always using the immediate predecessor. All actual labels continue to dominate the intended ones, because each digit shift is an order embedding. For hereditary digits choose the initial n at least the maximum initial numeral and the required board length. Extra tokens at the right are ignored. For n arrows choose n large enough for the length and the digit width and pad with leading zeroes.

Maintain a sorted collection of terms including 0 and 1. Reserve physical positions 0 and 1 for these values. A few unused tokens can be put after them. Include the summands and all shorter sum prefixes of each represented term and recursively include the coefficients in the hereditary expressions of its principal summands.

The following rule assigns a numeral to a positive term x. A **single high principal** x=ϑ(A+b) uses the full argument A+b, with each coefficient encoded by the current position of its term. Every other x uses just one digit determined by its last principal summand t.

| Last summand t | Term named by that digit |
|---|---|
| 1 | 0 |
| Low ϑ(d), with d>0 | d+1 |
| High t ending a sum with a nonempty prefix | t |

Include those extra named terms in the collection as dependencies too. For a low term with d>0 we have d+1<ϑ(d), since ϑ(d) is a limit principal. Adding d+1 needs only d and the unit summand, so closure remains finite. Every actual reference is strictly to the left. Exponents in polynomial arguments stay literal. In hereditary arguments, fixed coefficients 0 and 1 are correctly represented by their physical positions.

**Why use d+1?** The digit used for the last summand is strictly increasing in that summand. For low versus high, ϑ(d)<t implies d+1<t since t is a limit. Conversely t<ϑ(d) for high t implies t≤d by comparison, hence t<d+1. Using d would allow an unwanted tie at d=t.

**Installation lemma.** Suppose all proper dependencies of a missing x are present, and a larger term is present. Then x can be inserted in its correct place by one relaxed move.

Let y be the next larger term in the collection. All proper dependencies of y are strictly below x, since there is no represented term in between. If y uses a single digit, its shorter prefix is below x. In the interval between that prefix and y, the last principal of x must be smaller than the last principal of y. This follows by lexicographic comparison of sums.

In this case x cannot be a single high principal. If y ends in a high summand in a longer sum, that summand is already below x. If y ends in a low summand ϑ(d), then d<x and hence ϑ(d)<x for high x. Both possibilities contradict the comparison of last summands. Thus the single-digit rule gives a strictly smaller digit at x.

If y is a single high principal, any single digit for x is smaller than y’s argument. If both are single high principals, the argument of x must be smaller. Otherwise the strictly smaller coefficients of y, all below x, would give y<x by the comparison lemma, or equal arguments would give equality. This proves legality in every case.

The important consequence is that a term below the current maximum can be installed by adding its missing dependencies in increasing order. The number of new tokens is bounded by a constant times its ordinary expanded syntax size, counting an occurrence of a summand, a prefix boundary or a coefficient as a node. Repeated occurrences can share tokens. A finite set of unrelated terms previously installed does not interfere.


## 6. Paying for installation with just one unmarked move

An unrestricted sequence of primitive recursive terms could have very large jumps in size. Two independent devices handle this. First slow the descent so that successive terms fit a growing budget. Then provide the budget using the marking rule itself.

### Slowing a proposed descent

Let a₀,a₁,… be the output of a primitive recursive program. We reason about arbitrary finite strictly descending prefixes. For each i replace aᵢ by a block of terms

> ϑ(Ω·(aᵢ+1)) + c

where c runs down a finite clock below ω^ω. The leading terms decrease strictly between blocks by the comparison rule. Each is at least ϑ(Ω), hence larger than every clock. This replacement works already with two arrows. The clock is written as a sum of low terms ϑ(j)=ωʲ for finite j.

Here are explicit size details. Write F₀(x)=x+1 and Fₖ₊₁(x) for x iterations of Fₖ starting at x. Choose a fixed k large enough that for x=i+2, Fₖ(x)−x exceeds the expanded syntax size of aᵢ₊₁. This is the usual finite-level domination of primitive recursive functions, applied to the size function plus x+1. The index can be increased to handle small inputs since x≥2. See [Rathjen, Goodstein revisited, Lemmas 3.2–3.3](https://arxiv.org/pdf/1405.4484). One can obtain a dominating index by induction on program construction, raising it for composition and primitive recursion. For the uniform assertion over program codes, PA proves totality of the two-variable F by induction on k with all x quantified. It also proves by induction on the definition trees that such a finite level suffices. This only uses the finite hierarchy of iterates.

Start the clock with one task k and counter x. Process the rightmost task. For j+1 replace it by as many copies of j as the current counter. For 0 delete it and increment the counter. Pending tasks are nonincreasing from left to right. The sum of ω to their respective powers decreases at each step. Record the nonempty stacks before processing. The counter finishes at Fₖ(x), so the number of recorded steps is at least Fₖ(x)−x. This evaluation and its length are primitive recursive for each fixed k, by the same iteration recursion.

At global step s of the slowed sequence, the counter is at most 2s+2, since i≤s. Each of at most s earlier expansions in the current block added at most 2s+2 tasks. The task indices are at most k. Thus clock syntax size is bounded by a constant depending on k times (s+1)². Except at the first block, the syntax size of aᵢ is at most s by the preceding block’s length. Absorb a₀ into the constant. There is consequently a constant C for the program such that installing the next term, including its dependencies, requires at most C·2ˢ insertions. Only the elementary bound of a quadratic by a constant times 2ˢ is used here.

For the n-arrow variant one finite width suffices for the entire descent. Choose w≥2 with the first term below ϑ(Ωʷ), for example greater than all polynomial degrees in its syntax. Any later smaller term also uses only degrees below w. A principal with argument ≥ Ωʷ has value at least ϑ(Ωʷ), since the highest finite exponent in that argument is at least w and its value exceeds this exponent. Apply this to subterms as well. The extra leading term and clocks use at most two digits.

### The actual rounds

Call the slowed terms x₀,x₁,… . Set up the closed collection for x₀, including the inert first two positions. Between those positions and the other terms reserve four extra tokens at positions 2,3,4,5. Give the last one value 1. It will serve for padding. To the right of the collection put an anchor carrying one digit naming x₀. Then put S spares carrying the single digit 4, where S≥C+2 and S≥2. All slowed terms exceed 1, so their positions exceed 5.

At stage s the anchor points to xₛ. There are q=S·2ˢ fresh spares immediately to its right. All of them are left of the last mark, if there is one. Use the spares from right to left. Each supplies four consecutive marks. Insert just before that spare with value 3, then before the new mark with value 2, then 1, then 0. These are the second moves of four successive rounds. This gives 4q first moves, used as follows.

1. Install xₛ₊₁ and its missing dependencies, using at most C·2ˢ moves.
2. Just before the old anchor put the new anchor with a single digit naming xₛ₊₁. This digit is smaller than the old one since xₛ₊₁<xₛ.
3. Still inserting immediately before the old anchor, add 2q spares with digit 4. The old anchor’s digit is greater than 5.
4. Use any surplus first moves to insert zeroes just before the reserved token carrying 1.

The cost before padding is at most C·2ˢ+1+2q ≤ 4q. The new block is between the new and old anchors, hence entirely to the left of the last mark. All the first moves were to the left of the old anchor. The prescribed second moves remain available because the spares’ digits 0 through 4 have not shifted. The next stage can start.

The initial board is finite and depends only on the program and its first output. Choose n as in section 5 and replay every relaxed move by the actual predecessor rule. Arbitrarily long descending prefixes would give arbitrarily long legal plays from this **one** n, contradicting the finite principle. Everything here concerns finite transcripts. No infinite strategy or model is part of the finite assertion.

## 7. Arithmetic strength and prior art

The two directions establish the PRWO comparisons in the table. In particular the two-arrow reduction, together with the standard ordinal analysis summarized in [Friedman, Boolean Relation Theory and Incompleteness, Theorem 0.9A.2](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/0EntireBook061311-wh0yjy.pdf), gives the proposed equivalence over PA with 1-consistency of ATR₀. His Theorem 0.9A.6 also gives a 1-consistency calibration for the small Veblen level, in his conventions for Π¹₂-TI₀. The proof above uses the principal-valued ϑ convention. In particular the two-arrow identification does not depend just on agreement about the name Γ₀.

### What the hereditary version gives beyond this

The closest prior work I found is [Fernández-Duque and Weiermann, The fractal Goodstein principle, arXiv:2508.14768, version 4](https://arxiv.org/pdf/2508.14768). They already obtain a numerical Goodstein process independent of KP using ordinary exponentiation, varying bases, and digits that themselves change. Their greedy construction creates bases at many positions simultaneously. Section 8 discusses finite truncations and §9 asks how sparse the creation of bases can be made in their framework. The process here inserts one new digit position at a time and allows a choice of where to insert. The marking condition is an extra ingredient. I do not claim to resolve their sparsity problem for their own process.

**Reduction.** Their Theorem 1 assigns a decreasing sequence oᵢ(Gᵢ(m)) of principal-collapse terms below Bachmann–Howard as long as the greedy process is positive. See Definition 4.7, Propositions 4.11 and 4.16, and the proof of Theorem 1. These terms can be generated primitive recursively in the step number for each m. The following details explain the effectiveness needed for this transfer.

- Use the finite truncation in their §8, proof of Theorem 2′. Start with the singleton base hierarchy {2} and cutoff m. At the next step retain the greedy successor constructed through the current cutoff, and advance the cutoff by their upgrade operation. Their Lemma 3.8 gives agreement on the needed segment. The cutoff bounds the current argument by monotonicity, since the actual process also subtracts one.
- In Definition 2.10 the successive finite stages are computed by recursion over the bounded segment. Finding the least positive multiple of a current base strictly above the upgraded predecessor is integer division plus one followed by multiplication. Upgrades recurse on smaller integer components, with the new hierarchy fixed during each such call. One can tabulate them in increasing argument order. These finite lists, their cutoffs and their iterates are primitive recursive.
- Definition 4.7 computes the upper ordinal labels by recursion on the input number. Its operations are hereditary base-Ω evaluation, bounded search among previous bases, ordinal sums and a natural sum with a countable term. The latter merges the principal summands of the countable tail in decreasing order. Thus all are operations on the finite syntax of section 3. The ordinal label on the required segment only reads the hierarchy up to that argument.
- The comparison and equality for a single step in their proof of Theorem 1 use finite term inductions. Apply the hereditary principle’s reversal to these labels, repeating zero after termination. PRWO rules out perpetual strict decrease, so the greedy process terminates.

On this reduction the hereditary assertion is unprovable in KP by their Theorem 2. The transfer uses their preprint argument, including the finite-segment observation in §8. I have not mechanically checked that argument. Independence from KP alone would not give an equivalence with arithmetic soundness for KP.

### Other precedents and what might be distinct

- [Freund, Predicative collapsing principles](https://arxiv.org/pdf/1906.07448) already exhibits the significance of very small ordered constructions. Theorem 2.6 uses pairs for epsilon numbers and Theorem 3.5 uses two copies of pairs for the Γ hierarchy. In the present game, repeated insertions between fixed neighbors have to be handled as well. That is why simply identifying arrow pairs with pairs in a known fixed-point theorem would be insufficient.
- [Aguilera, Freund, Rathjen and Weiermann, Ackermann and Goodstein go functorial](https://arxiv.org/abs/2011.03439) study Goodstein processes along variable systems of order embeddings. Order-preserving transport of digits has substantial prior art.
- [De Smet and Weiermann, Goodstein sequences for prominent ordinals up to the Bachmann–Howard ordinal](https://www.sciencedirect.com/science/article/pii/S0168007211001709) is a further precedent for the target strength. The finite insertion rule, the ranking for repeated headers and the reverse installation proof are the particular constructions investigated here.

## 8. What remains of the large-cardinal motivation?

In the Martin–Steel construction an ordinal strictly below a transported earlier ordinal can itself help determine the next transformation. Here an inserted numeral lies below the old numeral, while the insertion transports all later numerals. The new position can immediately occur as a digit in another move. That is the specific feature retained. I chose lexicographic comparison, borrowing and the two-move schedule. They are not consequences of the Woodin proof.

The calculation also shows where this route stops. All those transports can be assigned permanent ranks using one ordinary collapsing function. They do not yet implement the operation that produces a new homogeneous representation of the complementary projection. A proof of Woodin strength would need something beyond this particular rule. The finite object itself asks only about positions and arrows. No diagram of a universe, satisfaction test or externally chosen family of operations occurs in it.

## 9. Checks

The companion Python program replayed 320 paired rounds in each of the two-arrow and hereditary versions and checked 2,354 missing-term insertions. It checks that old interpreted numerals are unchanged by insertion, verifies the corrected rank on sample histories and tests the missing-term insertion lemma on dependency-closed collections, including hereditary exponents. It also replays a descent through high principal terms and ordinary sums with the actual predecessor rule. It uses a constant bank of spares for the short sample transitions. The general proof allows that bank to double. These checks do not establish the transfinite classification.
