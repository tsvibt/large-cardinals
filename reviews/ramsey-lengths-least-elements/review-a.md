# Report: Ramsey lengths with least elements: homogeneous sets cost nothing, their listing functions are the open part

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/weakly-compact/ramsey-lengths/ramsey-lengths-least-elements.md`. The note was not yet committed when it was read. It lay on top of commit 2a84b2358a0b, and its SHA-256 begins 9129579c8118. Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), reader a, a separate run that took no part in writing the note
other vendor: no. The reader is the same model as the writer, so errors typical of that model may have been missed twice
claim: Theorem F (ZFC): there are a countable well-ordered L, points h_0 < h_1 < ... and countable definably closed families F ⊆ G with least elements, G greedily closed, such that for I = L or L_{<h_n} every relation in F in any number of arguments has an unbounded homogeneous set in F, whose increasing list is in G, and partial functions in G from bounded powers into I are bounded in I. Proposition G: in this F no such I is a Ramsey length. The strength of DL^LE_m stays open.
verdict: holds with repairs named

The proofs of Theorem F and Proposition G hold as written. The repairs concern the restated definition in section 1, which makes the question called open trivially true (finding 1), and two sentences around the theorem.

## Checked

All of sections 1 to 7 was read, and every step of sections 3 to 5 was redone by hand.

* **Two forms of (LE), section 1.** Cutting at a point of X is definable, so the forms agree. Least words exist, because projections are definable.
* **(3.1).** This is the game argument for a sum of two orders with unary predicates. Empty intervals cause no trouble.
* **(3.2).** With q ≥ 1, a first move at the first point must be answered by the first point, because one more round would expose a smaller point. So q rounds remain with the first points named. With q = 0, depth 2 suffices. All intervals that start at some x_i are nonempty. The only one that can be empty is [0, x_1), and it has no named point.
* **Lemma 1.** The relation ~ is transitive, because equality at z passes to all larger z by (3.1). It has finitely many classes, because κ is a limit. The sort E and then E' are unbounded, because finitely many pieces cover an unbounded set. In the recursion, regularity of κ is used for fewer than κ conditions. For y < y' in H, g(y) < y', so t(y,y') = t(x_0,y') = t_0. The argument covers κ = ω and κ = Λ. One H serves all three kinds of types, which was the step the author doubted.
* **Order of choices in section 4.** R is given first, then 𝔐 and r, then Ĥ. Ĥ is in N by elementarity, as κ and R̂ are in N. It is a basic set of F because every subset of Λ that lies in N is basic. There is no circle.
* **Parameters.** Each one lies in L = Λ ∩ N, so its singleton is in N.
* **(4.1).** The Tarski-Vaught test applies. It gives that G is definably closed, F ⊆ G, H is unbounded in I, and the restricted list is a bijection from I to H.
* **Greedy closure of G.** The lexicographic order on Λ^d is a well-order, so the kernel exists, is unique and lies in N. "K is a greedy kernel" is a first-order sentence about the edge relation, K and <, so it passes to L.
* **Part 3.** κ is Λ or a point of L, so "partial function from a^k to κ" passes up to Λ. The set of k-tuples below a has size below κ, also for κ = ω. The bound passes down to N.
* **Base theory.** ZFC suffices. Choice is used for the regularity of successor cardinals and for N. The remark that ℵ_1 is enough for two lengths is right: then L is ω_1 ∩ N, with the segment ω.
* **Proposition G.** "Always true" fails at the three points f(0) < f(1) < f(2). "Always false" gives f(j) ≥ 2j. There are C + 1 numbers j from C + 1 to 2C + 1, and C does not depend on n. Two of them share both types, and f takes the same value at both. This is a contradiction, also when f(j) is infinite and when f(j) = n.
* **No pairing function in F.** At most C' pairs have a value ≥ n, and by injectivity at most n have a smaller one. The count is right.
* **Section 6.** A Sierpiński coloring of ℵ_1 in N shows that L_{<h_1} is not a Ramsey length for G. A positive answer to the sub-question on ω_1 does give DL^LE_1: the existence of parameters for f is first-order over the structure, so it passes to a countable elementary substructure.

## Not checked

* No literature was searched. The remark about Shelah's work is taken as the note gives it, from memory.
* The textbook facts (games for sums of orders, elementary substructures of H_θ) were used from general knowledge and not looked up.
* The lemmas and the upper bound Con(M_m) of the source notes. Theorem F and Proposition G do not use them.
* The test case on (ω_1; <, x ↦ ω·x) at the end of section 6, which the note leaves unsettled.
* The note has no script of its own, so none was run.

## Findings

1. Place: section 1, the paragraph "DL^LE_m says", from "That is, for I one of these orders".
   Problem: the definition in the README requires that a Ramsey length has at least three points. The restatement leaves this out. As restated, DL^LE_1 is a theorem of ZFC. Take L = ω and the arithmetical relations. This family is definably closed and has (LE). Arithmetical colorings of pairs have arithmetical infinite homogeneous sets (Jockusch, cited from memory), so L is a Ramsey length. The segment L_{<2} has only one pair, so the identity serves. The segments with 0 and 1 points are also free, so even m = 3 holds. The sentence "The question is whether ZFC proves DL^LE_1" would then have the answer yes.
   Repair: write "for I one of these orders, each with at least three points". Nothing in sections 3 to 5 changes, since all orders there are infinite. By Lemma 1 (b) of the README a Ramsey length with at least three points has no last point, so it is then infinite.
2. Place: section 7, item 2, "Theorem F is not an instance of DL^LE_m, by Proposition G".
   Problem: Theorem F has two families, and Proposition G speaks only of F. For G the note treats only I = L_{<h_1}. A reader may ask whether L with the segment ω is an instance for G.
   Repair: add that L itself is not a Ramsey length for G. Since ℵ_{ω+1} ≤ 2^{ℵ_ω}, there is a Sierpiński coloring of ℵ_{ω+1} with no homogeneous set of full size. By elementarity one is in N. A homogeneous strictly increasing f in G would be the restriction of one on Λ, which is impossible. The same argument excludes every L_{<h_n} with n ≥ 1.
3. Place: section 6, second paragraph, "a homogeneous set of full length. For I = L_{<h_1} there is a counterexample".
   Problem: I is countable, and the sentence does not say where the homogeneous set is looked for. The argument shows only that no list of length I is in G. It excludes nothing outside G.
   Repair: write "a homogeneous set of full length whose list is in G".
4. Place: section 4, part 3, "a partial function from a^k to κ" (minor).
   Problem: a^k can be read as ordinal exponentiation.
   Repair: say "from the k-tuples of points below a".

## What the result depends on

* The definitions in `results/weakly-compact/ramsey-lengths/README.md`, section 1, and in `ramsey-lengths-definable-closure.md`, sections 1 and 6. No result of either note is used in the proofs of Theorem F and Proposition G.
* The statement that DL^LE_m is open is the author's report of what was found. It is not a claim that this report can confirm.
