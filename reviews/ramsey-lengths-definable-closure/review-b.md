# Report: Ramsey lengths with closure under definitions only: no strength is left

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/weakly-compact/ramsey-lengths/ramsey-lengths-definable-closure.md`, read before its first commit, in a working copy at commit b03643d36859 (SHA-256 of the file read begins 04165d164f13). Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), reader b, a separate instance that took no part in the writing and did not open the other report
other vendor: no. Writer and reader are the same model, so this reading is not independent
claim: Over ZFC, for Ramsey lengths with "greedily closed" replaced by "closed under first-order definitions with parameters": Theorem A (the statement holds for every m, with the real algebraic numbers as one witness), Theorem B (every countable structure on an infinite linear order has a countable elementary extension with such a family, for all numbers of arguments), Corollary C (the colorings may come from a greedily closed subfamily), Proposition D (the witness of Theorem A fails for triples), Proposition E (what least elements give back)
verdict: holds as written

## Checked

The whole note, with sections 1, 3, 4, 5 and 11 of the source note and steps (i) to (iv) of the note on greedy kernels.

**Definitions.** For a definably closed family every test is a member, also with repeated or permuted variables and fixed points. The graph of f is a subset of I × I and I is definable, so it is a test. From greedily closed to definably closed: step (i) of the greedy note needs two points of L, which exist. A relation definable over the tests is definable over the family, so the set of tests is definably closed, and it is countable.

**Theorem A.**
- Step 1: Y − X is monic in Y, so division works over K[X], and the remainder is q(X,X). The factor can be taken out completely, since p is not zero.
- Step 2: every segment K_{<h} is infinite, and the finitely many zeros can be avoided. The interval can be taken with d ≤ h.
- Step 3: p_i has a constant nonzero sign on pairs x < y from (c,d), so conditions p = 0 are covered too.
- Step 4: x/(1+|x|) is strictly increasing on both sides of 0, with values in (−1,1). The image lies in (c,d), which is inside I.
- The graph without a greedy kernel: both cases are right, and on an order with a least point the kernel is that point.

**Theorem B.**
- One step. All formulas in Σ are in the language of the given structure with parameters from it. Ramsey's theorem is used finitely often, for possibly different k, on an infinite set each time. The constants lie below h, so f maps the segment into itself. The order j need not be onto or definable.
- The chain. A point h with infinitely many points below it keeps this in later stages. The listing of the h is a routine one in which each h enters after it has appeared. (3.1) is the union theorem for elementary chains, used for Λ_n from stage n on. For Λ_{n+1} the chain starts at stage n+1, where f_n first has a symbol.
- Homogeneity. The quantifier order is right: first the formula, its parameters and h, then a stage m, then n ≥ m with h_n = h. The transferred statement is one sentence, because φ is fixed. Relations that are defined from an earlier f are treated at a later stage, so there is no circle.

**Corollary C.** Members of a countable elementary substructure of H_θ contain all kernels of their graphs, since the kernel on a well-ordered power of ω is unique. The reduction of a graph with parameter q to a graph on ω^{e+d} is right: arrows keep the first block fixed, and then the lexicographic order compares the second block. The displayed sentence passes to the extension and gives the kernel for the given q, also when q contains new points. The point c_q of the first step has infinitely many points below it for every choice of h_0.

**Proposition D.** Both cases were redone by hand. In the first, −1, y, z with 0 ≤ y < z give f(z) − f(y) > f(y) − f(−1) ≥ δ. In the second, x, y, 2 with x < y ≤ 1 give f(y) − f(x) ≥ f(2) − f(y) ≥ δ. Both contradict that K has no element above all natural numbers.

**Section 6.** The claim that the families of Theorems A and B have definable sets without a least point is right. For Theorem B it uses the point c_0, with infinitely many points below and c_1 above. I went through the proofs of Lemmas 1 and 2 of the source note and of the corollary on strong limits. Every set of which a least point is taken, and the function s of Lemma 2, is first-order definable from the given relations. No recursion is used. In Proposition E:
- the least point u(x) exists by regularity on the segment below a point above x;
- color "no" is excluded by f(y) ≥ y;
- 0, 1 and n+1 exist below ω_L, since ω_L is positive and has no immediate predecessor;
- c exists by regularity on L_{<ω_L}, which needs ω_L ∈ I, as assumed;
- leastness of c gives n with x ≤ f(n).

**Small computations.** The note has no script. I wrote two short ones, not kept in the repository.
- Theorem A: 300 random triples of polynomials of two variables with rational coefficients, each with up to three extra factors Y − X, and random rational h. The remainder agreed with q(X,X) in all cases. The embedding of steps 2 to 4, tested with exact fractions on 19800 pairs, gave one sign pattern for each triple and stayed below h.
- Corollary C: 400 random families of graphs on words of length 1 or 2 over two or three letters, with parameter words of length 1 or 2. Each slice of the large kernel was the kernel of the slice.

These are finite samples and prove nothing by themselves.

**Attempts to break it.** Segments with exactly finitely many points are excluded in Theorem B and do not arise in Theorem A. Colorings such as "y is the next point after x", "x and y lie on different sides of a parameter" and colorings defined from an earlier f give no counterexample. In the last case the homogeneous function comes from a later stage.

## Not checked

- Quantifier elimination for real closed fields, compactness, the Löwenheim–Skolem theorem and the union theorem for chains were taken as textbook facts.
- Theorem 2 and Corollary 3 of the source note, used only for the upper bound in section 7, item 1, were not read again.
- Whether the open question in section 7 is open in the literature. No search was made, here or by the writer.
- The base theory below ZFC, which the note does not claim.

## Findings

None of these affects a theorem, a proposition or a proof. They are suggestions about wording.

1. Place: "In short", last sentence.
   Problem: "The strength comes only from applying the greedy rule, or at least the rule of least elements, to the homogeneous functions themselves" can be read as saying that least elements already give strength. Section 7, item 1, says that this is open. What is shown is that without either rule for those functions nothing is left.
   Repair: "Without the greedy rule for the homogeneous functions themselves no strength is left. Whether the rule of least elements for them is enough is open."
2. Place: section 4, last paragraph, last sentence.
   Problem: "a truth predicate" is more than the paragraph supports. Sat in section 5 of the source note is truth in the bounded pieces below a point γ, and this is definable over a model M of ZFC. Section 4 of the source note also uses truth for structures on the whole order (in its Lemma 5). That need not be definable over M, by Tarski's theorem, for example when M satisfies V = L and the structure contains A and E.
   Repair: say "a truth predicate for the bounded pieces".
3. Place: "In short", "every initial segment of them is a Ramsey length".
   Problem: the definition and the proof are about segments L_{<h} with h in L. A segment cut off at a transcendental number is not covered.
   Repair: "every initial segment below a point".
4. Place: section 3, the choice of the h_n.
   Problem: it is not said that h_n must lie in the structure of stage n, which the step needs. "Countably many in all" is true, but the points are not known in advance.
   Repair: add "with h_n in the structure of stage n or h_n = ∞; list the points of each stage when it is reached".

## What the result depends on

- `results/weakly-compact/ramsey-lengths/README.md`: section 1 for the definitions, Lemmas 1 and 2 for Proposition E. Status there: checked by a second reader, of the same model as the writer.
- `results/vopenka/greedy-kernels/README.md`, steps (i) and (ii): used only for the comparison with the greedily closed version. I read these two steps and found no gap.
- Theorems A and B, Corollary C and Proposition D rest on no other result of this repository.
