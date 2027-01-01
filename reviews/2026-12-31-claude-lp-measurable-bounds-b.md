# Report: Leftmost Paths, bounds for L_d and L_d^+ by measurable cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/measurable/grid-and-path-windows/One-board-leftmost-paths.md` and `results/measurable/grid-and-path-windows/Grid-measurable-reflection.md` at commit 82e4558c5b5e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not see the other reader's report
other vendor: yes
claim: for each fixed d, PA proves that L_(d+1)^+ implies R(T_d) (d ≥ 0), and that R(T_d) implies L_d (d ≥ 1). ZFC with d measurable cardinals and a Ramsey cardinal above them proves L_d^+.
verdict: holds as written

Count: 0 errors, 0 gaps, 3 minor points. None of the minor points touches the truth of the claim. One of them lies in a side remark outside the claim.

Below, "one-board file" means `One-board-leftmost-paths.md` and "grid file" means `Grid-measurable-reflection.md`.

## The claim as I understood it

Challenger shows one board with d grids, perhaps one more entry of A, and a last entry of B that always offers every position. Keeper commits to one side and one bit strategy for it. Challenger then submits plays. For each play Keeper names a path of its own side. Challenger may attack a named path with an earlier candidate on the same play, from either side. In later rounds the named paths must have gained more marks than the old cut, and the attacking paths must have no mark in the new window. L_d says that for each number k of rounds some horizon N lets Keeper survive. L_d^+ is the version with the further A entry.

T_d is ZFC with at least d measurable cardinals. R(T) says that every halting claim proved by T is true. There are three assertions.

1. PA proves L_(d+1)^+ → R(T_d). The case d = 0 gives R(ZFC) from one grid and the extra entry.
2. PA proves R(T_d) → L_d. This follows from a proof of L_d in T_d.
3. T_d plus a Ramsey cardinal above d measurable cardinals proves L_d^+.

The number d is a fixed ordinary integer. Nothing is claimed uniformly in d. The lower bound uses only the truncations of one computable board.

## What I read and what I did not

Read in full: the one-board file, sections 1 to 8; the grid file, sections 1 to 7 and 9, and the principle page `principles/lp-plus.md`. I read sections 3 and 4 of `results/rw/replay-windows/numerical-finitization.md`, where the grid file refers for its cut construction. The one-board proof has its own version of both steps, so it does not depend on that file.

Read on the web: the statements and the surrounding pages of Theorems 5.2.32 and 5.3.12 and Exercises 5.3.4 to 5.3.6 in Martin's book *Determinacy of Infinitely Long Games*, and its definition of the difference hierarchy.

## Checked

**The upper argument (one-board file, section 2).**

- *Limits of counterstrategies.* For fixed k the cuts given to Challenger can be chosen as constants after passing to a subsequence. An attacking path whose grid indices escape has empty limit, by the delay rule. An attack from a fixed earlier entry with infinitely many marks in the limit would make that entry succeed earlier. An attack from the same entry has its first difference at or below the fixed cut, so the difference survives in the limit and contradicts the choice of the leftmost branch. Hence every quiet limit is finite. The next constant cut passes all inspections for large N. The argument needs only that the limiting infinite game is determined.
- *Position in the difference hierarchy.* Martin's definition makes a play winning when the first failing index, or the length if none fails, is odd. I checked the parity of all representations by hand and by a small script. For L_d both the payoff and its complement have length ω²d + 1. For L_d^+ the B payoff has length ω²d + 1 and the A payoff has length ω²d + 3. Both can be padded to ω²(d+1) + 1.
- *Theorem 5.2.32* needs at least α measurable cardinals above the size of the tree, and both the set and its complement at level ω²α + 1. This is met with α = d for L_d, since the tree is countable. So T_d proves L_d. With α = d + 1 it gives the weaker bound for L_d^+.
- *Theorem 5.3.12* needs, for every real a, a transitive proper class model of ZFC with α measurable cardinals above ω and a proper class of indiscernibles for the model and a. Its conclusion covers every level below ω²(α+1). Section 9 of the grid file gives this from a Ramsey cardinal θ above the measurable cardinals. I checked the coloring for all formulas at once, the truth lemma for the stretched model, well-foundedness, and the argument that predecessors form a set. The last one uses that θ is inaccessible, which holds for Ramsey cardinals. With constants for d measures in place of one, nothing changes.
- *From T_d to PA.* T_d proves L_d, which is a fixed Π⁰₂ sentence. PA finds, for each k, a T_d-proof that the search for N halts. R(T_d) then gives N.

**The preliminary board (section 3).**

- The access analysis is right. A committed side that steers into a test of the other side is beaten within five rounds. So every surviving commitment leaves open the main game and both tests for its own side.
- The clock forces the answer 1 on every input. With the count of marks as score, a live path must gain a fresh mark in every inspected window. For the first input i answered 0, two windows in a row would both have to contain i − 1.
- The clock entry, the tree entry and the dense path respect the delay rule. Legality depends only on the play through the last vertex.
- The tree code is injective, increases along branches, and orders siblings correctly. The fallback starts at 4, so it is to the right of every genuine path, which starts at 3.

**The cut and its base theory (section 4).**

- Two jumps exceed 2^p from cut 32 on, so the initial segment is closed under exponentiation.
- The score makes the enumeration of a live path total in the cut. Mere unboundedness would not be enough at this point, as the source says.
- An earlier coded branch has an internal representative. Cutting it before its first illegal vertex does not change it inside the cut. The fair history contains the attack at a late enough cut, so its marks are bounded there. This is a contradiction.
- The step to ACA₀ uses only competing branches whose finite initial segments have codes in the cut. The branch used there is a finite piece of the returned branch, one change, one witness and a default tail. It meets that condition. The returned function is coded because the internal list of marks can be read as a table.
- The step to Π¹₁ comprehension works. At the choice for index s, the earlier coordinates contain digits only for indices below s, so the replacement changes nothing before that choice.
- Both steps use tests for the committed side alone, whichever side it is.

**The main game (section 5, with sections 3 and 4 of the grid file).** The source names this as a main point to audit.

- *Common good points.* For a winning strategy of I, outputs at a coordinate are well-orders when all earlier orders of II embed in X. For a strategy of II the current order of I is added to the condition. This matches the order of the tests and the rule for ties. The combined tree of witnesses and descents is well-founded, and its Kleene–Brouwer order bounds each output. Children are ordered by their labels and not by the output order, but the sum of the subtrees still dominates the supremum, which is enough.
- The iteration is given by a recursive program. Its totality is an arithmetic statement and the well-foundedness of its values is Π¹₁, so both inductions are available under Π¹₁ comprehension. No choice of a sequence of reals is hidden.
- The block endpoints below θ have order type exactly θ. Each endpoint and θ itself are good. In row n the earlier rows have the preceding point as a common bound, and only finitely many orders of the current row matter. In a first row the earlier blocks have a common bound. So the extra block index is harmless.
- *I cannot win.* The selected map depends only on the tail of the attacked block, its limit and the other blocks. All the variations used keep these fixed. If the comparison bit is 0, the map would be nonincreasing along the sequence and so eventually constant. If the bit is 1, it would embed θ into an ordinal below θ.
- *II's strategy.* One family of separated sequences is realized against every opening of I. The model and the auxiliary structure do not depend on the type h or the bit b. So there is no bad map of any of the d + 1 types for the same model. This is the step that replaces the second game of the grid file, and it is sound.
- *The last test.* On well-ordered inputs a win for II has an arithmetically checkable certificate, and certificates are unique up to isomorphism. Arithmetic transfinite recursion constructs them along λ and along formula depth. Nonstandard formula codes are covered, since the depth runs over the number sort of the theory itself. This is the other point the source names.

**Reflection (section 6, with sections 5 to 7 of the grid file).**

- The tag and the labels of a choice stabilize. A tuple length that is nonstandard from outside is covered by one definition with a number parameter and arithmetic induction.
- Elementary levels, Separation, Replacement, Power Set and Choice follow as stated, in the language with the d predicates.
- Each μ_i is an ultrafilter in the model and is complete below κ_i. The proofs apply regressive maps whose graphs belong to the single model, and for those the no-bad-map property was shown. So the model has d distinct measurable cardinals. For d = 0 only the last block is used.
- Satisfaction is available for all internal formulas and the ω of the model is a coded copy of the number sort. Soundness for internal proofs gives R(T_d) in the cut. R(T_d) is one Π⁰₂ sentence, and a counterexample below k would persist to the cut. So PA plus L_(d+1)^+ proves it.

**Outside the claim.** I also read the reduction to the literal one-board game and the failure of simultaneous commitments in section 7. Both are right as far as I can see.

## Verified independently

A script of my own (11 seconds) confirmed the following.

- The two clock paths with opposite answers cover every position from 3 on, for message lengths 0 to 4 and all inputs.
- For message cuts 32 to 36 and every possible first input with answer 0, no choice of later cuts passes two inspections of both plays.
- The jump inequality holds for cuts 32 to 3,999.
- The tree code is injective and orders siblings correctly for all nonempty sequences of length at most 4 with digits 0 to 3.
- The parity representations of section 2, padded ones included, agree with the first-success rule on 20,000 random patterns of successful entries.

## Not checked

- The proofs of Martin's theorems. I compared the statements with their use and took them on trust.
- That the leftmost path principle is equivalent to Π¹₁ comprehension over RCA₀, cited from Towsner. The argument does not use it.
- Section 8 of the grid file (stationary homogeneous sets). The claim does not use it.
- The one-board file's remark that ZFC proves the version in which Keeper may choose the side separately for each play. Its short reason looked right to me, but it is not part of the claim.
- No part has been checked in Lean.

## Findings

1. Place: one-board file, section 7, "What one ordinary grid board can pack without changing its scoring rule", the paragraphs "Keeper must commit to virtual A" and "With virtual A chosen".
   Problem (minor, outside the claim): the word "virtual" names the wrong thing. In role 1 the physical side A plays the virtual side B. The proof there works if Keeper commits to *physical* B: then Challenger controls the role bit and can play the two roles against each other. If Keeper commits to physical A, then Keeper's strategy sets the role bit, and Challenger cannot try both roles. As written, "a virtual B commitment" includes that second case, where the argument does not apply.
   Repair: write "physical A" and "physical B" in these sentences. The following paragraph then reads correctly, with role 0 as a designation of A and role 1 as a designation of B.
2. Place: one-board file, section 3, "The tree test", the address of a membership bit.
   Problem (minor): the coding of nodes by addresses is called only "a fixed primitive coding". Causality needs the address h of node u to satisfy h + 3 ≤ 4c(u) + 8, and the same for all its prefixes.
   Repair: say that the address of u is c(u). Then the bit is read at time c(u) + 3, and prefixes have smaller codes.
3. Place: one-board file, section 5, "Why I cannot win" and "What a II strategy supplies".
   Problem (minor, presentation): the text says that the earlier argument "still applies" and leaves out two facts that carry the proof. The good points are good uniformly over all openings (h, b). The row suprema, the model and the auxiliary structure do not depend on (h, b).
   Repair: add one sentence with these two facts. They hold, as noted above.

## What the result depends on

- Sections 3 to 7 of the grid file for the lower bound and section 9 for the indiscernibles. Status: draft. I read these parts here, and this verdict covers them as far as the claim uses them. It does not cover the grid file's own theorem about G and G^+ as a separate claim.
- Martin's Theorems 5.2.32 and 5.3.12, published in his book manuscript, taken on trust.

## Confidence

About 88 percent that the three assertions hold by these arguments. The remaining doubt is mostly about the lower bound. It is a long argument given in compressed form, and the certificate step is described and not written out.

What would change the verdict: a place where the selected bad map depends on more than the tail of its block; a failure of the uniform bound for some coordinate at the start of a new block; or a clause of the certificate that is not arithmetic in the coded data. I looked for each of these and found none.

This report changes no status. The orchestrating job decides on the status lines after both reports are in.
