# Report: How long can a finite increasing map keep moving? (the lower bound)

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/commuting-squares/finite-squares.md`, last changed at commit 000b7084cfae. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh reader that took no part in the work
other vendor: yes
claim: PA proves that principle P implies uniform Σ₁ reflection for ZFC with a proper class of strongly uplifting cardinals
verdict: holds as written

This verdict assumes the parts of Hu's preprint that the argument takes over without change. I read those parts and saw no error in them, but I did not referee them in full. The count is 0 errors, 0 gaps, 3 minors.

## The claim in my own words

Fix a positive integer s. A subset of {0, …, s−1} is read as the map that lists its elements in increasing order and then takes the value s. The point c(f) is the first point that f moves. A family is admissible if for all f, g in it there is an h in it with hf = fg and c(h) = f(c(g)). Principle P says: for every n, some admissible family has a member f with 0 < f(0) < … < fⁿ(0) < s.

Let T be ZFC plus "above every ordinal there is a strongly uplifting cardinal". The claim is that PA proves: if P holds, then every existential arithmetic sentence with a bounded matrix that T proves is true. This is one statement about all proof codes and all numerical parameters.

P is Delayed Deletion in other notation. Put f = a and g = b. Then the two equations on the principle page are the two equations above, and "first bit 0 and k passes leave an item" is the condition on the orbit of 0. I checked this translation directly, including the order of composition.

## What I read

- All of `finite-squares.md`, and `principles/dd.md`, `definitions/strongly-uplifting.md`.
- Hu's [preprint](https://hexagonmath.org/pdf/2612.03816v1), version 1: section 3.1 and sections 5 to 9. It was read online. It is a preprint, not a refereed paper.
- Definition 1 of Hamkins and Johnstone, [Strongly uplifting cardinals](https://arxiv.org/pdf/1403.2788). It agrees with the definition used in section 6.1.

I did not read any other report on this claim. I did not read `square-extensions.md`, `square-upper-bounds.md` or `orbit-split.md`. The lower bound does not use them.

## Checked

**Section 1.** Dropping "=" to "≥" in the second condition is harmless, as stated. The values D(1) = 2, D(2) = 3, D(3) = 5 hold. A search of my own through every family at s ≤ 4 gave the longest orbits 0, 1, 2, 2, and the 26-map family at s = 5 reaches 3.

**Section 2.** My own script confirms that the family is admissible and confirms all seven forced entries.

**Section 3.** The closure under composition keeps (1): lifts through a product and lifts of a product both work, and c(uv) = min(c(u), c(v)). Implication (3) follows. Images of edges are edges, and edges compose with any choice of the lift, including the strict inequality that is needed in the middle. In the orbit lemma the displacements do increase, the last move of each position stays below the next entry, the shift P fixes the base column, both cells are eligible at the first synchronized column, and x truncated blocks witness admission. I also checked the index arithmetic by script for heights 6 to 11.

**Section 4.** I compared each item with Hu's sections 5 and 6, looking for uses of laws that P lacks. The compression lemma, Lemma 5.2, the comparison Lemma 6.1, the complementarity of signs and the guarded signs use only composition, one commuting lift at a time, and (3). Where Hu writes the product of two rows, any lift works. Hu's third law, which makes iterated products coherent, is used in his text for records and for a repeated transport of the shift. Both uses are replaced here.

**Section 5, the new part.** This is where I spent most of the effort.

- *Records.* A record stores one prefix, its parameters and its cell. It stores no map. So the stored data compose exactly under transport. A map that fixes everything below the time v leaves the data literally unchanged, because the prefix and the time of the parameters lie below v. This is the point at which Hu needs the third law, and it is not needed here.
- *Readings.* Covariance uses one lift of W through L. Condition (6.2) of Hu uses WL as the new witness, which fixes everything below the first movable coordinate of the cell. The lower range does not change. Monotonicity in the inputs and in the last coordinate holds. The premises of (5) have rank at most b − 1, so the stored prefix is long enough.
- *Admission.* Each of D₁, D₂ reverses an implication twice, so truth passes from Lλ to λ. The storing step and the converse step of item 2 hold with a lift of W through Q, which fixes everything below T₀ because Q sends the first movable coordinate to T₀. Item 3 gives both clash conditions, and full qualification after two edges. There is no circle: the domain is enumerated before any record is looked up in it, and strictly later slots are handled first.
- *First closure.* The map W of position two fixes everything below O₀, so it fixes the cells of the inputs and only extends the parameters. The times are in the right order: the whole chain up to Tᵐ is sent below F₂, and the time WT₀ comes after F₀. So the comparison can be strengthened as the text says. The cost is m + 1 edges.
- *Second closure.* The choice w₁ = u, w₂ = Iu under the action Q violates (5). I checked the time of each label, that IQ = QW gives the right parameters, that QA is the image of T under I through position b, and that the lift of Q through itself gives low qualification of the middle pair. Low qualification of Qu is not needed, and the text rightly says that (5) has no such premise.
- *Conclusion.* The compressions and the branching on the two guarded signs give L₀ and D₂, then full qualification, then correct readings. The bound on edges depends only on the formula.

**Section 6.** The two changes to Hu's section 8 suffice. I checked that one lift P′ of the shift keeps the chain, the cells, the cut, every pairing and every record, and that the fixed-point and elementarity parts of Lemma 8.1 use nothing else. The comprehension (4) gives the unary and the binary form that Hu's sections 9.1 and 9.2 use. The graph of the embedding is not needed there. For the binary form, the reflection through h works because h fixes the label whose row is squared.

**Section 6.1.** The sets in the argument lie where the text says. The constructible power set of an ordinal below κ₀ belongs to the old rank, so h fixes it and its elements. This gives regularity and the strong limit property. The transfer of the satisfaction formula once by inclusion and once by h covers all internal codes and assignments. For a given θ and A the extension exists in C₂, and it reflects to C₁ with κ₀, A, θ as parameters. The quantifier over θ and A is outside this step, so its order is right. The passage from C₁ to a proper class in C₀ is correct.

**Section 6.2 and section 7.** The failing trial keeps its own input x, and the contradiction uses one trial. The induction on proof lines uses one arithmetic satisfaction predicate of fixed complexity, so it covers nonstandard proof codes. The bounds with D(N(H)) and the domination statement follow.

## Not checked

- Hu's sections 5, 6, 8 and 9 line by line as a referee. I followed each step that the argument takes over, and I know of no error in them. A flaw there would affect this result too.
- The standard theorem that L satisfies ZFC, in its uniform form over PA. I took it on trust.
- The upper implication, from the Laver period statement to P. It is not part of this claim. I only saw that the cited equations say what is needed.
- No part was checked by machine beyond the small finite cases named above.

## Findings

No error (false step). No gap (step not justified).

1. Place: section 5.3, first line, and section 6, first bullet ("require just an earlier edge O → U").
   Problem: minor. The text does not say that O is an available column, that is, that the base column has an edge to it. The argument needs this, because the witnesses must fix the base column to belong to M. Hu's text says it. Section 4 supplies it only by convention.
   Repair: write "available" in both places. Transport and the moving of the start preserve it.
2. Place: section 6, "Assume failure at every length".
   Problem: minor. Hu's trial carries the number s, which fixes the whole table. Here s does not fix the monoid of maps. The text does not say that the finite monoid is part of the data of a trial and of a realization, and that it stays the same under transport.
   Repair: add one sentence. Every step already acts inside one monoid, and the number n of a base chain in Hu's section 5.2 is then computed in that monoid.
3. Place: section 5.2, item 3.
   Problem: minor. Inputs outside the range x, y < c are not mentioned in the two clash conditions.
   Repair: add that the constant answers, false and true, satisfy both conditions there.

## What the result depends on

- Hu's preprint, sections 5, 6, 8 and 9. Not refereed.
- No other result in this repository.

## Confidence

About 90 percent that the argument is correct, given Hu's sections, and about 85 percent with them included. These numbers are judgments, not measurements. An error in Hu's enumeration of labels (section 6.1) or in his request construction (section 8.1) would lower them most. So would a use of the third law in those sections that I overlooked. A line-by-line report on Hu's sections 5 to 9, or a formal proof of the record lemma, would raise them.

This report changes no status. That step is left to the job that collects the reports.
