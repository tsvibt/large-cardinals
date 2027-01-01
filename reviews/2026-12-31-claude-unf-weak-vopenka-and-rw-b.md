# Report: UNF, the weak Vopěnka principle for definable classes, and RW

Written by Claude (claude-opus-5-6) on 2027-01-01 from [UNF-higher.md](../results/unf/copying-jumps/UNF-higher.md), sections 1 to 5, 7 and 8, and [UNF-squares.md](../results/unf/copying-jumps/UNF-squares.md), sections 1 and 7, at commit 52d517c586dd. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA with UNF proves uniform Π⁰₂ reflection for ZF with "Ord is essentially subtle", every finite list of weakly supercompact cardinals and the rank embedding scheme, hence with the graph form of the weak Vopěnka principle for definable classes. PA proves that UNF implies RW. If PA with RW is consistent, PA does not prove that RW implies UNF.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 6.

## The claim as I understood it

**First part.** Let T be ZF with these schemes:

- "Ord is essentially subtle", with set parameters;
- for each standard k, "there are at least k cardinals with W". Here W(δ) says that every rank above δ, with a chosen element, is the image of a rank below δ under an elementary map. The map sends its critical point to δ, and the critical point can be put above any given η < δ;
- for each definable class club D with parameter z, and all standard r and k, there are κ < λ with z in V_κ such that elementary maps j from V_λ to V_λ′ exist with critical point κ and with κ′ = j(κ) above λ and arbitrarily high. Both κ and κ′ are in D. Both V_κ and V_κ′ are Σ_r-elementary in the universe. The map j also preserves Σ_r truth of the universe. V_λ has W(κ) and k further W cardinals. The pair κ, λ is fixed while κ′ grows.

Then PA + UNF proves: every Π⁰₂ sentence provable in T is true. T proves, for each definable sequence of graphs G_α, that it is not a sequence with a unique homomorphism from G_β to G_α for α ≤ β and none from G_α to G_β for α < β.

The claim is about ZF. It does not say that T has Choice, or that "Ord is Woodin" holds.

**Second part.** Let S be ZFC with infinitely many Woodin cardinals. PA + UNF proves Π⁰₂ reflection for S, and S proves RW. RW is a Π⁰₂ sentence, so PA proves UNF → RW. PA + UNF also proves Con(PA + RW), so the converse would contradict Gödel's second theorem.

## Checked

I read the definitions first, then each step by hand. I read the two named files, with section 6 of UNF-higher.md as the setting of section 7. I also read the files they rest on: UNF-embeddings.md, UNF-sets.md, UNF-reflection.md (sections 1 to 7), the statement in Normal-forms.md, and section 2 of [replay-windows.md](../results/rw/replay-windows/replay-windows.md).

**UNF-higher.md, section 2 (both ranks in one universe).**

- *The order of the cuts.* The jump J moves m = c_S above its own domain endpoint. That endpoint is at or above the last point of the column before U. So b < Jm. In the same way M lies above the column before T, so b < M.
- *The common upper cut.* D₀(M) = Jm by coherence of the array maps. Then (J∗F)(Jm) = J(F(m)) = JM by the square. So I(M) = J(M), and K makes no difference. Also I fixes m, n and b, because D₀ and J∗F have critical points above them. This is the central observation, and it is right.
- *Two elementary inclusions.* The one-cut scheme at S, carried by KI and by KJ, gives N_m ≺ N_M\* and N_m′ ≺ N_M\*. No elementarity is claimed or used at n, b, n′, b′.
- *The six parts are true ranks.* Comprehension in N_M\* comes from the lower cut by elementarity. Agreement of well-foundedness, equivalence and subsets at n and b comes from the small-row scheme at that cut with new outside parameters. The scheme was proved with all parameters universally quantified, so this use is allowed after the transport. Strict increase of the heights uses the guard d < e.

**Section 3 (the map).**

- *New parameters.* The records may now contain b and M. In the comparison the low source is C and the high source is JC, each with its own parameters. The value of M at C lies below C₀, so it is fixed by KI and moved by J as the records require. The evaluated formulas carry the value at T, which both routes send to M\*. So the formulas for truth in N_M\* are the same on both sides.
- *The graph is a set.* The product of V_λ and V_λ′ lies in N_b′, because N_b′ satisfies ZF and has greater height than λ′. The graph is a definable part of one row there, with J as an outside parameter of the jump sort. The cut n′ alone would not do, since V_λ′ is not a member of N_n′. So the extra column P is needed, and it is enough.
- *All formula codes.* Satisfaction for the set V_λ is one formula over N_b with at most three moving inputs. Natural numbers are fixed. The evaluation formula shows that the image of an assignment is the assignment of images. This covers every internal code.
- *The return.* A counterexample z at m has the same classes on both sides. The definition of D is unbounded below κ and below κ′ by elementarity, so κ and κ′ are in D. The existence of the configuration has only z as parameter, so it goes down to N_m′ and contradicts the carried denial.

**Section 4 (arbitrarily high images).** I looked for a circle between r and s. There is none: R mentions only r, and s is chosen after R is written. A witness for level s is one for level r. If the attainable images were bounded, their least strict bound would be definable from κ, λ and z, all in V_κ′. So it would lie below κ′, which is itself attainable. This argument is correct in ZF.

**Section 5 (weak Vopěnka).** The sequence of graphs below κ is a set by Replacement, and each G_α with α < κ lies in V_κ by uniqueness and correctness. The product lies in V_λ and j sends it to the product below κ′. Each old coordinate keeps its value, so j respects edges. The composite G_κ → G_κ+1 is a homomorphism in the forbidden direction. I tested the cases that could fail without Choice. An empty product does no harm: the first arrow is given explicitly, and if G_κ is empty the forbidden homomorphism exists at once. No choice of homomorphisms is made.

**Section 7 (the generic form with Choice).** This is not part of the claim as assigned, but I read it. The weaker scheme (finite lists of formulas, no full elementarity on the big ranks) survives a forcing in V_κ, since the map fixes the forcing, the condition and the names for V_κ. Restriction to the sets hereditarily definable from ordinals and S works by relativizing finitely many formulas. In the last step a generic for the outer universe is also generic for the inner one, the tree is the same, and a rank function in the inner extension would forbid the outer branch. I found no wrong step.

**Section 8.** The list of transferred formulas has a fixed length. Only ranks, column counts and proof lengths grow with r, k and the proof code. No truth predicate for the whole interpreted language is used.

**UNF-squares.md, section 7.**

- For S, cutting the class model at a Woodin cardinal above infinitely many others gives a transitive set model with the true natural numbers. So ZF with four W cardinals proves the single Π⁰₂ sentence "S is Π⁰₂ sound", and the earlier bound makes it true.
- The uniform sentence RW, with k also as the number of whole-word moves, is proved inside ZFC from projective determinacy by induction for an arbitrary k. So S proves the one sentence RW, and PA verifies that it does. The text is right that a theorem about the standard numbers only would not be enough.
- For the converse, S has the set of natural numbers as a model of PA + RW. So S proves Con(PA + RW), and PA + UNF proves it too. If PA proved RW → UNF, then PA + RW would prove its own consistency.
- The fifth cardinal Θ is regular and a strong limit in the inner model, by the argument given.

**Looked up.** The abstract of Wilson, *The large cardinal strength of Weak Vopěnka's Principle* (arXiv 1907.00284), through a page summary. It states the principle as "the opposite category of the ordinals does not embed fully into graphs", which matches section 5, and the equivalence with "Ord is Woodin". The text uses only the definition from this paper.

I ran no program. Every step concerns arrays or ranks that have no small finite instance.

## Not checked

- *Stacking mice*, Theorem 0.1, and the sentence about a sharp in that paper. Taken on trust. Only the second part needs it.
- The Martin–Steel theorem, used for RW. Taken on trust.
- UNF-squares.md, sections 2 to 6. I read them, but for the two bounds I rely on the [earlier summary](2026-12-31-claude-unf-lower-strong-woodin-summary.md).
- UNF-higher.md, section 6: the measurable cardinals with Choice and the second theory of section 1. I read the section, and this verdict does not cover it.
- The absoluteness note linked in section 7. I checked the argument as written and did not open the link.
- A formal account in PA of the proof transformations. I checked it as a plan only.
- The sources of the lower files, such as the paper by Hu.
- For the base files I followed the steps used here, mainly UNF-embeddings.md, sections 3 to 7, and UNF-sets.md, sections 3 to 7. I did not review them as separate claims.

## Findings

All are minor. None changes the argument.

1. Place: UNF-higher.md, section 2, "Thus m < n < b < M".
   Problem: "thus" gives no reason for b < M. The next paragraph explains only b < Jm.
   Repair: say that the witness from S to T moves m above its domain endpoint, which is at or above the last point of the column before T.
2. Place: UNF-higher.md, section 3, "Ambient truth", on Σ_r correctness at κ and κ′.
   Problem: the two inclusions are given one formula at a time. The conclusion is about set satisfaction in V_κ for every Σ_r code, including nonstandard codes. The step between them is not stated.
   Repair: one sentence. Apply the inclusion to the single partial truth formula. Then use that V_κ satisfies the finite part of ZF which proves, by induction on codes, that its partial truth formula agrees with set satisfaction in V_κ.
3. Place: UNF-higher.md, section 7, the item on lifting each map.
   Problem: truth is preserved for tuples of internal finite length, so a tuple of names needs one name for the tuple of values. The text does not name this step at the forcing stage. It names the tuple formulas only later, for H.
   Repair: add the definition of the standard name of a tuple to the finite list of ground formulas.
4. Place: UNF-higher.md, section 8.
   Problem: there is no count of columns, height or marks for the longer arrangement of past columns, and the order in which r, s, the formula list and the waits are fixed is given only in words.
   Repair: give the count for a proof that uses at most k cardinals, k′ further ones and level r.
5. Place: UNF-squares.md, section 7, "It also gives consistency of PA + RW".
   Problem: the step is left out, and the link goes to the overview page of Replay Windows, which has no proof.
   Repair: say that ZFC with infinitely many Woodin cardinals proves Con(PA + RW), because it proves RW and has the natural numbers as a set. Link section 2 of replay-windows.md.
6. Place: UNF-higher.md, sections 1 to 5, notation.
   Problem: several letters have two meanings. W is a property of cardinals here, and a well-foundedness test and a word in the notes used. D is a club and the graph D(J,u,v). P is a column and a product. R is a column and the relation of section 4.
   Repair: rename, or add one line that lists them.

## Confidence

About 80 percent for the first part, and about 85 percent for the second part given the two published theorems. Most of the doubt lies in the shared base: the records with moving inputs, and the plan for the proof transformations in PA. The new steps of sections 2 to 5 are short and I am more certain of them.

These would change the verdict: an error in the transfer (1) of UNF-embeddings.md, section 5; a failure of the small-row scheme for outside parameters of the jump sort, which would remove the graph of j; or, for the second part only, hypotheses in the printed Theorem 0.1 that the model of UNF-squares.md, section 6, does not meet.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## What the result depends on

- [UNF-embeddings.md](../results/unf/copying-jumps/UNF-embeddings.md): checked by a second reader, for its two displayed bounds.
- [UNF-sets.md](../results/unf/copying-jumps/UNF-sets.md) and [UNF-reflection.md](../results/unf/copying-jumps/UNF-reflection.md), sections 1 to 7: draft, read as parts of the argument.
- [UNF-squares.md](../results/unf/copying-jumps/UNF-squares.md), the two bounds of section 1: checked by a second reader, assuming a published theorem. They use section 6 of UNF-higher.md, first two parts.
- [replay-windows.md](../results/rw/replay-windows/replay-windows.md), section 2, the upper bound for RW: checked by a second reader, assuming the Martin–Steel theorem.

I read the reports on these earlier bounds, in their summaries, before I finished. I looked for no report on the present claim and read none.
