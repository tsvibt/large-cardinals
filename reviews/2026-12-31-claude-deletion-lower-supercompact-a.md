# Report: Deletion implies reflection for ZFC with any standard number of supercompact cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/supercompact/increasing-lists-lower-bound/` and `results/unf/copying-jumps/UNF-higher.md` at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA with the Deletion principle D proves uniform Π⁰₂ reflection for T, where T is ZFC with, for each standard d, "there are at least d supercompact cardinals", together with the scheme of rank embeddings of choice.md, section 1, parts 1 and 2.
verdict: holds as written

Errors: 0. Gaps: 0. Minor remarks: 6.

The verdict assumes the two base notes UNF-sets.md and UNF-reflection.md, and UNF-embeddings.md. I read them because this argument needs them, but I did not referee them afresh. The passage to internal proof codes in PA was checked as a plan only.

Short names: **G** is geometry.md, **M** is maps.md, **V** is cover.md, **Ch** is choice.md, **H** is UNF-higher.md, **E** is UNF-embeddings.md, **S** is UNF-sets.md, **R** is UNF-reflection.md.

## The claim as I understood it

D says that finite families of sets with one identity can keep an index alive for any number of deletion rounds. The claim is arithmetic: if T proves that for every number x there is a number y passing a finite check, then this is true, and PA with D proves that it is true, uniformly in the proof.

D first gives finite systems of partial increasing maps ("jumps") with long supply, in which a jump is determined by its endpoint. The earlier notes turn a proof in a set theory into a finite refutation inside such a system. So it is enough to derive the axioms of T in the interpreted set theory. There one has ZF without Choice. The new step finds one rank V_κ such that every rank is covered by a well-orderable family of partial functions from V_κ. Collapsing V_κ to countable then restores Choice. Higher weakly supercompact cardinals survive and become supercompact.

T has one axiom for each standard d. The claim is not that infinitely many supercompact cardinals exist as one sentence. It is also not that D has large cardinal consequences inside ZFC.

## Checked

**From D to jumps (increasing-lists/README.md).** I rederived the two equations for c and d at a proper input, closure of good rows under products, the square, left distributivity, and fixation below the critical point. The endpoint of a good row y is y, so endpoints determine jumps. A surviving index gives the chain of marks. Skipping every second mark gives strict room. This matches the supply that R, section 1, asks for.

**Minimum lemma (M, section 2).** I wrote it out in full. If an eligible b has no least eligible point, Strong at the guard b gives a row z. Basic at b makes z nonempty. Every child y of z comes from an eligible d below b, with the same ceiling t. A smaller eligible d' and Basic at d give a child of y that is also a child of z. So z is bad and contains a child satisfying W. This contradicts the definition of W. The order of points is never assumed well-founded, and nothing is chosen along a descending sequence.

**Both tests at upper cuts (M, section 3).** Basic and Strong at the lower cut c are instances of the small-row scheme. To lift them, the new predicates are kept as formulas over the whole current structure. In the comparison of S, section 3, the two transported matrices are then the same formula at the same query, with the same parameters. So the witness test goes through. Only the outer quantifiers are bounded by c and then by a, as the text says.

**Geometry (G, sections 2 to 4).** I checked every displayed relation from the jump laws.

- J acts through T and its images end at b = B(J) < U_h. KI and KJ agree on the query prefix. KI fixes m, n and C. K fixes the image JC, because JC_h < J(c_T).
- The lowered critical point of K is what makes the new array work. For a witness f into T, c_T ≤ A(f) gives KJ(A(f)) ≥ K(c(K)) > A(K) > b. So b may serve as the cut of Y: it lies above X_h, below Y[0], and below every domain coming into Y.
- P has critical point b, so it fixes X. The composition law for X to Y to Z follows, also for the action on jumps, and also after a further common transport.
- B(g) = P(b) = β. θ is above β, because e(X,Y)c_X exceeds the domain end of a witness X to Y. Also g(n) = Jn, n < A(g) and Jn < β.
- The implication between the two records on fresh inputs still works. The extra letter N·J ends at N(b), which is below the new time N(Y[0]).
- A tail can be dropped without loss. The private block built after U is needed only when a later column V is kept, and then it lies in the domain of the exterior word.

**The cover (V, sections 2 and 3).** One endpoint gives one jump, one preimage of n, and at most one partial function. The minimum lemma with X = {f} gives a least endpoint for f, and with a general X it gives well-ordering. P does not mention Q or the family, so there is no circle. In the final step the actual comparison jump g has endpoint β. Basic(β) and Strong(θ) give Q(β). The graph of g on the product is a set by the small-row scheme at n₁, with g as an outside parameter. It is a function by the transfer of equivalence. It contains the pair (a₀, a₁), and a₀ lies in V_{κ₁} because κ₀ < λ < κ₁. The transported definition of the family then puts this function into the family, against the omission of a₁. The same V_κ serves for every γ.

**The second proof (M, sections 4 to 7).** The seed j''τ₀ meets the definition exactly, so it lies in j(F₀). The derived measure is fine, normal and κ₀-complete, and contains F₀. In the class of sets hereditarily definable from ordinals and a finite tuple, the enumeration of each F_i is present. So the trace A ∩ F_i ∈ U_i gives a normal fine measure there. This proves the finite supercompact part without forcing.

**UNF-higher.md, sections 1 to 4.** These had no report, so I read them closely.

- Section 2: b < M, since M is above the domain of a witness from S to T. Both routes send M to the same M\*. The elementary inclusions at m and at m′ come from two different transports with the same upper end M\*. This puts both ranks in one universe. The heights increase strictly by the small rows at the next cut.
- Section 3: the extra past column P makes V_λ, V_λ′ and the graph sets in N_{b′}. Satisfaction is one formula, so all internal formula codes are covered. The partial truth formula has the same parameter M\* on both sides, which gives truth transfer. The club is the same class on both sides. Reflecting the existence statement to N_{m′} contradicts the denial.
- Section 4: if the images were bounded, the least bound would be definable from κ, λ, z inside V_κ′, hence below κ′. But κ′ is itself an image. The level s is chosen after the formula for the weaker requirement, so there is no self-reference.

**Restoring Choice (Ch, sections 2 and 3).** I checked that W excludes cofinal maps from lower ranks, the name hierarchy, Choice in the extension from surjections from ζ × ω, inaccessibility of δ there, and preservation of W. W in ZFC gives a normal fine measure for each τ. In section 3 the two extra cardinals σ < ρ give enough names. The no-cofinal-map property of σ and ρ is a fact about sets in V_λ. Forcing formulas have a fixed complexity, so ambient truth and the correctness of V_κ and V_μ pass to the extension. The source σ stays fixed while the images are unbounded.

**One extender (Ch, section 4).** I checked well-foundedness, i(V_σ) = V_σ′, and closure under σ-sequences. They follow as written from the room up to σ+ω and the inaccessibility of σ′. This part is a consequence, not an axiom of T.

**A script of my own.** It enumerates all families satisfying the row law with largest index 4 to 7. It finds 272, 2,647, 33,194 and 531,155. The number 2,647 agrees with the source. I also built 144,920 random larger families, with largest index 12 to 18. Across all of these, every product law held, with about 587,000 products and 41,804 distributive triples. So did B(P·J) = P(b), g = J below A(J), and the domain jump past A(K) when c(K) = J(c) with c ≤ A(f) (93 cases). These families are far too small to contain a wide array.

## Not checked

- A full formalization in PA. The primitive recursive transformation of proofs is described, not carried out. I found no step in it that looks doubtful.
- R, S and E were read, and their steps followed where this argument uses them. I rely on them as drafts read by others. E is marked as checked by a second reader.
- H, sections 5 to 7, apart from the part of section 6 on small forcing and W, which Ch uses, and the product argument of section 5, which the README repeats.
- multiplicity.md was only skimmed. higher.md, and the upper bound for D, were not read. They are not part of the claim.
- Standard facts taken from memory: the forcing theorem over ZF, Łoś's theorem with Choice, and ZFC in the class of sets hereditarily definable from a fixed parameter. I did not look up the cited theorem of Tsaprounis. The text only compares with it and gives its own proof.

## Findings

All six are minor. None changes a step.

1. Place: README.md, "Dependencies and verification", and V, section 4.
   Problem: minor. The one universe in which everything is proved together is not named. The cover and the W cardinals are stated in N_n with n = c_R. The rank scheme of H is stated in N_m with m = c_S, and it needs further past columns after S.
   Repair: say that the column R of V is the column S of H. The cover column and the d columns for W come before it. The k intermediate columns, R and P of H come after it. Then all inputs hold in N_{c_S}.
2. Place: README.md, "Dependencies and verification".
   Problem: minor. It lists H, sections 1 to 4, as the additional source. But Ch, section 2, also takes the proof that W survives small forcing from H, section 6, and the Weak Vopěnka remark uses H, section 5.
   Repair: add the two sections to the list. The part of section 6 that is used is sound.
3. Place: G, section 5.
   Problem: minor. The word "closes" was defined in R for plain arrays. Here it must mean "no array with the private blocks, of this height and block length". The text only says that the closure under compression is the same.
   Repair: restate the definition with the block length l as a parameter, and note that l is fixed from the formula lists before the induction on proof lines.
4. Place: V, section 3, "the finite transfer list", and item 2.
   Problem: minor. The list of formulas is given by reference to E. The steps used are well-foundedness and equivalence at n₀ and n₁, and the agreement of these at the two cuts for old inputs. The last is not a transfer but comes from the small rows at n₀.
   Repair: write the short list out.
5. Place: G, section 2, the choice of H and q.
   Problem: minor. J ends below U_h only because its position q+1 is at most H. This is given as H ≥ q+1 but is not named where b < U_h is used. Section 5 then lets q run over 1 ≤ q < H, which is the same condition.
   Repair: one clause at the first bullet.
6. Place: Ch, section 3, the lift of J.
   Problem: minor. The correctness level s must cover the forcing relation as a formula in which the order P is a parameter. P lies in V_κ and is fixed by J, which is used but said only for the conditions p.
   Repair: say J(P) = P.

## What the result depends on

- `results/unf/increasing-lists/README.md`, the reduction from D to jumps: draft. I read and rederived the part used.
- `results/unf/copying-jumps/UNF-reflection.md`, sections 1 to 7: draft.
- `results/unf/copying-jumps/UNF-sets.md`: draft.
- `results/unf/copying-jumps/UNF-embeddings.md`: checked by a second reader for its two displayed bounds.
- `results/unf/copying-jumps/UNF-higher.md`, sections 1 to 4, and the small-forcing part of section 6: draft. Sections 1 to 4 are covered by this report, as a step of this claim only.

## Confidence

About 75 percent that the argument is correct as a whole. Most of the doubt lies in the older base, that is, in the signed calculus and its compression rule, and in the formalization in PA. For the new steps taken alone, given that base, I would say about 88 percent.

What would change it: a case in which the single-cut facts fail for the past column Y, whose cut b was chosen by hand and not as a minimum; an exterior word under which the private block loses coherence; or a place where a classically proved existence statement is used as a literal positive test. I looked for each of these and found none. A machine check of G, sections 2 to 4, would remove most of the remaining doubt about the new part.

I formed this verdict before opening any earlier report. Afterwards I read the summary for UNF-embeddings.md, and the opening of one report on the upper bound for UNF as a model for the layout. I saw no other report on this claim. Written at 23:08 on 2026-12-31.
