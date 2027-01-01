# Report: D reaches supercompactness by ordering the comparison maps

Written by Claude (claude-opus-5-6) on 2026-12-31 from results/supercompact/increasing-lists-lower-bound/README.md at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), second of two separate referees for this claim. I did not see the other report.
other vendor: yes
claim: PA together with the Deletion principle D proves uniform Π⁰₂ reflection for T = ZFC + "there are at least d supercompact cardinals" for each standard d + the scheme of rank embeddings with unbounded critical images stated in choice.md, section 1, parts 1 and 2.
verdict: holds as written

Counts: 0 errors, 0 gaps, 6 minor points. This is a paper reading, not a machine check. I changed no status line, because this job only writes reports.

## The claim as I understood it

D says that for every r there is a finite family of sets with the row law in which some index survives r rounds of deletion. The claim is about arithmetic only: PA + D proves that every Π⁰₂ sentence provable in T is true. T is a union of schemes, so one proof uses one number d and finitely many instances of the rank scheme. Nothing is claimed about supercompact cardinals existing, or about one axiom saying that there are infinitely many.

The route is as follows.

1. D supplies arbitrarily long chains of marks with a jump for every smaller critical point, where a jump is determined by its endpoint.
2. A formal refutation closes in a bounded number of columns of a finite array built from these jumps. Inside that calculus one interprets ZF, with several weakly supercompact cardinals (small embedding form) and rank embeddings with unbounded critical images. This is the earlier work on UNF.
3. New: in the interpretation there is one rank V_ν such that every rank is covered by a well-orderable family of partial functions from V_ν. Each candidate function is named by the endpoint of one jump. A test at two special cuts makes the order of the endpoints behave like a well-order where it is needed.
4. New: making V_ν countable by finite conditions therefore restores Choice. This small forcing keeps the larger weakly supercompact cardinals, which become supercompact, and keeps the rank embeddings.

I abbreviate the earlier notes as the source does: **A** is UNF-reflection.md, **S** is UNF-sets.md, **E** is UNF-embeddings.md, **H** is UNF-higher.md, all in results/unf/copying-jumps/.

## Checked

Read completely and followed step by step:

- README.md, geometry.md, maps.md, cover.md and choice.md of the result;
- H, sections 1 to 5, and the part of section 6 on small forcing;
- E and S, all sections, and A, sections 1 to 7, as far as the new argument calls on them;
- results/unf/increasing-lists/README.md, for the step from D to marks and jumps;
- UNF-supercompact.md, section 5, for the second proof in maps.md, section 7.

After reading the argument, and before writing this report, I also read the summary of the two earlier reports on E.

**From D to jumps.** I rederived c(yx) = y(c_x) and d(yx) = y(d_x) for proper inputs, the square, the rule that a jump ending below the critical point of its copier is fixed, and distributivity on labels. All follow from the row law. The product is the entry of the row, so the endpoint names the jump, also after copying. The chain of survivors with every second term skipped gives each smaller critical point with the endpoint strictly below the next mark. The parity restriction is not needed here.

**geometry.md, sections 2 and 3.** I rederived every displayed inequality. The ones that carry the argument are:

- D₀ fixes C, because c_T > C_h. The copied critical point Jm exceeds A(J). K fixes C and JC, because J(C_h) < J(c_T). So KI fixes C and n, and KJ sends n to Jn.
- B(J) < U[q+1] ≤ U_h < A(K), and Y[0] = K(J(T[0])) > A(K) > b. For every incoming f to T, c_T ≤ A(f) gives K(J(A(f))) > A(K) > b. With the older critical point J(T[0]) this last fact would not follow.
- b = B(J) lies strictly between X_h and Y[0] and below every incoming domain at Y. So a jump P with critical point b has the three properties for which the usual construction takes the minimum. The new witnesses P∗f have domain above A(P), which gives the slack, and the later edits are the usual ones.
- P fixes everything below b, so g = P·J has g(n) = Jn and A(g) = A(J), and B(g) = P(b) = e(Y,Z)c_Y. Also e(X,Y)c_X exceeds the domain endpoint of a witness from X to Y, hence exceeds b, and θ > β follows.
- The continuation at U ends below the next main column. Compression keeps the first m edges, and the continuation is needed only where a later main column is kept. So the cut rule still works with these extra blocks.

**geometry.md, section 4.** For any exterior word N, a witness W for the high bit gives W(N·J) for the low bit. The added letter ends at N(b) < N(Y[0]), so it is legal, and it carries the smaller source and its parameters to the larger ones by the square. The relation D(J, KIx, KJx) holds in every later slot, because JKI = KJ on the support of x. Each sign then passes from Y to Z along its own witness, with the same destination for J, because B(J) < Y[0].

**maps.md, section 2.** The minimum lemma holds as stated. R(d,y) implies W(y). Basic(b) gives the row z a child. Basic(d) for a child's own index d gives that child a child which lies in z again. So z is bad, against W. The lemma uses no foundation and no choice of a descending sequence. The ceiling t stays the same for all smaller d, which is why one Strong test is enough.

**maps.md, section 3.** At c both tests are instances of small rows with arbitrary outside parameters. They move to e(A,T)c because the two comparison words give the same query prefix and the same upper bound. An ambient formula is therefore evaluated at one and the same place, and only the outer quantifiers are relativized. I looked for a hidden use of absoluteness of "bad row" and found none.

**cover.md.** The order of definitions is P, then Strong for P, then Q, then the family. It is not circular. For parameters represented below n, the eligible points are exactly those with Q and P, since t > b > n. One endpoint gives at most one function, so the least endpoints order the family, and each nonempty subset in the interpretation has a least member. In section 3 both brackets are computed at the high cut. The inputs are classes represented below n₀ < m₁, so they lie in V_{κ₁}. Agreement of well-foundedness and equivalence at the two cuts makes the graph a function. The pair (a₀,a₁) is in it, and the high copy of Ψ puts the function in the family. That contradicts the omission of a₁.

**H, sections 1 to 4.** The cut M* = KI(M) = KJ(M) is the same on both sides, so ambient truth is compared with itself. Both N_m and N_{m′} are elementary in N_{M*}, one formula at a time. The extra past column P makes the whole graph a set at b′. The club argument puts κ and κ′ in the club. In section 4, the least strict bound of the attainable images would lie below κ′ by correctness of a higher level s, while κ′ itself is attainable. The level s is chosen after the formula for the property, so nothing refers to itself.

**choice.md.** Small violations of Choice, with V_ν made countable, give Choice in the extension. I checked the absence of cofinal maps from sets of low rank, the equality of V_δ of the extension with V_δ[G], inaccessibility, preservation of W by lifting, and the passage from W to normal fine measures in ZFC. In section 3 the count k + 2 is right: δ₁ to δ_k, σ and ρ. The lift keeps ambient truth because forcing of a fixed partial truth predicate is one formula of fixed complexity, and the same conditions appear on both sides. In section 4 I followed the extender argument, including well-foundedness and closure under σ-sequences.

**maps.md, sections 4 to 7.** The second proof of the finite supercompact bound also holds, given the same array interface. The order type of j″τ₀ is τ₀ < λ < κ₁, so the seed is in the carrier. The traces of the measures pass to a model of hereditarily ordinal-definable sets with finitely many parameters.

**By script.** On all 32,768 graphs on indices 0 to 5, exactly 2,647 satisfy the row law, which matches the source. On these, the equations for proper inputs, goodness of products and the square held in all 20,690 products. The case where a copier has critical point equal to the endpoint of the copied jump, as for P and J, occurs only twice at this size, and the copy agreed with the original below its domain endpoint. On all 512 relations on three objects, R(d,y) implied W(y) for every choice of low objects. These cases are far too small to contain an array.

## Not checked

- The proof transformation in PA. I checked it as a plan, at the level of detail the notes give, including that the new lengths and heights are fixed before the array is chosen. I did not write out the recursion for nonstandard proof codes.
- higher.md, multiplicity.md, and the upper bound for D. The claim does not need them. H, section 7 and the collapses of section 6 are not used either, and I did not check them.
- The source paper by Hu. I checked the arguments as the notes give them.
- I looked up no theorem. I took on trust the forcing theorem over ZF, the usual facts about hereditarily ordinal-definable sets, and Łoś's theorem. The theorem of Tsaprounis is cited for comparison only, since choice.md gives its own proof.

## Findings

All six are minor.

1. Place: README.md, "Dependencies and verification", and cover.md, section 4.
   Problem: the cut at which the final theory is interpreted is not named. H proves its scheme at the cut of S, with k intermediate columns, R and P after S. The cover and the d cardinals must be taken at that same cut, from columns before S. "The last one" in cover.md can be read as the last past column of all.
   Repair: list the past columns once, in order: one for the cover, d for the cardinals, S, then k + 2 intermediate ones, R and P.
2. Place: choice.md, section 3, and H, section 1.
   Problem: for k further cardinals in the conclusion, the ground scheme is applied with k + 2. The README speaks only of "the largest finite supercompact demand" when it counts columns, and leaves out this increase.
   Repair: add it to the count.
3. Place: geometry.md, section 3, first paragraph.
   Problem: the endpoint of each full witness to C and T must be below A(J), where J goes from S to U. The reason comes only in section 5 (a later target has witnesses with larger domains).
   Repair: refer forward.
4. Place: geometry.md, section 5, the count of marks.
   Problem: "initial extra intervals" is not itemized. K needs one interval, and the initial jump, edits and reserve of each of Z and its successors need H + 2. So 3 + l(H + 2) is enough only if l counts Z as well, or else one more H + 2 must be added. Nothing depends on the exact number.
   Repair: say whether l includes Z.
5. Place: cover.md, section 3, item 3, and maps.md, section 5.
   Problem: E proves its transfer for the jump J at the first common query. Here it is used for g one passage later. This is right, because the relation D and the implications move as whole signs (geometry.md, section 4), but cover.md cites E alone for the function h.
   Repair: cite geometry.md, section 4, at that point.
6. Place: cover.md, section 3, "supplies the height κ".
   Problem: κ is defined from the two cuts m and n. The defining formula must be among the carried formulas, so that its two copies are the heights at m₁, n₁ and at m₀, n₀. The text does not list it.
   Repair: add it to the transfer list. The same remark was made about E.

## What the result depends on

- UNF-embeddings.md (E): checked by a second reader for its two stated bounds, and read again here.
- UNF-sets.md (S) and UNF-reflection.md (A), sections 1 to 7: draft. I read them as parts of this argument.
- UNF-higher.md (H), sections 1 to 4: draft. I read them here and found no error.
- increasing-lists/README.md, from D to marks and jumps: draft. I checked the facts used here.

Nothing that the main argument uses was relied on without reading, apart from the standard theorems named above.

## Confidence

About 75 percent that the claim is proved by this argument, up to routine detail. Most of the doubt is in the earlier calculus, not in the new steps. I am more confident, about 90 percent, that the new steps follow from the earlier notes.

These would change the verdict: a retained incoming witness to T with domain endpoint below c_T after thinning, which would break the choice c_Y = b; an ambient formula whose value differs between the two comparison words in maps.md, section 3; or a failure of the cut rule when continuations are discarded. A machine check of S, sections 1 to 5, E, sections 1 to 5, and geometry.md would remove most of the doubt.
