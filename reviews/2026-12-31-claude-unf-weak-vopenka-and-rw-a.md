# Report: UNF, the weak Vopěnka principle for definable classes, and RW

Written by Claude (claude-opus-5-6) on 2027-01-01 from [UNF-higher.md](../results/unf/copying-jumps/UNF-higher.md), sections 1 to 5, 7 and 8, and [UNF-squares.md](../results/unf/copying-jumps/UNF-squares.md), sections 1 and 7, at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated), for both files
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: (1) PA with UNF proves uniform Π⁰₂ reflection for ZF with "the ordinals are essentially subtle", finite lists of weakly supercompact cardinals and a scheme of rank embeddings, and that theory proves the graph form of the weak Vopěnka principle for definable classes. (2) With two bounds reviewed elsewhere, PA proves that UNF implies RW, and PA does not prove the converse if PA with RW is consistent.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 5.

## The claim as I understood it

**Part 1.** Let T be ZF plus three schemes. The first says that the ordinals are essentially subtle. The second says, for each k, that there are k cardinals with the small-embedding property W. The third is the rank embedding scheme: for each definable club class D with a set parameter z and for fixed r and k, there is **one** pair κ < λ with z in V_κ such that the following holds for arbitrarily high κ′. Some λ′ > κ′ and some set j exist, where j is an elementary embedding of V_λ into V_λ′, first moves κ and sends it to κ′. Both κ and κ′ lie in D and are Σ_r-correct. The map j also preserves Σ_r truth of the **whole universe** for elements of V_λ. Inside V_λ, W(κ) holds and k more W cardinals lie above κ.

PA with UNF proves that every Π⁰₂ sentence provable in T is true. This does not say that PA with UNF interprets or proves T. T itself proves that no definable sequence of graphs is a full embedding of the reversed ordinals into graphs. Choice is not available in T. So Wilson's equivalence with "Ord is Woodin" cannot be used there, and the text does not use it.

**Part 2.** RW has the form "for all k there is N with a primitive recursive test", so it is Π⁰₂. ZFC with infinitely many Woodin cardinals proves it. Reflection for that theory then gives RW from UNF. The same reflection gives the consistency of PA with RW, which blocks the converse by the second incompleteness theorem.

## What I read

- UNF-higher.md: all of it. Section 6 is not part of this claim. I read it only because section 7 uses its club, its name sets and its final model. I give no verdict on section 6.
- UNF-squares.md: all of it. I checked sections 1 and 7. Sections 2 to 6 belong to a claim with [its own reports](2026-12-31-claude-unf-lower-strong-woodin-summary.md).
- [UNF-embeddings.md](../results/unf/copying-jumps/UNF-embeddings.md), [UNF-sets.md](../results/unf/copying-jumps/UNF-sets.md) and sections 1 to 7 of [UNF-reflection.md](../results/unf/copying-jumps/UNF-reflection.md). I read them to see exactly what they supply. I checked again the steps that UNF-higher.md extends.
- Section 2 of [replay-windows.md](../results/rw/replay-windows/replay-windows.md), and the statement of RW.
- The three summaries of earlier reports named below, after I had formed my verdict.

## Checked

**The common universe (UNF-higher, section 2).** The cut M is the image of m under the passage from S to an ordinary column T. It is above the domain endpoint of that jump, so it is above every column before T. Hence m < n < b < M.

- KI fixes m, n and b. The jump D₀ fixes everything below its critical point, which lies above the column P. The copied jump J ∗ F has critical point Jm, which is above the domain of J and so above b.
- KJ sends m, n, b to Jm, Jn, Jb. Here Jm > A(J) > b.
- Both maps send M to JM. Coherence gives D₀(M) = Jm. Then (J ∗ F)(Jm) = J(F(m)) = JM. K fixes this point, because it lies below J(T₀), the critical point of K.

So the order m < n < b < m′ < n′ < b′ < M\* is right, and M\* is one and the same parameter on both sides. This is the real new point of the argument. It is what makes the preservation of truth in the whole universe possible.

**The six ranks.** The lower structures have small rows with arbitrary outside parameters. This gives agreement of well-foundedness and of equivalence on old representatives, and it gives power correctness. Each N_d satisfies ZF by the single-cut argument at its own cut. So its classes form a transitive power-correct set closed under the rank recursion, which is a real V_θ(d). I checked that elementarity at n or b is never used. Strict increase holds, because the set of classes below d has a representative below the next cut e, by small rows at e with guard d. This also covers the step from b to m′, where d comes from one side and e from the other. It needs the scheme at m′ as a universal statement, and it is available in that form.

**The map (section 3).** The transfer statement (1) of UNF-embeddings.md allows any parameters present at the source column, so n, b and M may be among them. I followed the two one-edge clashes and the comparison of the two records again with M in the list of parameters. M moves along the array, and both clashes still close, because coherence covers the whole prefix through the start of each column. I then checked these consequences.

- The rule is total on inputs below n, respects equivalence and membership, and fixes every class with a representative below m.
- κ goes to κ′ by its defining formula in m and n.
- The graph is a definable part of one row below b′, so it is a set in the common universe although J is not.
- Satisfaction for V_λ is one formula in the list. It is computed one cut higher, at b. Codes and indices are numbers and are fixed. Finite assignments lie in V_λ. So elementarity holds for all internal formula codes.
- Partial truth in N_M\* is literally one formula with one parameter M\* on both sides. So j preserves it.

**Return to the lower interpretation.** The parameters of the club lie below m, so both sides read the same classes. N_m and N_m′ are both elementary in N_M\*. So D is club there, and its traces are unbounded in κ and in κ′. Hence both lie in D. The full configuration is a set-sized existential statement with the old parameters. It reflects to N_m′ and contradicts the denial. The order of quantifiers is right: nothing says that the reflected witness is the original map.

**Unbounded images (section 4).** R speaks of r only. The single-witness result is then applied at a higher level s, which depends only on the syntax of R. If the possible images of κ were bounded, their least strict bound would be definable from κ, λ and z. All three lie in V_κ′, and λ < κ′ is needed here and holds. So the bound would lie below κ′. But κ′ is itself a possible image. This is correct, and it is not circular. It also gives one fixed λ for all images, as stated.

**Product reflection and weak Vopěnka (section 5).** The product over the graphs below κ has rank κ plus a finite number, so it lies in V_λ. Ambient truth sends it to the product below κ′. For G in V_κ and f in the product, j(f)(G) = j(f(G)) = f(G), so old coordinates are kept. In the weak Vopěnka argument the first map needs only the unique homomorphisms and Replacement. The second is the restriction of j. The third is a projection, and it exists because κ + 1 < κ′. The composite goes from G_κ to G_{κ+1}, which is forbidden. No choice is used. Empty graphs and empty products do no harm.

**Generic embeddings (section 7).** This is a side result and not part of the claim. I followed it, granting the final model of section 6. Conditions and names below κ are fixed, so the lifted map is well defined and keeps the listed formulas. The big ranks need only finite fragments. The restriction to the hereditarily definable sets is carried by single formulas with the fixed parameter S. The tree argument is used correctly.

**Uniformity (section 8).** A proof in T uses finitely many instances. All of them hold in the one interpretation N_m: earlier columns give the W cardinals, the columns between S and R give those above κ, and one may take the largest k. The level s is computed from the instance, so the translation of proofs is primitive recursive. I checked this as a plan, not as a formal proof in PA.

**Test against the upper bound.** At a Vopěnka cardinal δ, take κ extendible below δ for a predicate that codes Σ_r truth. Restricting embeddings of much longer ranks to one fixed V_λ gives arbitrarily high images of κ. So the rank embedding scheme holds in V_δ. The lower bound does not overshoot the known upper bound.

**UNF and RW (UNF-squares, section 7).**

1. ZFC with infinitely many Woodin cardinals proves RW. This is an actual proof, for every k in the sense of the theory. So PA proves that the theory proves RW.
2. RW is Π⁰₂, so the second bound of section 1 gives RW in PA with UNF.
3. "0 = 1" is also Π⁰₂, so PA with UNF proves that ZFC with infinitely many Woodin cardinals is consistent. That theory proves RW and every axiom of PA for its own natural numbers. So PA with UNF proves that PA with RW is consistent.
4. If PA proved that RW implies UNF, then PA with RW would prove its own consistency. By Gödel's theorem it would be inconsistent.

For the bound itself I followed the last step in section 7. A transitive set model with the true natural numbers turns reflection for ZFC with infinitely many Woodin cardinals into a single Π⁰₂ sentence. The earlier bound makes that sentence true. Cutting the inner model at a later Woodin cardinal gives such a set model.

**Citation looked up.** The abstract of Wilson's paper (arXiv 1907.00284) states the principle as: the reversed ordinals have no full embedding into graphs. This is the sequence of graphs used in section 5. It also confirms the equivalence with "Ord is Woodin". I did not see the text of Definition 1.1.

## Not checked

- The proof and the printed hypotheses of *Stacking mice*, Theorem 0.1, and the Martin–Steel theorem. Both are taken on trust. Part 2 needs them. Part 1 needs neither.
- Sections 2 to 6 of UNF-squares.md, beyond a reading. I rely on the two earlier reports.
- The second theory in section 1 of UNF-higher.md (ZFC with ℵ_k measurable cardinals). It rests on section 6 and is outside this claim.
- The construction of the arrays and the numerical induction in UNF-reflection.md, beyond a reading.
- The countable embedding tree argument at its linked source. I know the argument and checked its use.
- I ran no program. The examples of jump systems in the notes are far too small to contain the arrays used here.

## Findings

All five are minor. None changes the argument.

1. Place: UNF-higher, section 3, first paragraph, "Use the mobile records ... with guard n".
   Problem: the earlier note puts the source column C after R. Here it must come after P, or b is not available as a parameter. The text also does not say that M, which moves with the columns, is among the parameters of the records. The earlier note names only m and n as examples.
   Repair: say "C after P, with parameters m, n, b and M".
2. Place: UNF-higher, section 2, list of details.
   Problem: the small-row schemes are needed at six cuts, each as a universal statement obtained before the comparison. The text does not list them. It is easy to miss that the scheme at m′ is used with b from the other side as a parameter.
   Repair: one table with the cut, the past column and the map that supplies it.
3. Place: UNF-higher, section 7, last but one paragraph.
   Problem: the text does not say over which universe the collapse is generic. It must be generic over the surrounding extension that holds the embedding. Then it is also generic over the smaller model with Choice, and any condition of the collapse may be put in the filter.
   Repair: one sentence.
4. Place: UNF-squares, section 7, paragraph on Replay Windows.
   Problem: three short facts are left to the reader. RW is Π⁰₂. The theory with Woodin cardinals proves every theorem of PA with RW about its own natural numbers. The last step is the second incompleteness theorem. Also "It also gives consistency" should say that the consistency is proved in PA with UNF, not in PA.
   Repair: write out the four steps given above.
5. Place: UNF-higher, section 8.
   Problem: no number of columns or marks is given for the whole proof. The same point was made earlier about UNF-embeddings.md.
   Repair: state the height, the number of past columns (earlier ones, S, k between, R, P) and the block length.

## What the result depends on

| used | for | status |
|---|---|---|
| [UNF-embeddings.md](../results/unf/copying-jumps/UNF-embeddings.md) | records, transfer (1), W cardinals, both parts | checked by a second reader ([summary](2026-12-31-claude-unf-lower-small-embeddings-summary.md)) |
| [UNF-sets.md](../results/unf/copying-jumps/UNF-sets.md), [UNF-reflection.md](../results/unf/copying-jumps/UNF-reflection.md) sections 1 to 7 | interpretation of sets, arithmetic | draft, read as parts of the claim above |
| [UNF-squares.md](../results/unf/copying-jumps/UNF-squares.md), the bound for infinitely many Woodin cardinals | part 2 | checked by a second reader, assuming *Stacking mice*, Theorem 0.1 ([summary](2026-12-31-claude-unf-lower-strong-woodin-summary.md)) |
| [replay-windows.md](../results/rw/replay-windows/replay-windows.md), section 2 | part 2 | checked by a second reader, assuming the Martin–Steel theorem ([summary](2026-12-31-claude-rw-upper-woodin-summary.md)) |

Part 2 does not use part 1. If part 1 failed, the comparison with RW would still stand.

## Confidence

- Part 1, given UNF-embeddings.md: about 88 percent. With that note and its two sources included: about 78 percent.
- Part 2, given its two bounds: about 98 percent. With the bounds included: about 78 percent.

What would change this: an error in the transfer statement (1) of UNF-embeddings.md, above all when a parameter of the record moves along the array, or a failure of the two copies of M to coincide. A machine check of the array calculus through (1) would remove most of the doubt.

I am the same model as the earlier readers of the supporting notes, so we may share blind spots.
