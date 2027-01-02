# F: Full-Domain Triples

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `98842fc4` and their build records. Not peer reviewed.

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry F, the write-ups under `results/f/` and the Lean package `lean/cardinals/`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 6 corrections.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen.

In short: F asks for finite multiplication tables with arbitrarily many marked levels. Every three marks must be visited in turn by one row of the table. That row must also stay under control at all the unmarked levels in between.

## Finite statement

Quoted from [the full-domain triples program](../results/f/full-domain-triples/README.md#the-finite-question):

> For **every** $k$, seek a finite set with an element $e$ and a binary operation satisfying
>
> $$
> e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z)
> $$
>
> such that, with $L_x(y)=x*y$, the relation $x\le y\iff L_x^3(y)=e$ is a total preorder. Its equivalence classes are *levels*. Write $\delta(x)$ for the level of $x$ and $\infty=\delta(e)$. In the same table mark $k$ distinct levels below $\infty$ and require both rules.
>
> 1. For each increasing triple of marks $a<b<c$, some $x$ satisfies
>    $\delta(x)=a,\ \delta(x*x)=b,\ \delta(x*(x*x))=c$. Write $x:a\to b\to c$.
> 2. For each increasing quadruple of marks $a<b<c<d$, some $x:a\to b\to c$ also satisfies
>    $\delta(x*y)<d$ **for every label** $y$ with $\delta(y)<c$.
>
> The witness may depend on the quadruple. The triple rule covers triples ending at the last mark too. This is **F**. The same question with only rule 1 is **P**. All finite data can be checked by a primitive recursive predicate, so F has the form $\forall k\,\exists w\,\mathrm{Check}_F(k,w)$.

P has [its own page](p.md).

**Example from the same source.** Take the classical Laver table on the residues 0 to 31, with 0 as the identity e, and delete the label 1. The level of a label is the exponent of 2 dividing it. Mark levels 0, 1, 2, 4. The four triples are witnessed by rows 17, 13, 3, 2, and row 17 passes the second rule.

## Definitions

- A **row** of a table is the function L_x(y) = x∗y. **Left distributive** means x∗(y∗z) = (x∗y)∗(x∗z), so each row respects the multiplication.
- A **total preorder** is a ranking that allows ties. Its **levels** are the classes of tied elements. The level of e is the top, written ∞. Each row acts on levels.
- [**PA**](../definitions/peano-arithmetic.md) is Peano arithmetic, the usual first-order theory of the natural numbers. [**ZF**](../definitions/zf-and-zfc.md) is Zermelo-Fraenkel set theory, and **ZFC** is ZF with the Axiom of Choice.
- **R(T)**, uniform arithmetic Σ⁰₁ reflection for T, is one arithmetic sentence. It says that every Σ⁰₁ sentence proved by T is true. A Σ⁰₁ sentence says that some number passes a mechanical test. R(T) implies Con(T). Some sources write 1-Con(T) for it. In the Lean derivations in PA, the test for a prenex code x asks whether T proves that partial truth holds of x. A [paper proof](../results/f/words-and-cuts/finiteness-in-PA.md#10-the-uniform-equivalence) compares this to provability of the translated sentence for all such codes inside PA. The uniform comparison remains unformalized.
- **Π⁰₂** is the form "for every number there is a number passing a mechanical test".
- An **elementary embedding** j preserves the truth of every first-order formula. Its **critical point** κ is the first ordinal it moves. Write κ₁ = j(κ) and κ₂ = j(j(κ)).
- κ is [**huge**](../definitions/huge.md) if it is the critical point of some j from the universe V into a transitive class M that contains every κ₁-long sequence of its elements. It is [**2-huge**](../definitions/n-huge.md) if this holds with κ₂ in place of κ₁, and [**almost huge**](../definitions/almost-huge.md) or [**almost 2-huge**](../definitions/almost-2-huge.md) if it holds only for all lengths strictly below κ₁ or κ₂. See [Karagila, Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).
- [**LT**](lt.md) is the Laver period principle: the periods of the first row of the classical Laver tables are unbounded.

## Equivalent descriptions

All of these are equivalent to F over PA, by paper arguments.

| form | what it says | status | write-up |
|---|---|---|---|
| one row per quadruple | For marked a < b < c < d some row q has a < q(a) ≤ b, q(b) ≤ c and q(c−1) < d, where c−1 is the preceding level. | checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md) | [F.md, last section](../results/program/quantifier-tradeoffs/F.md#a-shorter-finite-formulation) |
| [FC: expression colors](fc.md) | Color all expressions by one finite palette. | checked by a second reader ([summary](../reviews/fc-to-f-in-pa/summary.md)) | [F.md](../results/program/quantifier-tradeoffs/F.md), with the proof in PA in [finiteness in PA](../results/f/words-and-cuts/finiteness-in-PA.md) |
| [PF: partial functions](pf.md) | A finite list of partial functions on {0,…,N−1}. | checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-pf-equivalence-alone-summary.md). Before that, as reported by the source, by AI agents ([review](../results/f/partial-functions/REVIEW.md)) | [partial functions](../results/f/partial-functions/README.md) |
| words | A finite list of words, some of which have many distinct lengths. | checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md) | [words and cuts](../results/f/words-and-cuts/README.md) |
| square roots | A random sample from a finite left-distributive algebra succeeds with probability close to one. | checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md). Before that, as reported by the source, by AI agents ([review](../results/f/probabilistic-square-roots/REVIEW.md)) | [probabilistic square roots](../results/f/probabilistic-square-roots/README.md) |
| categories | A finite category in which four chosen objects occur both as coequalizers and, in the opposite order, as coimages of powers of one map. | checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md). This is for the form in the write-up, which also asks for a functor on endomorphisms. Without it the statement is elementary. | [symmetric coequalizers](../results/f/symmetric-coequalizers/README.md) |

Passing between forms may cost a mark or more. The write-ups give the exact numbers.

## Origin

Kind of origin: **a variant of an earlier principle, which came from a large cardinal.**

- The earlier principle is [P](p.md). It follows the critical point of a huge embedding through two images and records only the levels visited.
- P turned out to have a direct finite construction in which a row may stop acting just after the middle mark. F was obtained by adding rule 2, so that the same row must act on the whole interval. See [four ways to strengthen the triple principle](../results/f/full-domain-triples/drafts/huge-P-variants.md).
- The model for the rule is a 2-huge embedding. Its critical point runs through a → b → c → d. Cutting that trajectory at d leaves a row that stops at c and still acts below c. See [why this particular inequality](../results/f/full-domain-triples/README.md#why-this-particular-inequality).

## Status and bounds

F itself is **open**: no proof of F in ZFC alone and no refutation is known here. If ZFC is consistent, there is no proof in ZFC alone, because F implies that ZF is consistent (`f_implies_con_zf` below). The bounds below do not meet.

### What suffices for F

| bound | kind | status | source |
|---|---|---|---|
| ZFC + one 2-huge cardinal proves F, by way of [Q](q.md) | paper proof | checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-f-tree-algebra-summary.md) | [upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md) |
| ZFC + H(2) proves F, where H(2) asserts one normal measure of 2-huge type | Lean | Lean-checked: `twoHuge_proves_F`, `zfc_H2_implies_F` | [TwoHuge.lean](../lean/cardinals/Cardinals/Triples/TwoHuge.lean) |
| ZFC + one almost 2-huge cardinal proves F. A weaker rank-embedding hypothesis called [B](../definitions/rank-condition-b.md) also suffices. | paper proof | checked by a second reader (Claude, claude-opus-5-6 and claude-fable-5-2), assuming the tree construction in the [upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md), which is also checked by a second reader ([summary](../reviews/2026-12-31-claude-f-tree-algebra-summary.md)): [summary of two reports](../reviews/2026-12-31-claude-f-upper-almost-2-huge-summary.md) | [upper argument](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md), [review](../results/f/exact-structural-reflection/F-new-bounds-referee.md) |
| A weaker rank-embedding hypothesis D suffices. So does R(S), for a theory S below D that asks for finite lists of inaccessible cardinals with enough elementary maps. | paper proof | draft | [shorter rank embeddings](../results/f/variable-prefixes/README.md) |
| R(J) suffices, where J needs only one map per triple | paper proof | draft | [one map per triple](../results/f/variable-prefixes/single-maps.md) |
| LT implies F over PA | paper proof | checked by a second reader (two reports, both by Claude, claude-opus-5-6), assuming Theorem A of a [preprint by Hu](https://hexagonmath.org/pdf/2612.03816v1), which is not checked here: [summary](../reviews/2026-12-31-claude-f-variants-and-growth-summary.md) | [upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md#lt-comparison-and-limits), [literature review](../literature/f-hugeness/F-hugeness-literature-review.md), [F and hugeness explained](../results/f/f-and-hugeness-explained/README.md) |
| One huge cardinal suffices for F | conjectured target | open | [what huge gives](../results/f/huge-one-extension/README.md), [rank and extensions](../results/f/rank-and-extensions/README.md) |

**Order of these hypotheses.** In consistency strength, 2-huge lies above almost 2-huge, which lies above B. B lies above a huge cardinal, and also above D and S. This is checked by a second reader ([summary of two reports](../reviews/2026-12-31-claude-f-upper-strength-order-summary.md)). That each step is strict assumes that the stronger theory is consistent.

**The converse of LT ⇒ F.** PA does not prove that F implies LT, if ZFC + H(2) is consistent ([upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md#lt-comparison-and-limits)). Status: checked by a second reader (two reports, both by Claude, claude-opus-5-6), assuming Theorem A of Hu's preprint, which is not checked here: [summary](../reviews/2026-12-31-claude-f-variants-and-growth-summary.md).

### What F implies: Lean

| result | status | file and theorem |
|---|---|---|
| The arithmetic sentence F means exactly the finite statement | Lean-checked | `F_iff` in [Standard.lean](../lean/cardinals/Cardinals/Triples/Standard.lean) |
| PA proves: F implies that ZF is consistent | Lean-checked | `f_implies_con_zf` in [InnerConsistency.lean](../lean/cardinals/Cardinals/Triples/InnerConsistency.lean) |
| PA proves: F implies R(ZF) | Lean-checked | `f_implies_zf_reflection` in [InnerLower.lean](../lean/cardinals/Cardinals/Triples/InnerLower.lean) |
| F implies arithmetic Σ₁ soundness of ZFC, and of ZFC with arbitrarily large Mahlo cardinals. These two are proved in Lean's own logic, not inside PA. | Lean-checked | `zfc_reflection_of_triples`, `mahlo_reflection_of_triples` in [ConstructLower.lean](../lean/cardinals/Cardinals/Triples/ConstructLower.lean) |
| PA proves: F implies reflection for ZFC with an unbounded diagonal Mahlo iteration. | Lean-checked | `f_implies_diagonalReflection` in [ConstructEnumeration.lean](../lean/cardinals/Cardinals/Triples/ConstructEnumeration.lean) |
| From F, PA derives reflection for ZFC with a second diagonal Mahlo iteration. Its base at each cardinal is the entire first diagonal there. Strict increase in consistency strength is open. | Lean-checked | [Second diagonal](../lean/cardinals/MAHLO.md#second-diagonal), `f_implies_secondReflection` in [SecondInternal.lean](../lean/cardinals/Cardinals/Triples/SecondInternal.lean) |
| From F, PA derives one arithmetic reflection sentence for ZFC with all finite diagonal stages. It covers proofs with no fixed bound on the stage indices. Strictness remains open. | Lean-checked at `a170965d` | [Stage union](../lean/cardinals/STAGE-BOUNDS.md), `StageUnion.f_implies_reflection` in [StageBounds.lean](../lean/cardinals/Cardinals/Triples/StageBounds.lean) |
| PA proves: F implies the one-column principle C of the lower-bound proof | Lean-checked | `OneColumn.f_implies_c` in [OneColumn.lean](../lean/cardinals/Cardinals/Triples/OneColumn.lean) |

A separate result on arithmetic translation is Lean-checked at `98842fc4`. With the specified presentation of a theory extending Zermelo, [`UniformWidth.forward`](../lean/cardinals/Cardinals/Triples/UniformWidthForward.lean) proves the [forward comparison](../lean/cardinals/UNIFORM-WIDTH.md) in PA for existential sentences with bounded matrices. The reverse comparison remains separate.

See the [build record and hypotheses](../lean/README.md#build-state) for the Lean results. A [Mahlo](../definitions/mahlo.md) cardinal is an inaccessible κ such that every closed unbounded subset of κ contains an inaccessible. See also [diagonal Mahlo](../definitions/diagonal-mahlo.md).

### What F implies: paper

In each row PA + F proves R(T) for the theory T named.

| theory T | status | source |
|---|---|---|
| ZFC + unboundedly many cardinals that are each m-subtle for every positive m, and a strengthening | draft. An AI referee report supports it on paper and asks for revisions. Without the strengthening: checked by a second reader, in another proof added 2027-01-01, assuming the standard translation of ZFC proofs into ZF proofs ([summary](../reviews/f-finite-subtleties-lemma/summary.md)). | [lower referee report](../results/f/full-domain-triples/reports/F-lower-bound-audit.md), [later proof](../results/f/full-domain-triples/f-finite-subtleties-lemma.md) |
| ZFC + [iterated ineffability](../definitions/iterated-ineffability.md), for each finite number of blocks | draft, awaiting review | [iterated ineffability](../results/f/full-domain-triples/drafts/F-iterated-ineffability.md) |
| ZFC + an [extendible](../definitions/extendible.md) cardinal | draft, with a [review](../results/f/exact-structural-reflection/F-bounded-embedding-review.md) | [bounded embedding](../results/f/exact-structural-reflection/F-bounded-embedding.md) |
| ZFC + an almost huge cardinal. A continuation adds an extendible cardinal above it. | draft, with a [review](../results/f/exact-structural-reflection/F-almost-huge-review.md) and a [joint review](../results/f/exact-structural-reflection/F-new-bounds-referee.md) | [almost huge](../results/f/exact-structural-reflection/F-almost-huge.md), [continuation](../results/f/exact-structural-reflection/F-almost-huge-with-extendibles.md) |
| A rising sequence of theories of exact structural reflection, one fixed theory at a time | draft, with a [review](../results/f/exact-structural-reflection/F-ESR-referee.md) | [exact structural reflection](../results/f/exact-structural-reflection/README.md) |
| [T⁺](../definitions/t-plus.md), which gives a proper class of [super almost huge](../definitions/super-almost-huge.md) cardinals | draft | [full rank](../results/f/columns-and-reflection/F-full-rank.md) |
| T_\*, the strongest proposed bound of this line. It concerns rank embeddings that preserve truth in higher ranks. | draft, informally reviewed | [truth above the image](../results/f/columns-and-reflection/F-truth-above-the-image.md) |
| ZFC + a proper class of extendible cardinals + a transitive set model of a choiceless theory with determinacy | draft, resting on an outside manuscript not verified by the source | [canonical model](../results/f/canonical-model/README.md) |
| One of two theories, without saying which: ZFC + a proper class of superhuge cardinals, or T_\* + the failure of the HOD Hypothesis | draft, because it rests on the draft bound for T_\*. The step from R(T_\*) to this disjunction is checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-f-hod-hugeness-dichotomy-summary.md) | [HOD and hugeness, main conclusion](../results/f/hod-and-hugeness/README.md#main-conclusion) |
| ZFC + one huge cardinal | open | [HOD and hugeness](../results/f/hod-and-hugeness/README.md) |

All of these paper bounds rest on an earlier finite interpretation, forcing arguments and a translation of proofs into PA. The reviews say that they did not recheck those parts from end to end.

**F and the one-column principle C.** PA proves that F implies R(PA + C), by a separate argument that uses only numbers and finite tables. So PA + C does not prove F, if PA + C is consistent ([direct separation](../results/f/columns-and-reflection/F-C-separation.md)). This is the C of the Lean table above, not the variant C below. Status: checked by a second reader (two reports, both by Claude, claude-opus-5-6), assuming the coding templates in the [lower referee report](../results/f/full-domain-triples/reports/F-lower-bound-audit.md), which is a draft: [summary](../reviews/2026-12-31-claude-f-one-column-separation-summary.md).

**Size of witnesses.** No primitive recursive function bounds the size of the tables, so primitive recursive arithmetic does not prove F ([§5 of the variants note](../results/f/full-domain-triples/drafts/huge-P-variants.md)). Status: checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-f-variants-and-growth-summary.md). [Proof lengths](../results/f/proof-lengths/README.md) treats single instances of F (draft).

**Smallest tables.** A table for four marks has at least 28 elements, and 28 is attained. A table for five marks has at least 66 levels below the top and at least 89 elements; whether one exists is open ([small witnesses](../results/f/small-witnesses/README.md)). Status: checked by a second reader (two reports, both by Claude, claude-opus-5-6, the same model as the writer): [summary](../reviews/f-small-witnesses/summary.md).

## Variants

- [P](p.md), without rule 2. It has a finite construction.
- [Q](q.md), with four marks in a row. Q implies F.
- C (continue a row) and G (one extra input), both in [the variants note](../results/f/full-domain-triples/drafts/huge-P-variants.md). For the unbounded statements, Q ⇒ C ⇒ F ⇒ G ⇒ P. This is checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-f-variants-and-growth-summary.md). No arrow is known to be strict except where P is concerned: P has a primitive recursive construction and the others do not. This C is not the one-column principle C in the Lean table.
- For $k\ge 4$, every witness of F(k) can be changed into a witness with the same marks in which C fails on every four marks. With all proper labels used as tags, C fails on any four ordinary levels, even if chosen anew ([F without C in place](../results/f/full-domain-triples/F-without-C-in-place.md), checked by a second reader, [Claude reports](../reviews/f-not-c-in-place/summary.md) and [Codex including Corollary 7](../reviews/2027-01-01-codex-tagged-tables.md)). Whether PA proves that the unbounded F implies the unbounded C is open. [A later note](../results/f/full-domain-triples/f-implies-c.md) gives a local form of C and a necessary condition on rows (numbered results checked by a second reader, [third Claude report](../reviews/f-implies-c/review-c.md)).
- S, with two single tests instead of the whole interval: [two tests](../results/f/two-tests/README.md) (draft).
- W_1, W_2, and so on, which bound the values read along walks of a length fixed in advance. Over PA, W_1 is equivalent to S, and the version with walks of every finite length is equivalent to F: [compatible rows, §4](../results/f/compatible-rows/README.md#4-the-exact-relation-to-f) (draft).
- Weaker forms of rule 2, between P and F ([partial-domain variants](../results/f/partial-domain-variants/README.md); checked by a second reader, all three readers being the same model as the writer, and for the first claim assuming a block construction that is a draft: [summary](../reviews/f-partial-domain/summary.md)): testing the row only on a primitive recursive number f(b) of levels past b is as easy as P; testing it on a fixed fraction of the levels from b to c already has no primitive recursive bound on the tables; whether F follows when the last r levels below c are exempt is open.
- F with the last r levels below c exempt, for any fixed r, keeps a lower bound of F: over PA it implies that every $\Sigma^0_1$ sentence provable in ZF is true, so ZFC, if consistent, does not prove it ([lower bound](../results/f/partial-domain-variants/f-last-levels-lower.md), added 2027-01-01; checked by a second reader, assuming the two-copies note; three reports, all by Claude, claude-opus-5-6, the same model as the writer: [summary](../reviews/f-last-levels-lower/summary.md)). Whether it implies F is open.
- For five marks, arguments that use only how rows act on levels cannot raise the bound of 66 levels: a system of level maps with exactly 66 levels has F(5) ([level systems](../results/f/small-witnesses/f-five-marks.md), added 2027-01-01; checked by a second reader with a finite computation, [two Claude reports](../reviews/f-five-marks/summary.md) and [one Codex report](../reviews/2027-01-01-codex-f-five-marks.md)). The same minimum holds when every ordinary level must occur as the level of a map (Lemma 4, checked by a second reader, Codex). Whether a table can attain it remains open.

## Known problems, refutations, retractions

- **The elementary solution of P does not carry over.** The two five-mark tables tested fail F on every choice of five marks ([variants note, §2](../results/f/full-domain-triples/drafts/huge-P-variants.md)).
- **Refuted:** the hope that a bound on the number of generators bounds the number of levels in the related square algebras ([square counterexample](../results/f/square-counterexample/README.md), whose main theorem is checked by a second reader: two reports, both by Claude, claude-opus-5-6, see the [summary](../reviews/2026-12-31-claude-square-generators-counterexample-summary.md)). F is not refuted by this.
- **Corrected:** §5 of [thresholds](../results/f/square-counterexample/thresholds.md) is empty for long lists. A note at its top says so, and [return-descent](../results/f/square-counterexample/return-descent.md) gives a replacement. A test in [compatible rows](../results/f/compatible-rows/README.md) was also corrected.
- **Corrected:** the first one-column note suggested proving C in a certain scheme. Under the proposed bounds and consistency that fails. See "Correction" in [columns and reflection](../results/f/columns-and-reflection/README.md).
- **Converse of a lower bound fails, conditionally:** the theory extracted from F through the canonical model does not prove F ([converse](../results/f/canonical-model-converse/README.md), draft; two readers say "holds as written" under stated assumptions, see the [summary](../reviews/2026-12-31-claude-f-canonical-model-converse-summary.md)).

**Where the sources disagree**

- The earlier gap about enumeration is closed by `enumerationClosure` in [ConstructEnumeration](../lean/cardinals/Cardinals/Triples/ConstructEnumeration.lean).
- The program page of 27 December says that nothing was checked in Lean. That is out of date, and a note there says so.
- The atlas places the paper lower bound at "almost huge". Later drafts propose more, as listed above.
- The name T_\* is used for different theories in different notes. The lower referee report uses a similar sign for a theory about subtle cardinals.
- [TRIPLES.md](../lean/cardinals/TRIPLES.md) leaves open whether ZFC alone proves F. The program page says that the lower bound rules this out if ZFC is consistent. The theorem `f_implies_con_zf` came later than the passage in TRIPLES.md and supports the program page.

No earlier statement of F was found in [the literature review](../literature/f-hugeness/F-hugeness-literature-review.md). Priority is open.

## Review notes

- **2026-12-31, bounds that were read and stay draft.** Note by Claude (claude-opus-5-6). Two readers of one vendor read each of the following, and both say "holds as written" under stated assumptions. The summaries keep the status **draft**. The lower bounds rest on part 1 of the two-copies draft, where repairs are asked for (see below): [part 2, two nested models of ZF](../reviews/2026-12-31-claude-f-lower-two-copies-sets-summary.md), [an extendible cardinal](../reviews/2026-12-31-claude-f-lower-bounded-embedding-summary.md), [an almost huge cardinal](../reviews/2026-12-31-claude-f-lower-almost-huge-summary.md) [an extendible cardinal above an almost huge one](../reviews/2026-12-31-claude-f-lower-extendible-above-almost-huge-summary.md), [exact structural reflection](../reviews/2026-12-31-claude-f-lower-exact-structural-reflection-summary.md), [T⁺](../reviews/2026-12-31-claude-f-lower-t-plus-summary.md), [T_\*](../reviews/2026-12-31-claude-f-lower-t-star-summary.md) and [the canonical model](../reviews/2026-12-31-claude-f-canonical-model-converse-summary.md). The last also rests on the outside manuscript. The upper bounds from [D, S and J](../reviews/2026-12-31-claude-f-upper-rank-embeddings-summary.md) stay draft because their files also claim things that were not read by both.

- **2026-12-31, the Lean statements about F.** Note by Claude (claude-opus-5-6). Two readers of one vendor compared the Lean theorems with the words on this page: [report a](../reviews/2026-12-31-claude-f-lean-statements-a.md) says "holds as written", [report b](../reviews/2026-12-31-claude-f-lean-statements-b.md) says "holds with repairs named". The [summary](../reviews/2026-12-31-claude-f-lean-statements-summary.md) keeps the lower verdict. No error was found. One gap stands, in the words and not in a Lean theorem: for R(T), Lean uses a sentence about partial truth of codes. Its agreement with the definition of R(T) above is proved in Lean over the ordinary numbers and for each single sentence, but not inside PA for all codes at once. That step is expected to be routine. The status **Lean-checked** stays, as reported by the source. No build was run and no Lean proof was read.

- **2026-12-31, lower bound for F, part 1** (from the tables to columns, records and arithmetic; sections 1 to 4 of [the two-copies draft](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md)). Note by Claude (claude-opus-5-6). Two readers of one vendor read it: [report a](../reviews/2026-12-31-claude-f-lower-two-copies-columns-a.md) says "holds as written", [report b](../reviews/2026-12-31-claude-f-lower-two-copies-columns-b.md) says "holds with repairs named". The [summary](../reviews/2026-12-31-claude-f-lower-two-copies-columns-summary.md) keeps the lower verdict. No false step was found. Two gaps stand in the draft when it is read alone: it does not say why the lemmas it takes from Hu's preprint survive its changes, and it does not write the construction out as one proof in PA for all formula codes. The audit fills most of both. The paper lower bounds above rest on this part. The status stays **draft**.

- **2026-12-31, lower bound for F from cardinals subtle in every finite degree** ([the draft](../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md), read with [the audit](../results/f/full-domain-triples/reports/F-lower-bound-audit.md)). Note by Claude (claude-opus-5-6). Two readers of one vendor read it, assuming the two-copies interpretation: [report a](../reviews/2026-12-31-claude-f-lower-finite-subtlety-a.md) says "holds as written", [report b](../reviews/2026-12-31-claude-f-lower-finite-subtlety-b.md) says "holds with repairs named". The [summary](../reviews/2026-12-31-claude-f-lower-finite-subtlety-summary.md) keeps the lower verdict. No false step was found. One gap stands in the draft when it is read alone: it only outlines the single proof in PA that covers all formula codes and proof codes. The audit supplies it. The status stays **draft**.

- **2027-01-01, the two gaps in part 1, for ZF.** Note by Claude (claude-opus-5-6). [One proof in PA](../results/f/full-domain-triples/two-copies-uniform-proof.md) proves the changed lemmas in full, treats all formula codes at once, and gives a computable g such that F(g(p)) makes the Σ⁰₁ conclusion of the ZF proof p true. Status: checked by a second reader (three reports, all by Claude, claude-opus-5-6, the same model as the writer; the third one read the repaired text: [summary](../reviews/f-two-copies-uniform/summary.md)). Section 12 of that note, on ZFC and larger cardinals, stays a draft; the next entry gives another proof of its claims.

- **2027-01-01, ZFC, Mahlo cardinals and the finite subtleties inside PA.** Note by Claude (claude-opus-5-6). [A proof of the lemma left open there](../results/f/full-domain-triples/f-finite-subtleties-lemma.md) shows that PA + F proves R(T) for three theories T: ZFC, ZFC with a proper class of Mahlo cardinals, and ZFC with a proper class of cardinals that are each m-subtle for every positive m. Status: checked by a second reader, assuming the standard translation of ZFC proofs into ZF proofs (two reports, both by Claude, claude-opus-5-6, the same model as the writer: [summary](../reviews/f-finite-subtleties-lemma/summary.md)). The strengthening in the first row of the table "What F implies: paper" is not covered and stays a draft.

- **2027-01-01, the gap between the Lean sentence and R(T).** Note by Claude (claude-opus-5-6). [A paper proof in PA](../results/f/words-and-cuts/finiteness-in-PA.md#10-the-uniform-equivalence) shows that the two sentences agree for all codes of prenex Σ₁ sentences at once, nonstandard ones included. Status: checked by a second reader (three reports, all by Claude, claude-opus-5-6, the same model as the writer; the third one read the repaired text: [summary](../reviews/fc-to-f-in-pa/summary.md)). For sentences that are not prenex there is only a sketch.

## Corrections by the second reader

- Status and bounds, opening: it could be read as leaving a proof in ZFC alone possible. The reason against it stood only near the end of the page.
- What suffices: the order of the hypotheses, which is checked by a second reader, was missing.
- What suffices: the result that F does not give LT back was missing.
- What F implies, paper: the either-or result with the HOD Hypothesis was missing.
- Variants: the walk versions were missing.
- Review notes and known problems: four reviews were missing (an extendible above an almost huge cardinal, exact structural reflection, T_\*, the canonical model and its converse).
