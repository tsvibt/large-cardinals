# Report: Local actions and rank embeddings from UNF

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/unf/copying-jumps/UNF-embeddings.md`, with `UNF-sets.md` and `UNF-reflection.md` in the same folder, at commit 88038883bea1. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not named in the source)
reader: Claude (claude-opus-5-6), one of two readers of this claim; I have not seen the other report
other vendor: yes
claim: PA with UNF proves uniform Π⁰₂ reflection for T₁ = ZF + "Ord is essentially subtle" + {at least k weakly supercompact cardinals : k ≥ 1}, and for T₂ = ZFC + "Ord is essentially subtle" + {at least k measurable cardinals : k ≥ 1}.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 4.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## The claim in my own words

A UNF system is a finite chain with partial increasing maps (jumps), closed under a left distributive product, and with a supply of jumps between consecutive roots. Suppose such systems exist with any number of roots. Then every Π⁰₂ sentence proved by T₁, or by T₂, is true, and PA proves this implication uniformly in the code of the proof. Each proof uses only finitely many of the axioms "at least k". Neither theory has one axiom that speaks of all k at once.

"Weakly supercompact" means: for all γ > κ and a ∈ V_γ there are γ̄ < κ, ā ∈ V_γ̄ and an elementary j from V_{γ̄+1} to V_{γ+1} that sends its critical point to κ and ā to a. Without Choice this is not claimed to be the usual notion of supercompactness.

The argument has four layers.

1. The jumps give long arrays of columns. Every pair of columns is joined by single jumps.
2. Formulas are tested on columns. A proof of a contradiction turns into a bound on the length of an array where its assumptions can all hold. This proves PA inside the tests.
3. Finite tables ("labels") serve as objects. Two routes to one common query give the same upper cut and different lower cuts. This proves ZF and the subtlety scheme.
4. The new step: a real jump J acts on all labels below a cut n at one fixed time, through the relation D(J,x,y). J then respects any finite list of formulas between the cuts n and Jn. Satisfaction for set structures is one of these formulas. So J yields an elementary embedding of ranks, and the small-row scheme makes it a set.

Only the product laws and the supply of jumps are used. Uniqueness of normal forms is not used.

## What I read

- In full: `UNF-embeddings.md`, `UNF-sets.md`, `UNF-reflection.md`, `Normal-forms.md`, `principles/unf.md`. I checked `UNF-reflection.md` §8 (the ramified extension) only as far as its record construction is reused.
- From `Normal-forms.md` the proof needs only the statement in §1. Its upper bound plays no part here, and I did not judge it.
- I read no other report on UNF before reaching this verdict.

## Checked

**Arithmetic note, §§2 to 7.**
- The array construction: domains, critical points, strict slack, and the count H + 2 + L(H + 1).
- Transport under words that fix B.
- Compression: the word JQ carries the first m edges, and its new first column agrees with the failing prefix through index r.
- Numerical induction along the short chain. Ranks q, q+1, q+2 fit in H ≥ q+3. The presence of n at S gives a chain that starts at V⁻ and ends below the top of V.

**Sets note, §1.**
- All witnesses for one pair agree on the whole prefix through X₀. This survives transport also at points that are not images, because the copied edit fixes both the argument and its value. Distributivity is used exactly here.
- Composition of passages, and the reserve jumps K. They fix B because c(K) = J(T₀) > A(J).

**Sets note, §§2 to 5.**
- The label domain is defined before any formula is evaluated, so the records are not circular.
- The maps I and J agree below m and on M, while I(y) < Jm for all y < M.
- Both clashes that prove a record exact.
- The implication from the larger record to the smaller one on arbitrary fresh inputs. Its extra letter N·J is legal because B(J) < A(K) < K(J(T₀)).

**Sets note, §§6 to 8.** The axioms of ZF one by one, the trace argument for the subtlety scheme, and the passage to L.

**Embeddings note, §1.** Coherence for the action on jump labels. The identities (h∗f)∗g = f∗g and (J∗G)∗g = J∗(G∗g) meet the side conditions of distributivity and of fixation. They also hold after a common transport.

**Embeddings note, §§2 and 3.**
- The larger family of slots is closed under composition and contains the zero family.
- D is total. The output with zero bits is a legal table, since only true bits must persist.
- D composes, and it is covariant under both strict and same-time transport.
- Two outputs for one input become equal under every strict advance.

**Embeddings note, §4.** The reverse passage is the most delicate step. I is (P·W)D₀. On the support of an input u below n it equals PW, because P and D₀ fix that support. The time P(T₀) is strictly later than T₀. So Iu and Py are both the slot of u at (P(T₀), PW), and they are literally equal. The forward passage needs only that QD₀ fixes the support.

**Embeddings note, §5.**
- The order m < n < m′ < n′ < t.
- J is a legal parameter at the common query.
- For each further word N, the word W(N·J) witnesses the lower bit on exactly the same intermediate tuple y.
- Equivalence (1) follows from the two implications and four exactness statements by propositional logic.
- I tried to break (1) with the formula "u₁ = u₂", taking two different labels whose slots agree on all indices that factor through J. At the common query the transported exactness test excludes a persistent difference between them. There is no contradiction.

**Embeddings note, §6.**
- Well-foundedness and bisimulation agree for inputs below n.
- Old sets gain no new subsets in the larger interpretation. This uses the lower small-row scheme with new upper parameters. The scheme is installed as a universal sentence before transport, so that is legitimate.
- The order κ < λ < κ′.

**Embeddings note, §7.**
- h is well defined, respects membership, fixes everything represented below m, and sends κ to κ′.
- The parameter η is the same on both sides.
- The graph of h on X is a set by the small-row scheme with J as an outside parameter.
- Elementarity holds for all internal formula codes. Numbers are fixed, and h(s) = j∘s holds for each finite assignment s, by (1) with three inputs.
- κ is an uncountable cardinal. The induction over several past cuts works, since each cut is strictly below the next.

**Embeddings note, §8.** Measures from the small embeddings in ZF, ordinal definability from the finite list of measures, and the transfer of the subtlety scheme to that inner model.

**Small computation.** With my own script I closed the five maps of `Normal-forms.md` §3 on the chain through 17. I got 12 labels, 18 products and 7 triples, as the source says, and all product laws hold. For words P, W of length at most two I then compared (P·W)P with PW on all points and all jump labels below each bound. There were 392 cases and no failure. In 298 of them P fixes the bound, and P·W equals PW there, as §4 needs. This tests the algebra only. The system is far too small to hold an array.

**Cited definitions, looked up.** Definition 1.4 of Bagaria, Koellner and Woodin, and Definition 1.3 of Lücke, say what the notes use. Definition 1.5 of the first paper does add a correctness clause, as the note warns.

## Not checked

- The papers by Hu, which the source names as its model. The notes give their own proofs, and I checked those.
- Lücke's equivalence with strongly unfoldable cardinals. The note reports it as background and does not use it.
- Standard facts taken on trust: Gödel's L, ordinal definability from a finite list of parameters in ZF, and the translation of a usual proof system into the signed calculus.
- A full formalization in PA. I checked that each step has a bound computed from syntax and that the label domains are finite. I did not write out the primitive recursive functions.
- The later notes that start from this step: higher images, measures, extenders, core model, two collapses.

## Findings

All four are minor: wording, or a fixable slip.

1. Place: `UNF-embeddings.md` §5, the paragraph that begins "If x is a given object parameter below n at T" (line 123).
   Problem: "Read any strict future slot to get the displayed graph condition" can be read as saying that one slot is enough. D asks for equality on every slot.
   Repair: write "for every strict future slot (v,ρ), both sides equal x[v,ρJ]". This is what the argument gives.
2. Place: `UNF-embeddings.md` §8, last paragraphs.
   Problem: no explicit height or number of columns is given, unlike in the two earlier notes. The reader must collect the requirements from several places.
   Repair: state that H is at least q+1 and at least r+2 for every recorded formula of rank r. Then add up the columns: the k+1 past columns, the preliminary columns for numerals, the source C, the wait for exactness, the carried block, U and V.
3. Place: `UNF-reflection.md` §§2 and 4.
   Problem: the tests quantify over every "allowed J", but the word "allowed" is explained only in passing, under Transport. The exact definition, a word that fixes B pointwise, comes in `UNF-sets.md` §2.
   Repair: define it once in §4 of the arithmetic note, before the definition of KP.
4. Place: `UNF-embeddings.md` §7.
   Problem: h maps old classes into the larger interpretation, and old classes are identified with their images under inclusion. The phrase "h fixes every ordinal below κ" depends on this identification, which is made two pages earlier. The text also does not say that the formula defining κ from m and n is among the signs carried by both routes. It says only that this formula is used.
   Repair: one sentence for each.

Outside the proof: the table in `principles/unf.md` has no row for this bound, although the text below it names the step. I changed nothing there.

## Confidence and what would change it

About 85 percent that the argument is correct. It is long, and every layer uses the one before it.

What would lower it:
- a label domain and a word for which the literal equality Iu = Py in §4 fails. It carries the whole new step;
- a place where the block of columns after T is used with a fact that was not installed before transport;
- an array condition that fails after transport at points that are not images. I found none, but this is where distributivity is indispensable.

A machine check of §§1 to 5 of the embeddings note would raise it most. Those sections are finite combinatorics, with no set theory.

## What the result depends on

- `results/unf/copying-jumps/UNF-reflection.md`, §§1 to 7: draft.
- `results/unf/copying-jumps/UNF-sets.md`: draft.
- The statement of UNF in `results/unf/copying-jumps/Normal-forms.md` §1: open as a principle. Here it is the hypothesis.

I read the first two as parts of this argument, so the verdict covers them as far as listed under "Checked". This report changes no status.
