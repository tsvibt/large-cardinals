# Report c: Jónsson cardinals and boards with a shifted copy inside, third reading

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from `results/measurable/jonsson-subalgebras/README.md` and `check-one-shift.py` in the same folder, at commit 737f831242a8. The text read has SHA-256 beginning `f29245880011`, the script `965f1a9f081d`. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6). Theorem 2 (d) and Proposition 5 were found by the reader of report b and written into the note by a later job
reader: Anthropic Claude (claude-opus-5-6), reader c, a fresh job that wrote none of the note. It formed its own verdict before it opened reports a and b
other vendor: no. The reading was assigned to the same side, so writer and all three readers are the same model
claim: the whole note as revised. In particular the parts that were new after reports a and b: one 2p-subtle cardinal proves Full Shift with p steps (Theorem 2 (d)) with its consequences; Proposition 5; the example in section 1; the ZFC theorem on operations given in advance in section 2; the reason added in the proof of Theorem 4
verdict: holds as written for every theorem, lemma and proposition; holds with repairs named for two side sentences (findings 1 and 2)

## Verdict per part

| part | verdict |
|---|---|
| Section 1, the example with (V_κ, ∈) | holds as written |
| Section 1, the sentence before it on operations "determined by the order alone" | holds with repairs named (finding 1) |
| Section 2: predecessor, failure of (★), the ZFC theorem, implications, example, chain of closed sets | holds as written |
| Lemma 1 | holds as written |
| Theorem 2 (a), (b), (c) | holds as written |
| Theorem 2 (d), and Full Shift from U and from Σ⁰₁ soundness of T | holds as written |
| Theorem 3 | holds as written |
| Section 5, from F₃ to Con(T) | could not be checked. It is Friedman's argument after his Lemma 5.3, which I did not read |
| Section 5, the limit from above | holds with repairs named (finding 2) |
| Theorem 4 and the nested chain | holds as written |
| Section 6, agreement without omission | holds as written |
| Proposition 5 | holds as written |
| Section 7, the remark on CS | could not be checked in full. Its second step is a draft elsewhere |
| Section 8, the script and its output | holds as written |

## Checked

**Definitions.** Score, regressive regularity and F₃ agree with Friedman 1998, pages 836, 839 and 840. The note uses Jónsson, Rowbottom, ω-Erdős, p-subtle, T and U as `definitions/` does. Friedman's Theorem 2.3 (p. 817) gives that subtle cardinals are inaccessible. Wilson, page 2, gives it for ω-Erdős cardinals. So the closed unbounded set E exists in (b), (c) and (d).

**Section 1, example.** A proper copy gives an elementary map from V_κ to V_κ that is not the identity. V_κ satisfies ZFC, so the map moves an ordinal. Its critical sequence is an element of V_κ, so its limit λ is fixed, and the map sends V_{λ+2} to itself. This is what Kunen's theorem forbids.

**Section 2, the ZFC theorem.** A counterexample on N points restricts to one on fewer points, and there are finitely many on each N. So König's lemma gives one on all natural numbers. At each step the function takes at most aᵢ + 1 values. For a tuple with least entry aᵢ, the other entries lie in Bᵢ. The case k = 1 is trivial. The predecessor refutes (★) in both cases, e₀ = 0 and e₀ > 0.

**Lemma 1.** All paragraphs were redone. I looked for trouble at p = 1, at e₀ = 0, at tuples with some entries fixed and some moved, and at mixed forward and backward iterates. There is none.

**Theorem 2 (d).** This is the part that most needed a reader.

- The marks e₀, …, e_p lie in H because p ≤ q − 1. So the first part of Lemma 1 applies, and A₀, A and C are those of Lemma 1. The only thing left is that every point w < e_p of A lies in H.
- Every member of A is j₀ⁿ(x) with x in A₀, since j₀ is injective and mixed iterates are restrictions of powers.
- For n < 0 the point w is in the range of the inverse of j₀, which is the domain of j₀, a part of H.
- For n > 0 and v ≥ e₀, the block of v is some i ≥ 0, and each step raises it by exactly one. As w < e_p, we get i + n ≤ p − 1.
- At step l < n the definition of j₀ˡ(v) uses marks up to e_{l+p}, and l + p ≤ 2p − 2. So J may be applied to that definition. After n steps the largest mark is e_{n+p} with n + p ≤ 2p − 1 = q − 1. So w is in H.
- For p = 1 the case n > 0 with v ≥ e₀ does not occur, and q = 2 is used only to have e₁ in H.
- The proof is uniform in p. So U proves Full Shift, T proves each instance, and PA sees this. The statement that each instance is a finite search is right.

**Theorem 3.** I rebuilt the induction. The points I tried to break were the number of entries of u in (ii), the largest mark used (e_{k+m} = e_p), the case distinction c_τ < z₁ at x⁺, the membership of ⌜u_τ⌝ in the board, and the first step i = 1. All are right. The rule reads only tuples below z_{k+i}.

**Theorem 4.** A₀ is closed under reselection and under L, and the induction in "Scores" needs nothing else. So the reason added after report a is enough. X_l is closed under scores because a score below |x| is a point of A₀ and is definable from x.

**Proposition 5.** The points below e_p are an initial segment of a finite order, so j(z) ≥ z. The least moved point m₀ is at most e₀. By induction mᵢ ≤ eᵢ, and each mᵢ with i < p lies in the domain. Condition 2 is inherited. The exception that the proposition names, whether the cube of the m's is in A, is the only one.

**Script.** Read and rerun: 9 seconds, and the same eleven lines as in section 8.

**A separate test.** I wrote a small program of my own, which is not kept. It took 6000 random boards with k = 1 or 2, t = 1 and 5 to 7 points, and listed all maps j of the kind in Proposition 5. In all 110051 cases the points mᵢ existed with mᵢ ≤ eᵢ. In 55586 of them they differed from the eᵢ. The chain of closed sets had the stated properties in every case. This tests bookkeeping only.

## The gaps named by reports a and b

I read both reports after the work above.

| finding | closed by the present text? |
|---|---|
| b1, a7: Full Shift from finite subtlety | yes, Theorem 2 (d) |
| a1, b2: agreement without omission | yes |
| a2, b4: statements about marks alone | yes, with a correct proof |
| b3: a copy of every structure inside itself | the example is right, but the new sentence was still too wide (finding 1). Now closed |
| a3, b5: CS and Marked Shift | yes. The dependence on a draft is stated in the header and in section 7 |
| b6: regularity of ω-Erdős cardinals | yes. The source says what is claimed |
| a6: scores on A₀ | yes |
| a5: "below e_p" | yes |
| a4: the script | yes. Patterns with up to six values are listed for k = 2, and t = 1 is stated |
| b7: the variant without fixed points | yes, Proposition 5 |

The argument of report a from a (3p+2)-ineffable cardinal is not used in the note, and I did not check it.

## Findings

1. Place: section 1, first paragraph, "If the operations of the structure are determined by the order alone … then the structure has a copy of itself inside itself".
   Problem: too wide. An operation can be fixed by the order through a definition that a closed part does not obey. In L[U], with U a normal measure on κ, some well-order of the universe is definable from ordinals. The least structure on κ isomorphic to (V_κ, ∈) with Skolem functions then depends on κ alone. By the example in the same section it has no proper copy inside itself. The proof of Theorem 2 (a) is not affected, because it uses a first-order recursion with one solution.
   Repair: say that the operations are computed from the order by a recursion that the closed part also obeys. Made in the note.
2. Place: section 5, "A limit from above", "any theory that proves U".
   Problem: the second incompleteness theorem needs a recursively axiomatized theory.
   Repair: add the words. Made in the note.

Neither repair touches a statement or a proof that another part uses.

## Not checked

- Friedman's argument after Lemma 5.3, and so Con(T). I only saw that Theorem 5.91 states the consistency claim and that the proof of Lemma 5.5 uses Lemma 5.3.
- The paragraph "Lower bound with attribution" in `Strength.md`, section 6. I read it but did not compare it with the original definition of Cover.
- The equivalence of the coloring form and the substructure form of Jónsson cardinals, Kunen's theorem, and the inaccessibility of ω-Erdős and subtle cardinals. All are standard or published and were taken on trust.
- The web searches in section 7, Friedman's later texts on shifts, and priority.

## What the result depends on

- Lemma 1, Theorems 2, 3 and 4 and Proposition 5: definitions and the standard facts just named.
- Con(T) from F₃: Friedman's published argument, through `results/supercompact/exact-and-cover/Strength.md`, section 6. Status there: draft.
- The remark on CS: the same section 6 (draft), and "Reduction over PA" in `common-source.md` (checked by a second reader).

## Sources opened for this report

- Harvey M. Friedman, *Finite functions and the necessary use of large cardinals*, Annals of Mathematics 148 (1998), 803–893, [arXiv copy](https://arxiv.org/pdf/math/9811187). Read: pages 817–818, 836–841, 891–892.
- Trevor M. Wilson, *Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle*, 2018, [arXiv copy](https://arxiv.org/pdf/1807.02207). Read: page 2.

## Status set by this reader

Theorem 2 (d) with its consequences, Proposition 5, the example in section 1 and the ZFC theorem in section 2 go from draft to "checked by a second reader". What uses the step from F₃ to Con(T), and the remark on CS, stay drafts. The questions in section 9 stay open.
