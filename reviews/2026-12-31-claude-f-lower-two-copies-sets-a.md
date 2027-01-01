# Report: lower bound for F, part 2: from records to ZF, two cutoffs, Mahlo cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from [F-two-copies-Mahlo.md](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), [F-lower-bound-audit.md](../results/f/full-domain-triples/reports/F-lower-bound-audit.md) and [F-all-finite-subtleties.md](../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md) at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), one of two separate readers; I did not see the other report
other vendor: yes
claim: Assume part 1 (the finite columns, the tests, the labels, the records, and the structure H with its arithmetic). Then H contains a model of ZF inside a Zermelo universe, two ordinals of that universe satisfy the same formulas with parameters below the smaller one, and PA + F proves uniform arithmetic Σ⁰₁ reflection for ZFC with a proper class of Mahlo cardinals.
verdict: holds as written

The verdict covers part 2 only. It assumes part 1, which is a draft. I found no error and no gap. Four minor points are listed below.

Below, L is the first file, A the second (the audit), S the third, and Hu is the [preprint by Hu](https://hexagonmath.org/pdf/2612.03816v1) that L adapts.

## The claim in my words

Part 1 gives a structure H of cells and labels. It is built by arithmetic recursion, and its satisfaction predicate is a formula of arithmetic. At every positive cell c, every relation on the labels below c that is definable in H is recorded by one label in cell c. Full induction holds for the numbers of H.

1. Labels, taken up to matching of members, give a universe V of Zermelo set theory without Choice.
2. F supplies a row P that can be applied twice to a whole old chain. It gives two cells c < d = Pc. For every formula θ that may speak about all of H, θ(c, y) and θ(d, y) have the same truth value when the other parameters y lie below c.
3. So the labels below c form an elementary part of the labels below d. The second part has one label that lists the whole first part. This gives Collection in the first part, hence ZF.
4. Let N_c and N_d be the two ZF models and κ < λ their ordinal heights. They are sets of V, and they contain every subset in V of each of their members. In V, κ and λ satisfy the same formulas with parameters in N_c.
5. In the constructible universe of N_d, κ is Mahlo. Elementarity then gives a proper class of Mahlo cardinals in the constructible universe of N_c.
6. All this is uniform in codes of formulas and proofs. Hence PA + F proves that every halting assertion proved by the theory is true.

H may be nonstandard and ill-founded from outside. The argument never uses outside well-foundedness.

## Read

- L, all of it. Sections 5 to 7 line by line. Sections 1 to 4 for the definitions and for the interface of part 1.
- A, all of it. L3, L4, "L3 continued" and the separate Mahlo check line by line.
- S, sections 1 to 3 line by line. Sections 4 to 10 once, not refereed.
- Hu, sections 5 to 9, for the definitions and the exact statements of the lemmas that L cites.
- The principle page [f.md](../principles/f.md). Its statement of F agrees with the one in L.
- Section 6 of [ONE-PAIR.md](../lean/cardinals/ONE-PAIR.md), read after my own check of L 6C.

## Checked

**The pair of columns (L 6A).** For x < b the calculation P²x = D_H A²x holds, because D_H fixes everything below and at b, and F bounds A²x for every x < b. This is the only place where the interval rule of F is needed in section 6. The edges S → O, O → T⁰ and PO → T⁰ follow by composition and by action. The cell with p = a = S₀ is eligible at O by the position-six witness. The last transport by L puts the cell above B_H, and the new row fixes below the new p. The count H+1+(ℓ+3)(2H+4) is right: ℓ+1 edges, one paired step, one transport.

**The endpoint p = a (L 6B).** Rollback is asked only for inputs below the old cell. That is enough for Hu Lemma 6.1, since there the row fixes the whole cell. I followed each bit separately.

- First bit: the stored pair is moved by the eligibility witness Q and stays below the old cell, so both readings roll back on that pair. The row I = Q ▷ W is then a permitted action that violates L₀ at T.
- Second bit: a failure of D₂ for the old source uses a pair below the old cell after an action J. The row (AJ) ▷ L fixes below AJ(a), so each rejection carries over to the new source. This gives D₂(Lλ) ⇒ D₂(λ), which is the direction used.
- Every required value is visible: QWA₅ < QT₀ ≤ QT₅ ≤ T₆.
- There is no circle. The label domains are enumerated first. The records are shown to occur in them afterwards.

**The comparison (L 6C).** This is the step I tried hardest to break.

- With Q the position-r witness of O → T and I = Q ▷ P, one gets Ic = IQc = QPc = Qd, I fixes below Qp_c = p_c, and IT_j = QPO_j for j < r. The first identity needs Qc = c. That holds because c is present at O and Q fixes below O₀.
- The sign at c goes by I to the prefix of QPO, and then along the prefixes to QT. At position k < r the witness Q ▷ D needs only values up to QT_k, and QT_{r-1} ≤ T_r. The image of T beyond that is never used.
- The unmoved tuple y is fully qualified at QT by Q ▷ Q. Since r is above six, eligibility is covered.
- Qy ⪯ y ⪰ Iy has the right direction on both sides. The forbidden instance (v, z) = (y, Iy) is at the identity, and the command is the Q-image of the command at T.
- The denial command itself follows by raising both signs to v. Both signs increase in each free label.
- Old cells and old numbers are fixed by Q and by I, so "comparison by equality" is correct for them.
- The argument does not look inside θ. So θ may quantify over all of H, which section 7 needs. It does not allow d as a further parameter. L says so.

**Use of the extra data.** Compression in a family needs subchains, simultaneous action, and independence from the fresh variables. The data O, P, c, PO satisfy all three. In the compression step the witness Q fixes below T₀, so it leaves O, c and d alone. The closures of part 1 hold for all available chains, so they also hold in this smaller family. The proof of bottom induction uses short chains outside the family. It carries only tests and commands along them, so this does no harm.

**Zermelo sets (L 5).** Well-foundedness passes to members and back. Matching gives Extensionality. The Power Set argument uses one fixed cell above x for all subsets, and comprehension at a higher cell to collect them. I found no hidden use of Replacement.

**ZF (L 6D).** The formula is relativized first, and label equality is then expanded by a global formula. This order is needed, and it is covered by the general form of 6C. Directedness below d for a list below c is witnessed by c itself. This uses that the top of c lies below p_d = Pp_c, and it does in the construction. Comprehension below c is inherited, because a record made at a cell below c is itself below c. For Collection, the list U of all labels below c has cell c, so it lies in the larger part. Members of an old s are old. The reflected statement has only old parameters. Partial functions cause no trouble.

**The two heights (L 7A).** Items 1 to 4 hold. Intersecting a bad row, or restricting a matching, to an old transitive row preserves the needed property, and the result is recorded at an old cell. Item 4 (every subset in V of a member of N_i is in N_i) follows by recording the matching members. Formula (**) follows because V is defined without parameters and N_t is defined from t alone.

**Certified constructible sets (L 7B).** V has no Replacement, so it may lack long constructible hierarchies. The definition asks only for one certificate, which is a set of V. Two certificates agree by least disagreement. The set of finite assignments of a stage is the same in N_d and in V by item 4. So a certificate of N_d is one in V. Only this direction is used.

**Inaccessibility (L 7C).** If τ is in N_d and is not strongly inaccessible in the constructible universe of N_d, then Bad(τ) holds in V. I checked successors, singular ordinals, non-cardinals, and failures of the strong limit property. For a first short cofinal map at κ, each value f(ξ) = η is transferred with old parameters α, ξ, η. So the map at λ has the same values, all below κ, and it is not cofinal in λ. For an injection of κ into the power set of α, the range and its order lie in N_c, and ZF there gives an order type below κ. This contradicts uniqueness of order types in V. Hence Bad(κ) fails.

**Clubs (L 7D).** The chosen club at κ and the one at λ have the same elements below κ. So κ is a limit of the second, belongs to it, and would satisfy Bad. The same predicate Bad, read in the same V, is used at both places. Stationarity is never moved between universes.

**Conclusion and uniformity (L 7E; A, "L3 continued").** κ is above every ordinal of N_c, so the existence of a larger Mahlo cardinal reflects to the constructible universe of N_c, one old parameter at a time. The extra axiom is one fixed sentence. For scheme instances A writes out a transformation of proofs: bound least stages by Replacement, repeat ω times, take the supremum, and define the set one level higher. It works one matrix at a time and does not need a truth predicate for the universe. Openness of a condition is not decidable, but the history of selections is given by a fixed arithmetic formula, and PA proves that it exists. The induction on proof lines is therefore an induction in PA. The heights and costs in 6C depend on the code of θ. This is allowed, because the conditions ask for realizations of every height and length.

**Later labels (S 2 and 3; A, L4).** These are not needed for the Mahlo bound. I checked them because they were assigned. In the pairing lemma the chain without its last column survives under Q, QO agrees with that last column through position six, and old pairs persist by (Q ▷ P)Q = QP. The chain Ix ⪯ I(x̄ at T₀) = I(Qx̄) = Q(Px̄) is right, and its last term extends to Qx′ at QT₀. I did not check the arity descent that follows.

## Small cases and cited theorems

- I computed the classical Laver table of size 128 with a script of my own. Both transport laws, (J ▷ K)J = JK and "K fixes below a implies J ▷ K fixes below Ja", hold for all 16,384 pairs of rows.
- In the table of size 32, rows 17, 13, 3, 2 visit the levels claimed, and row 17 has the bound that F asks for.
- I searched classical tables up to size 512 for a small instance of the configuration of 6C. There was none: the levels run out too soon. So 6C was checked by hand only. The computation gives no extra support for it.
- I compared the uses of Hu Lemmas 5.2, 5.4, 6.1, 6.2, 7.1, 7.2, 8.2 and Proposition 7.3 with their statements. Lemmas 5.4, 6.1, 6.2 and 8.2 are used within their hypotheses, or with the change L states. Hu's Theorem 5.1 needs a synchronized chain. L does not use it.
- Section 6 of ONE-PAIR.md proves the same comparison with two position witnesses and no denial command. It agrees with L 6C.

## Not checked

- Part 1: the closures of L section 3, the selection in L section 4, and the arithmetic of H. I read them for the interface only.
- Hu's preprint as a whole. It is an unrefereed preprint.
- The lecture notes of Marks that are cited for ZF and the constructible universe. I took the standard theorem that ZF proves each ZFC axiom relativized to L on trust. I did not open the notes, so I did not compare theorem numbers.
- The Lean files. The repository reports that Lean accepts reflection for ZF from F in PA, and a stronger Mahlo statement by a different route. I did not use this.
- The subtle cardinal bounds in A (L5, L6) and S (4 to 9), and the upper bounds.

## Findings

Errors: 0. Gaps: 0. Minor: 4.

1. Place: L, section 7E, paragraph 2; the same passage is used in L, section 6D, last paragraph.
   Problem: minor. The step from ZF to ZFC for arbitrary codes of scheme instances is only named there. This is the most important of the four points. Without a uniform procedure one would get reflection for each finite part only.
   Repair: point to A, "L3 continued", item 5, which gives the procedure. I read it and it suffices.
2. Place: L, section 6A, lines 221 to 225.
   Problem: minor. The names d_mark and e_mark are introduced in passing. For F, d_mark is the mark called c in section 1, and e_mark is the mark called d. A reader who takes d_mark to be d finds the wrong inequality.
   Repair: one sentence that matches the names.
3. Place: L, section 6D, paragraph on directedness, line 307.
   Problem: minor. "The larger segment has c as such an upper bound" needs c < d in the order of cells, that is, the top of c lies below p_d. This is true by 6A, but it is not recalled. With the endpoint convention p = a, a reader may doubt it.
   Repair: add "since the last coordinate of c is S₅ < O₀ = p_d". After an action, the same inequality is preserved.
4. Place: L, section 6B, definition of S₁ and S₂.
   Problem: minor. The bits at time v refer to labels at earlier times WA₀ < v, while the labels are enumerated from late times to early ones. This looks circular.
   Repair: say that the finished domains are used, and that the records are found in them afterwards. A, L2, says this.

## What the result depends on

- Part 1 of the same lower bound (L, sections 1 to 4, with the finite filter of 6B): draft.
- Hu, sections 5 to 9, for the calculus of tests: a preprint outside this repository.
- Standard facts about ZF and the constructible universe.

No result on subtle cardinals is used for the Mahlo bound.

## Confidence

High for the set theory in sections 5, 6D and 7, about 95 percent. About 90 percent for 6B and 6C, where the bookkeeping of times and prefixes is heavy. These figures assume part 1.

What would lower them: a formula θ and a position below r where the sign at c does not pass from QPO to QT; a rejection that grows in a label argument only in the wrong direction; or a use of section 7 that needs d, or anything defined from d, as a second parameter. What would raise them: a repaired text that states the exact interface of part 1 as one list, or a formal proof of 6C in the form used here.

## Status

I changed no status line and no other file. By the rules in [README.md](README.md), this verdict supports "checked by a second reader, assuming part 1, which is a draft", for the Mahlo bound only. If the other report gives a lower verdict, the lower one stands.
