# Summary of two reports: F implies reflection for the super A₂ theories and for exact structural reflection at a fixed pair

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-f-lower-exact-structural-reflection-a.md), [report b](2026-12-31-claude-f-lower-exact-structural-reflection-b.md) and the two files they read, at commit 4a9622ee2520. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for both files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: PA + F proves uniform arithmetic Σ⁰₁ reflection for T† (iterated approximations of a super A₂ embedding) and, for each fixed m ≥ 1, for T_m (exact structural reflection at a fixed pair of inaccessible cardinals). Also T_{m+1} proves reflection for T_m, T_m proves it for T† when m ≥ 2, and a huge cardinal gives it for T† and for each T_m.
verdict: holds as written

The verdict is conditional. It assumes the earlier lower-bound chain for F, which consists of drafts, and the iteration lemmas of a preprint by Hu. No error and no gap stands. Nine minor points stand, three of them in a weaker form than reported. The status stays draft; the reasons are below.

The files:

- **S**: [F-super-A2.md](../results/f/exact-structural-reflection/F-super-A2.md), the super A₂ theories and T†
- **E**: [F-exact-structural-reflection.md](../results/f/exact-structural-reflection/F-exact-structural-reflection.md), the theories T_m

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written, assuming the earlier chain | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds as written, assuming the earlier chain | 0 | 0 | 5 |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. One minor point is common to both (point 1 below). They differ in coverage.

- **S, sections 1 to 4.2.** Report a went through section 4.2 and read sections 1 to 4.1 without auditing them. Report b used sections 1 to 4.1 as given and read section 4.2 only for the facts used later. So neither report vouches for sections 1 to 4.1.
- **The bounded-embedding note.** Report b went through its sections 6, 8 and 9. Report a read the note and did not audit it.
- **The comparison with F from above**, R(T_B) ⇒ F in S, section 12. Neither report checked it. It has its own [summary](2026-12-31-claude-f-upper-almost-2-huge-summary.md).
- **Confidence.** Both give about 88 percent for the new argument, given the imports. Report a adds about 95 percent for the comparisons that do not use F, and about 75 percent for the whole implication from F.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The height s in the homogeneity step: E, section 5, second paragraph** (a1, b1). The sentence moved by the symmetry should name s as a ground parameter. Correctness of M_s was proved for the chosen s only. Repair: write "the existence of a lift onto M_s, for this s". The argument allows it, because s is a ground ordinal. Report a names S, section 8.2, too. There any height above b will do, so nothing depends on it.
2. **An unneeded disclaimer: S, section 5, last paragraph** (b2). It says "We use only the unqualified claim". But S, sections 8.2 and 10.1, and E, section 3.2, use the version with a lower bound and a prescribed restriction. Repair: limit the remark to sections 6 and 7, and display the class and the test for the longer tuple.
3. **The lower inclusions: E, section 8.1** (b4). The text says that they follow as in section 7. There V_κ is a member of the domain of u. Here it is the domain itself, so V_κ ≺ V_λ must be obtained another way. Repair: for each formula code φ, the structure V_κ satisfies "for all x in V_p, φ(x) holds if and only if V_p satisfies φ(x)". Apply u. In V_λ the same holds with V_κ in place of V_p. With V_s ≺ V_λ this gives V_κ ≺ V_s.
4. **Two definitions of agreement: E, section 3.2** (b5). The class of failing requests uses agreement relative to the evaluating universe. The test uses the formulas χ\*. The text says that the roles differ and that the two coincide below θ. Repair: display both.
5. **Which generic: S, section 10.2, first paragraph** (b3). "Every generic" does not name the forcing. Repair: state the induction for generics of Q_θ, and say there that the answer at height h depends only on ranks that the later tail does not change.
6. **One sentence with the order as a variable: S, section 10.1** (a4), in a weaker form. The text does give the reason: the order is a variable in one fixed formula. What is missing is the formula. Repair: name the class of tuples (p, r, α, b, f) that have no child in the evaluating structure.
7. **The list of comparisons grows with m: E, section 5, last two paragraphs** (a3), in a weaker form. The text says that the list is fixed for this m, and section 3.1 treats each formula separately. Repair: one sentence saying that the induction on subformulas is done outside PA, once for each m.
8. **Coverage by bounded names: E, section 4.1** (a2), in a weaker form. The argument in the text is right but short. Report a's other argument is easier to check. "Every rank below h has size below h" mentions no name, so the symmetry applies to it. A short sequence of ordinals then codes each such rank, and the closure of the tail puts that sequence at a bounded stage. Repair: optional.
9. **The letter D** (a5). In S it is an earlier note, a test, a structure and a property. In E it is S itself. Repair: separate letters.

## Points judged mistaken

None in full. In points 6, 7 and 8 the text already answers part of what the report asks. In point 1 the remark about S, section 8.2, does no harm to the proof there.

## What I checked again

I went to the place of each finding. I did not read the whole proof again as a third reader.

- **E, section 5, with section 4.3.** Correctness of M_s comes from the agreement of V_s with C for the chosen s. It does not use the second master condition. Fixing s in the moved sentence is therefore enough.
- **S, sections 5 and 8.2.** A lower bound and a bounded part of j are members of C. They enter as varying entries of the tuple, and never as fixed parameters. So the comparison lemma of section 2 applies to the longer tuple in the same way.
- **S, section 10.1.** The order α is below θ, so it is a member of C and can be an entry of the tuple. The induction in N then uses one formula.
- **E, section 3.1.** At the existential step a true tuple has a witness below θ, and a false tuple has none in the interval I. Both directions hold.
- **E, section 4.1.** Both arguments for coverage.
- **E, section 8.1.** The repair in point 3.

## Not checked by anyone here

- The earlier chain, as part of this claim. Its reports in this folder are:
  - two-copies note, part 1: [summary](2026-12-31-claude-f-lower-two-copies-columns-summary.md), "holds with repairs named"
  - two-copies note, part 2: [summary](2026-12-31-claude-f-lower-two-copies-sets-summary.md), "holds as written", assuming part 1
  - bounded embedding: [summary](2026-12-31-claude-f-lower-bounded-embedding-summary.md), "holds as written", for its statement (1) only
  - almost huge: [summary](2026-12-31-claude-f-lower-almost-huge-summary.md), "holds as written", assuming the two notes above
- The [continuation note](../results/f/exact-structural-reflection/F-almost-huge-with-extendibles.md). By S, section 10.3, T† does not need it, and neither does T_m.
- S, sections 1 to 4.1, as said above.
- The treatment in PA of arbitrary proof codes, which both files import.
- [Hu's preprint](https://hexagonmath.org/pdf/2612.03816v1) beyond the lemmas of sections 15 and 16 that the readers looked up. I did not open it, nor the paper of Bagaria and Lücke.
- No part was checked in Lean. The small scripts of both readers test single steps only.

## Status

The status stays **draft**, in both files, for three reasons.

1. [README.md](README.md) asks that the whole argument be read. Neither report vouches for sections 1 to 4.1 of S. E rests on them too.
2. Every step from F uses the two-copies interpretation. Its first part has the verdict "holds with repairs named". Those repairs are not yet made and read again.
3. Each file has one status for several claims.

What would settle it: the repairs in part 1 of the two-copies note with a new reading, and a full reading of S, sections 1 to 4.1. The comparisons among the theories (S, sections 9 and 11, and E, sections 6 and 7) do not use F. Both readers went through them. They could get their own status line once the headers name each claim separately.

I changed no header, no principle page and no other report. There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits S or E can take the nine points from here.
