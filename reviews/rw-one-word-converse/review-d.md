# Report: One whole word, sharps give the determinacy back, and the exact strength of RW_1 (reader d, Proposition 7 and the whole note once)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [rw-one-word-converse.md](../../results/rw/replay-windows/rw-one-word-converse.md) at commit 8d333d3a6ca7 (SHA-256 beginning 0710a95f8445). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6), in several separate instances; Proposition 7 was written by the reader who wrote report c
reader: Anthropic Claude (claude-opus-5-6), a separate instance that wrote no part of the note and no earlier report. It formed its view of Proposition 7 before it opened the earlier reports
other vendor: no. The writers and all four readers are the same model, so they can share blind spots
claim: (Proposition 7) T_1 with Σ¹₃ induction proves the consistency of T_1 + ∀n Ch(n), and so of E = ACA_0 + ∀n Ch(n). If E is consistent, E has strictly fewer Π⁰₂ theorems than T_1 with Σ¹₃ induction. The other parts of the note, with the statements given in report c, were read once.
verdict: holds as written

## Verdict for each part

| part | verdict |
|---|---|
| Proposition 7, assuming Theorem 3(c) of one-whole-word.md | holds as written; two remarks on wording, findings 2 and 3 |
| Theorem 1, (iii) to (i) and (ii) | holds as written |
| Theorem 1, (i) to (iv), assuming Theorem 3(c) of one-whole-word.md | holds as written |
| Lemma 2 | holds as written, same assumption from right to left |
| Theorem 3, assuming sections 3.1 to 3.4 of replay-windows.md | holds as written |
| Theorem 4, Corollary 5, Proposition 6 | hold as written, with the assumptions the note lists |

## Checked

**Proposition 7, line by line.**

- *The axioms are true.* The theory proves ∀n Ch(n) by Corollary 5(b). It proves "every real has a well-founded blueprint" by Theorem 1, from (i) to (iii). This needs Theorem 3(c) of the source note (finding 1).
- *F is one fixed finite list.* ACA_0 has a finite axiomatization in which each axiom is a universal set quantifier prefix, then at most one block of existential set quantifiers, then an arithmetical formula. By (iii) to (i) of Theorem 1, F proves determinacy for a universal Σ¹₁ formula, so all of T_1. The Σ¹₃ induction of the outer theory is not in F, and the proof does not say that it is. Otherwise Gödel's theorem would be violated.
- *Which formulas occur.* I went through the axioms and followed each subformula with its side. "h is a well-founded blueprint for b" stands on the left. Below it come, on the left, "if β is a well-order then M(h,β) is well-founded" and "M(h,β) is well-founded". On the right come "β is a well-order" and arithmetical formulas. So a Π¹₂ formula never stands on the right. This matters, because P would otherwise have to say that a Π¹₂ formula is false. The axioms themselves, which are more complex than Π¹₂, never reach the right side, so no initial sequent is made of them.
- *Why "plain" formulas are left out of P.* "b has a well-founded blueprint" is Σ¹₃ and ∀n Ch(n) is a number quantifier before a Σ¹₃ formula. A conjunction of Σ¹₃ facts of variable length would need a choice principle to stay Σ¹₃. The proof avoids this, since plain formulas are true for every value and need not be recorded. This is the delicate point, and it is handled.
- *P(i) is Σ¹₃.* One existential set quantifier gives the path and the values. Then come a number quantifier over the formulas of the last sequent and a fixed Π¹₂ matrix. Truth on the left is Π¹₂, Σ¹₁, Π¹₁ or arithmetical, falsity on the right is the negation of a Π¹₁, Σ¹₁ or arithmetical formula. The number quantifier goes into the universal set quantifier. No choice principle is used.
- *The step.* I checked each rule. Universal on the left: any value is allowed, and an unassigned variable in the term gets an arbitrary value. Existential on the left and universal on the right: the new variable gets a witness or a counterexample, and one value is enough. Only one step is taken at a time, so there is no dependent choice. Set quantifiers are instantiated by variables only, because the language has no set terms. The rules for connectives and the structural rules are immediate.
- *The end.* The path cannot be continued from an initial sequent, and the derivation has finite height, also when it is a nonstandard number. Cut elimination is available in PA.
- *The last paragraph.* E contains PA and is given by a computable list, so the second incompleteness theorem applies. The consistency statement is Π⁰₁. The hypothesis "E is consistent" is the right one. The inclusion is Proposition 6(c).

**Attempts to break it.**

- *Too much induction?* Σ¹₃ induction should not prove the consistency of a theory that contains it. T_1 + ∀n Ch(n) has induction only for sets and for what its comprehension gives, so there is no conflict.
- *Too complex axioms?* With Σⁿ induction in arithmetic one gets consistency of a weak theory with true axioms of the form ∀∃ before a formula one level lower. "For every b there is h with a Π¹₂ property" has this form at level 3. One level more would fail, and it is not needed.
- *Chains of nonstandard length.* Ch(t) is used for a term t. Its value is a number of the theory, and ∀n Ch(n) covers it.

**What the proof gives beyond its statement.** It shows that T_1 + ∀n Ch(n) itself has strictly fewer Π⁰₂ theorems than T_1 with Σ¹₃ induction, if it is consistent. By Proposition 6(c) this is T_1 with induction for the one formula Ch(n), up to equivalence. Whether E and T_1 + ∀n Ch(n) have the same Π⁰₂ theorems is not settled by the note, and the note does not claim it.

**The rest, once.** I read sections 1 to 6 with sections 3.1 to 3.4 of replay-windows.md and sections 1 to 4 and 6 of one-whole-word.md beside them. I looked again at these places.

- The rule for the ordinals in 2.3 and its direction along a path in 2.4.
- The change of indices from q* to p_i in 2.5, and that only values of the rank function leave the model.
- Facts 1 to 4 of Lemma 2 when the number of variables of a term is nonstandard.
- The clause on live rows in H, and that one round keeps it.
- That e lies in the cut, because K is the first bound and lies above e.
- That the whole chain is recursive in its last member, by one program.
- The list in section 6 of what survives without Theorem 3(c). It is right for the parts it names. It does not speak of Proposition 7 (finding 1).

**The gaps named before.** I then read reports a, b and c and sections 8 and 9 of the note.

| gap | closed? |
|---|---|
| a1, b1: H without the clause on live rows | yes, the clause is in H and the step keeps it |
| b2: Lemma 2 used beyond its bound | yes, by the one form with D_0 |
| a3, b3: "in the negative" | yes, the two halves are told apart |
| a2: Theorem 4(a) without Theorem 3(b) of the source note | yes |
| a4, b4: nonempty orders in (B3) | yes |
| c1: where (B3) is used | yes |

## Not checked

- Theorem 3(c) of the source note and the outside theorems under it. I read its proof and did not referee it.
- Textbook facts: a finite axiomatization of ACA_0, cut elimination in PA, completeness in ACA_0, conservation over PA. I opened no textbook. One web search for published work on induction and reflection in second-order arithmetic found neighbouring results only. I opened none of them, and nothing here rests on them.
- Manthe's paper, and Corollary 9 of fewer-replay-points.md, which is a draft.
- There is no script for this note and I ran none.

## Findings

1. Place: the list "Depends on" in the header, and the list in section 6 of what would be lost without Theorem 3(c) of the source note.
   Problem: Proposition 7 was added later and is in neither list. It uses Theorem 1 from (i) to (iii), so it has the same assumption as Corollary 5(b), and it would lose its proof as well.
   Repair: made in the header, and said in section 10 of the note.

2. Place: proof of Proposition 7, the list of the two kinds of formulas.
   Problem: no error. Two sorts of formulas are not named. One is an axiom without an existential set quantifier, such as set induction or an axiom of arithmetic. Its instances are of the second kind, and they are true on the left because the axiom is true, not because something below them was true. The other is "if β is a well-order then M(h,β) is well-founded", which is a combination of Π¹₁ formulas. It is equivalent to a Π¹₂ formula, and it occurs only on the left.
   Repair: none needed for the argument. Said here for the next reader.

3. Place: the same proof, "P(i) is Σ¹₃".
   Problem: no error. The reason given is that there are finitely many shapes. One also needs that the number quantifier over the formulas of a sequent goes into the matrix without a choice principle. It does, as explained above.
   Repair: none needed.

## What the result depends on

- [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md), Theorems 1(c), 2 and 3(c): checked by a second reader of the same model, assuming the outside results named there.
- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 3.1 to 3.4: read as part of the claim on all fixed depths, which is checked by a second reader.
