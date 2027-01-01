# Report: One whole word, sharps give the determinacy back, and the exact strength of RW_1 (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [rw-one-word-converse.md](../../results/rw/replay-windows/rw-one-word-converse.md). The note was not yet committed when it was read. The branch stood at commit 528de8b87d9b, and the SHA-256 of the text read begins c3b345797166. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6), in a separate job
reader: Anthropic Claude (claude-opus-5-6), a fresh job that wrote no part of the note and has not seen the other report
other vendor: no. Writer and reader are the same model, so they can share blind spots
claim: (1) ACA_0 proves equivalent: boldface Σ¹₁ determinacy for bit games, the same for games on numbers, "every real has a well-founded blueprint", "every real has a sharp"; the winning strategies are recursive in a blueprint for the parameter. (2) T_1 has the same arithmetical theorems as the union of ACA_0 + Ch(n). (3) PA proves RW_1 ↔ 1Con(T_1). (4) PA proves RW_1 ↔ ∀n 1Con(S_n), and T_1 and PA + {1Con(S_n)} have the same Π⁰₂ theorems. (5) If T_1 + RW_1 is consistent, both inclusions between the Π⁰₂ theorems of T_1, PA + RW_1 and T_1 + Σ¹₃ induction are proper.
verdict: holds with repairs named

The one repair that touches a proof is a missing clause in an induction formula (finding 1). No statement changes. I found no false lemma, no circular step and no quantifier error.

## Verdict for each part

| part | verdict |
|---|---|
| Theorem 1, (iii) to (i) and (ii), and the recursive strategies | holds as written, complete over ACA_0 |
| Theorem 1, (i) to (iv) | holds, assuming Theorem 3(c) of one-whole-word.md, which I did not referee again |
| Lemma 2 | holds as written; the direction from right to left has the same assumption |
| Theorem 3, from 1-consistency to RW_1 | holds after the repair in finding 1 |
| Theorem 3, from RW_1 to 1-consistency | holds; the formalization is a list of points, and each point can be carried out |
| Theorem 4 | holds, with the assumption on Theorem 3(c); finding 2 removes a second assumption |
| Corollary 5 | holds, with the same assumption for (b) and the second half of (c) |

## Checked

**Blueprints.** Equality and membership of names, and the truth of each formula, are decided by one question to h after the indices are listed in order. So the structure and its satisfaction relation are recursive in h and the order. The quantifier clause holds because a composition of Skolem terms is a Skolem term. The constant for b is allowed in terms, so names without indices are covered. ACA_0 suffices.

**Section 2, normal form.** In the listing of finite sequences each sequence comes after its proper initial segments, so |u_i| ≤ i, and membership of u_i in the tree is settled before round i. ACA_0 proves that a tree without a path is well-ordered by the Kleene–Brouwer order. It also supplies the Skolem functions for the normal form.

**Section 2, case B.** The sentence "B has a winning strategy in the game below c_0" is in h or its negation is, and then A has one, because the game is open for A and ZFC proves it determined. The answers of B are numerals, since the model has only true numbers. Along a path of the tree the list positions increase, so the rule applies at the later round each time, and the ordinals decrease. The sequence of ordinals is arithmetical in the satisfaction relation. Only the order with one point is used.

**Section 2, case A.** I tried these ways to break it.

- *An empty tree, or no node in the tree yet.* Then m = 0, all auxiliary ordinals are 0, and the bound is c_0, which is above 0. The argument works with the order that has only the top point.
- *Ordinals that were fixed earlier are renamed later.* The position q* gives different ordinals to an old node as more nodes appear. This does no harm. In the final structure each node keeps one indiscernible, and formula (1) is applied to each position separately.
- *Membership of the infinite play in the model.* It is not needed. Each finite position is in the model, the rank function is in the model, and its values along the play descend outside it.
- *A hidden use of stronger comprehension.* The order W is recursive in the play and the parameter. It is a well-order by the assumption made for contradiction. Blueprint condition (B3) is then applied to this one order. Nothing beyond arithmetical comprehension occurs.

Passing from games on numbers to bit games is right: against a legal opponent a winning strategy never makes the first illegal move.

**Lemma 2.** The theory U is finitely satisfiable because a chain of length n with a numeral n is exactly what the hypothesis leaves consistent. The index n runs over true numbers and the chain has nonstandard length, so a_(n+2) always exists. Fact 3 uses only that a model of ZFC either has a descending sequence for a linear order or maps the order onto one of its ordinals. In fact 4 I checked (B1), (B2) and (B3) for the derived blueprint. In (B3), m new points are put below the order, and every term of L[t] goes to its value in the larger structure. This preserves membership and equality. A well-order in the sense of the union C is one in the big model, by fact 3. Theorem 1 is used only from (iii) to (i), so there is no circle with the source note.

**Lemma 2 in PA.** Completeness gives a satisfaction relation for the big model. The smaller structure is arithmetical in it. Cut elimination and partial satisfaction relations give fact (F), for finitely many sentences with a bounded number of quantifiers, also when their number or length is nonstandard.

**Theorem 3, from RW_1.** I followed the list in section 4 against sections 3.1 to 3.4 of [replay-windows.md](../../results/rw/replay-windows/replay-windows.md) and section 4 of [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md). The note asks whether a formula of growing complexity is used along the run. It is not. Each position of the run is one element of the model. "Keeper still wins from here" is one primitive recursive predicate. The next position is found by a function arithmetical in the satisfaction relation. The internal inductions are: a largest element of a coded bounded set, a first disagreement of two coded words, a first failure of a coded set, and the totality of fixed primitive recursive functions. All are instances of bounded complexity. The choice "1 exactly if i is in the cut" is a choice between two elements of the model and needs only that the cut exists as a set. The theory T_1 is finitely axiomatized, so finitely many sentences are checked in the cut. The failing instance has its index below K, and the cut is closed under sums and products.

**Theorem 4.** In (a), a countable model of ZFC with true numbers and a satisfaction relation satisfies every theorem of S_n, and sharps pass down because orders that are well-founded in the model are well-founded. Part (b) uses only that a true Σ⁰₁ sentence is provable. Part (c) uses Lemma 2 in the direction that does not need the source note. For the second sentence, the number n comes from outside and one instance 1Con(S_n) suffices.

**Corollary 5.** "h is a well-founded blueprint for b" is Π¹₂, a bounded number quantifier does not change this after prenexing the finite chain, and so Ch(n) is Σ¹₃. In (b), the whole chain below a_n is recursive in a_n by one iteration, so it lies in the model generated from a_(n+1), and there it is still a chain. The model has true numbers, so it satisfies RW_1. Both uses of Gödel's theorem in (c) have the right hypothesis. I also checked the list in section 6 of what would remain if Theorem 3(c) of the source note failed. It is right.

**The outside text.** I opened pages 1 to 5 of Manthe, arXiv 2612.34547v1. The note reports it correctly: the base theory is ZFC without Power Set (section 2.1), the equivalence is stated for the games below ω² in the difference hierarchy (Theorem 3.1), determinacy from the sharp is sketched (section 3.2), and the lightface question is reported open.

## Not checked

- Theorem 3(c) of the source note and what it rests on: Silver's theorem, the theory of sharps in models of ZFC, and the standard facts of Π¹₁-CA_0. I read that proof but did not referee it. The repository lists it as checked by a second reader of the same model, assuming these outside facts.
- Textbook facts: Kleene's normal form and the Kleene–Brouwer order in ACA_0, completeness in ACA_0, cut elimination in PA, and conservativity of ACA_0 over PA. I know them as standard and opened no textbook.
- The remark in section 6 about RW_2. It quotes a draft that I did not read.
- There is no script for this note, and I made no computation.

## Findings

1. Place: section 4, "From 1-consistency to RW_1", the definition of H(j,k,G), and the third item of the list.
   Problem: H says that the history is bad, that Keeper's strategies win for their sides, and that the cuts follow the prescription. It does not say that Keeper's whole words were well chosen. A winning strategy for side A only says that some z makes the output have unboundedly many 1s. So a history that satisfies H as written may end with a live row with boundedly many 1s. Then the next cut of the prescription need not exist, and H(j,k,G) does not give H(j+1,k,G) by the argument stated.
   Repair: add the clause "every completed live row has unboundedly many 1s". When a new row is completed on side A, Keeper plays such a z, which exists because the strategy wins. The clause is arithmetical in the history, so the complexity does not change. The short text of Theorem 1(c) in the source note leaves the same clause out of its description of the formula; its part (a) has it in the prescription.

2. Place: section 5, Theorem 4(a).
   Problem: no error. The step quotes Theorem 3(b) of the source note, a long argument, where the present note already has what is needed.
   Repair (optional): let b be the join of the sharps and let h be a blueprint for b, by Theorem 1. The structure M(h,1) satisfies ZFC, has true numbers, contains b, and has a satisfaction relation. It is used in the same way in Corollary 5(b). Then only Theorem 3(c) of the source note is needed.

3. Place: "In short", third item.
   Problem: the open question in the source note has two parts. Corollary 5 shows that the induction cannot be dropped altogether, and that no choice of the run always gives a cut with Σ¹₃ induction. "In the negative" could be read as saying that no weaker induction suffices for Theorem 1(c). That is not shown, and section 6 says that PA + 1Con(T_1) already suffices for RW_1.
   Repair: say which of the two readings is meant.

4. Place: section 1, (B3).
   Problem: the structure is defined only for a nonempty order, and (B3) says "for every well-order".
   Repair: write "nonempty well-order".

## What the result depends on

- [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md), Theorems 1(c), 2 and 3: checked by a second reader, assuming the outside results named there.
- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 3.1 to 3.4: read as part of the claim on the scheme of all RW_d, which is checked by a second reader.
- [fewer-replay-points.md](../../results/rw/replay-windows/fewer-replay-points.md), Corollary 9: draft. Only the remark on RW_2 uses it.
