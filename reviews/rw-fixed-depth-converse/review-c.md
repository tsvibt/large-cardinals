# Report: The exact strength of Replay Windows at each fixed depth, and of the single statement (reader c, on the repaired text)

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/rw/replay-windows/rw-fixed-depth-converse.md](../../results/rw/replay-windows/rw-fixed-depth-converse.md) at commit 09e4d7caf5fa (SHA-256 of the file begins a4e419c44f2a). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6); the repairs are by another instance of the same model
reader: Anthropic Claude (claude-opus-5-6), a separate instance that wrote no part of the note, of the repairs or of the earlier reports
other vendor: no. The reader is the same model as the writer, the reviser and the two earlier readers, so this is not an independent reading.
claim: For each fixed m ≥ 1, PA proves that RW_{2m−1}, RW_{2m} and 1Con(D_m) are equivalent, and D_{m+1} proves RW_{2m}. PA proves that RW is equivalent to 1Con(Z₂ + PD). ZFC with the operation M_{2m−2}^# on all reals proves RW_{2m}. Theorem 7: if ZFC proves (Strat) and (Corr), PA proves that 1-consistency of all S^m_k gives RW_{2m}; if (Up) holds, PA proves the converse direction.
verdict: holds as written

I read the whole present text and formed this verdict before I opened reports a and b.

| part | verdict |
|---|---|
| Lemmas 1 and 3 | holds as written |
| Theorem 2 | holds as written |
| Corollary on strict increase | holds as written; (b) assumes that D_{m+1} is consistent, as stated |
| Theorem 4, with the new item on the numeral | holds as written |
| Corollary 5 | holds as written; (b) and (c) assume that Z₂ + PD is consistent, as stated |
| Corollary 6 | holds as written, assuming the published Corollary 2.2 of Müller, Schindler and Woodin |
| Theorem 7 | holds as written **as a conditional statement**. It does not say that (Strat), (Corr) or (Up) is true |

The remarks in section 6 ("About (Corr)", "About (Strat)", "Where (Up) breaks") are discussion. They get no verdict, except where a finding below names them.

## Checked

**The repaired passages first.**

- *The numeral in 4.6.* The formula η_j has one free variable, and its depth grows by a fixed amount with each step. Under the clauses, Sat(η_{j+1}, v) says that v is u + 1 for some u in I with Sat(η_j, u). So Sat(η_j, v) holds exactly when v = j. The statement "for all v in I" is arithmetical in Sat, so the induction on j ≤ e is arithmetical. The number e is a true natural number, and the proof π and the bound D are chosen after e and before the model. So d is fixed before K and N are. No circle arises. What is left, ∃b D₀(v,b), is one fixed formula.
- *The two tables in 4.6.* P(x,y,·) uses the first t bits of x and y at time t. The other table has x and y as assigned sets. Along a fixed tuple of words in S both become constant with the true value of the same literal. So they have the same Inf along every tuple, and the extensionality of V₀ in 4.3 is enough.
- *Theorem 7(a).* See below. All three hypotheses are now named, and (a) uses only two of them.
- *The blueprint at m = 1.* The iterated quantifier "for almost all ξ₁, for almost all ξ₂, …" is definable over M_0^#(x). Normality of the measure gives indiscernibility (B2), and countable linear iterates are well-founded, which gives (B3). So (Strat) at m = 1 follows from the last paragraph of Theorem 1 of the source note.

**Theorem 2, upper half.** I went through one round of the contest for both sides and both parities. Keeper's next word is always an existential witness, after negation if the side is B. A Challenger word keeps the residual condition, since that condition is universal. Every recorded prefix has its residual condition on record, so a resumed play starts well. A Keeper move keeps a position bad because a success at one N after the move would be a success before it. The step for Challenger needs only weak König's lemma for a tree arithmetical in the history. A quiet row of round j is tested only after t_j. With a numeral k the third step is used k times, and no induction on H_d is hidden.

**Theorem 2, lower half.** I tried to find a formula whose complexity grows with the run and found none. ACA₀ in (I,S) comes from tables that ignore the whole words, before Lemma 1 is used inside the structure. Only a finite list of sentences has to be true there, so fact (F) is enough.

**Lemma 3 and strict increase.** A's answer is written before B's witness, so a wrong answer 0 can be punished. H_{2m} is one existential set quantifier in front of a Π¹_{2m} formula, so it is Σ¹_{2m+1}. That is the class for which D_{m+1} has comprehension, and so induction on j with k and G as parameters. In (b) the index 2(m+1) − 1 = 2m + 1 is right.

**Theorem 4, lower half.**

- *Mirror lemma.* I looked for a counterexample with starts of opposite sides whose prefixes come from unrelated plays. At each index exactly one of the two starts has a Challenger word, and (Fair 2) lets it copy the word that the other start has on record. The lemma is used only for that. Keeper may answer differently at different visits, and this does no harm: one recorded continuation is enough.
- *(V1) and (V2).* On the side where the word is Keeper's, one word with the right value is enough. On the other side every word of S occurs. Each gives one direction of each equivalence.
- *4.5.* A word whose first 1 lies above I is read as the number 0 at all times in I, and as a member of S it has no 1. The two readings agree. At most two words are spent per connective. The bound leaves d − i′ ≥ 2δ for the part. Independence of i is one arithmetical induction on δ for all i and s at once.
- *Axioms.* The formula χ is included in the bound D. Comprehension follows from determinacy for χ, and the play bits are in the right order: n ∈ y is B's bit n + 1, and n + 1 ∈ x is A's bit n + 2.

**Theorem 4, upper half.** For a numeral k the payoff with k words is an instance of the scheme, so Lemma 1 is not used.

**Theorem 7(a), hypothesis by hypothesis.** Inside a model of ZFC the proof uses these facts.

1. *(Corr) at a_j*, for each Σ¹_i with i ≤ n + 1, downwards and upwards. Only parameters in P(a_j) occur. (Corr) also supplies that P(a_j) is a model of ZFC that contains a_j.
2. *(Strat) for the pair (a_{j+1}, a_{j+2})*. The parameter r is recursive in a_{j+1}. The word "arithmetical" is meant in the model and may hide a formula of nonstandard length. P(a_{j+2}) is a ZFC model with the numbers of that model, so the strategy is in C_{j+2}.
3. *Each real of P(a_j) is recursive in a_{j+1}.* This is not an extra hypothesis. It is part of the definition of Sh_m: the real is the theory of a structure that is sound and projects to ω, so each of its elements is definable in it.

Uniqueness of the mouse is not used. Nor is iterability inside C. I found no other hypothesis. Both (Strat) and (Corr) are assumed to be *theorems of ZFC*, so they hold in every model, also one with nonstandard numbers, and PA knows that they are provable. The chain of nonstandard length exists by compactness, because S^m_k speaks of a chain of k steps for each numeral k.

**Theorem 7(b).** The second clause of (Up), that PA proves the first for all k, is what lets PA quantify over k. It is stated.

**Outside text.** I opened the [HTML copy of arXiv 1902.05890](https://ar5iv.labs.arxiv.org/html/1902.05890) through a reading tool that gives short quotations and paraphrases: Definitions 1.15 and 1.16, Lemmas 1.17 to 1.19 with the remarks on their proofs, Theorem 2.1 and Corollary 2.2. By that account Lemma 1.18 is stated for one ω₁-iterable premouse, without a hypothesis on all reals. Its proof is one sentence, which refers to the proof of Lemma 1.17. That proof uses uniformization at even n, and Lemma 1.17 does assume mice for all reals. So the note reports the situation correctly, and it is right to keep (Corr) as a hypothesis. The bound for Π¹_{n+1}-iterability is stated without a restriction on the parity of n.

## The gaps named in reports a and b

| finding | closed? |
|---|---|
| b1: (Corr) taken from a lemma whose proof may need mice for all reals | yes. (Corr) is a hypothesis of (a), in the theorem, in the header and in the list of section 7 |
| b2: wrong reason for the gap in (Strat) | yes. The new text names the missing strategy |
| a1: the numeral | yes |
| a2, b5: hypothesis of strict increase | yes |
| a3: credits | yes. They agree with the paper as I saw it |
| a4, b4: from the theory of the mouse to a blueprint | yes |
| a5: two different tables | yes |
| b3: parity, and the weaker iterability | yes |
| b6: Lemma 1 in the upper half of Theorem 4 | yes |

## Not checked

- The proofs in the outside text, and its exact wording beyond short quotations.
- The standard facts listed in the source note: the completeness theorem and fact (F) in ACA₀, conservativity of ACA₀ over PA for arithmetical sentences, universal formulas, finite axiomatization.
- A formal proof of the cut argument with d as a variable. I read sections 1, 2 and 3.1 to 3.4 of replay-windows.md for this. Only the induction over the tail in 3.4 needs a fixed d, and section 4 does not use it.
- Whether (Strat), (Corr) for m ≥ 2, or (Up) for m ≥ 2 is true. Whether the results are new.
- I made no computation.

## Findings

None touches a theorem or a step of a proof.

1. Place: section 6, "About (Corr)", the clause "κ is measurable in M_n^#(x)".
   Problem: κ is the critical point of the top extender. That extender is a predicate of the structure and not an element, so κ need not be measurable *in* it. For n = 0 the structure is a level of L[x], where nothing is measurable.
   Repair: say that κ is inaccessible in M_n^#(x), because it is the critical point of the top extender. This is what is used: P(x) is then a model of ZFC. Written into the note, in its section 10. The remark is not part of Theorem 7.
2. Place: header, "Depends on".
   Problem: the ACA₀ part of Theorem 2 uses section 4 of one-whole-word.md, and the remark on (Strat) at m = 1 uses Theorem 1 of the source note. Neither is listed.
   Repair: named in section 10 of the note.
3. Place: 4.6, first item.
   Problem: "fixed formulas without set quantifiers" leaves out the universal quantifier over sets in front of the induction axiom.
   Repair: none needed. "Under every assignment" covers it.

## What the result depends on

- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 1, 2 and 3.1 to 3.4. Its header calls them draft, apart from the claim on equation (3), which is checked by a second reader and whose proof goes through these sections. I read them here for what the note uses, and found no gap.
- [rw-one-word-converse.md](../../results/rw/replay-windows/rw-one-word-converse.md), section 4, fact (F), and Theorem 1 for one remark: checked by a second reader, the same model.
- [fewer-replay-points.md](../../results/rw/replay-windows/fewer-replay-points.md), equation (1) and the normal form lemma: read here, and they hold.
- [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md), section 4, the paragraph on arithmetical comprehension: read here, and it holds at every depth.
- Published: Müller, Schindler and Woodin, Corollary 2.2, for Corollary 6.
- Unproved here: (Strat), (Corr) for m ≥ 2 and (Up) for m ≥ 2, for Theorem 7.
