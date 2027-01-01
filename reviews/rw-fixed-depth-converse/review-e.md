# Report: the run in ACA₀ with the depth as a variable, in the converse for the single statement

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/rw/replay-windows/rw-fixed-depth-converse.md](../../results/rw/replay-windows/rw-fixed-depth-converse.md) at commit f3f83c37e7f5. Not peer reviewed. This is an adversarial reading, in limited time, of one named part.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that took no part in the note
other vendor: no. The reader is the same model as the writer and as the earlier readers, so they may share blind spots
claim: Only this part of claim (2): the argument of sections 4.1 to 4.6, from RW to the 1-consistency of second-order arithmetic with projective determinacy, can be carried out in ACA₀ + RW as one proof in which the depth d is a number variable, and so the implication is provable in PA.
verdict: holds as written

**I could not break it.** I wrote out which sets exist, which formula each induction uses, and where d enters. I looked for a step that needs a truth definition for formulas of growing complexity, an induction outside the arithmetical formulas, or a choice of a metatheoretic bound that depends on d. I found none. The reason is that all set quantifiers of the formulas in the proof π range over one countable coded family. After one fixed arithmetical comprehension, every later induction is about one set.

[Report d](review-d.md) named this part as the place to look first. I had that report and the summary open from the start, so this is not a blind reading.

## Checked

**1. Order of the choices, and one bound for all d.**

- We argue in ACA₀ + RW. The number e and the proof π are given, then D is computed from them, then d = 2D. All are numbers of the theory itself. None is a number of the metatheory.
- The theory U has the constants K and N. Its axioms are the true Π⁰_r sentences, R(d,K,N) with a numeral for d, N > K, and K > n for each n. The bound r is fixed in the metatheory. It has to be independent of d, and it is. The facts used are of the form "for all d, N, strategies and so on", with R as one formula in three variables. Only the numerals grow.
- A finite part of U is true in the natural numbers, by RW_d, for some value of K. RW gives RW_d in PA for a variable d: use RW at max(k,d), play the extra words as dummies, and stop after k rounds. So U is consistent by fact (F), whose partial satisfaction relation has a fixed complexity and allows large numerals. The completeness theorem gives a countable model 𝒩 with its satisfaction relation as a set.

**2. The sets.** Each line is one comprehension by an arithmetical formula with d, e and π as number parameters, or one recursion along a function that is already a set.

| set | how it is obtained |
|---|---|
| E, the satisfaction relation of 𝒩 | completeness |
| ρ, the run, as a sequence of positions of 𝒩 | recursion on moves. The step function is arithmetical in E, so it is a set first. Keeper follows one element of 𝒩. Challenger follows a list of obligations (start, index of the word, word of 𝒩). The number of moves in a round is bounded in terms of d, but the recursion is on moves, so the bound does not matter |
| I | some cut of ρ lies above the element |
| the coded family 𝒮 | indexed by the N-bit words of 𝒩, each restricted to I |
| the relation "the row of table P along the tuple u is unbounded on I" | two number quantifiers over I. The tuple u is one element of 𝒩 that codes up to d + 2 words |
| V, as a relation between i and the index of Q | "some start that carries Q has side A". Here i is a number variable |
| Sat, as a relation between φ and s | V for the table Q with indices φ, s, i |

The number of jumps over E is fixed. It does not depend on d, because i, φ and the tuples are arguments of these relations. They are not indices of a list of definitions. This is the place where a use of ω many jumps could have been hidden, and it is not there.

**3. The inductions.** Once the sets above exist, each induction is for a formula arithmetical in them.

| induction | on | statement |
|---|---|---|
| the run stays in positions won for Keeper | moves | one formula over E and ρ. The number of completed rounds is a natural number, so it is below K |
| elements of 𝒩 listed in a finite sequence have one code in 𝒩 | length of the sequence | "for every sequence of this length there is a code" |
| mirror lemma (4.2) | l from i to d | "there are two recorded plays, one at each start, that extend the given prefixes and have equal words from i + 1 to l" |
| limits of the choices (4.5) | number of words read | "there is a time in I after which the formula and the assignment reached do not change". It uses that I has no last element |
| the calculation inside 𝒩 agrees with the syntax outside | number of words read | the subformulas of φ have ordinary codes, so their relations are true bounded facts and hold in 𝒩 |
| V_i(φ,s) is the same for all admissible i | δ | "for all φ of depth at most δ, all s, and all i, i′ with room for 2δ words". All of these are number quantifiers |
| exactly one of φ and its dual is satisfied | δ | the same form |
| the formula for the numeral (4.6) | j ≤ e | Sat(η_j, v) if and only if v = j, for all v in I |
| soundness along π | lines of π | "every assignment satisfies the line" |

None of them has a set quantifier. The family 𝒮 is countable, so "for all sets in 𝒮" is a quantifier over indices.

**4. Uniformity in d, step by step.**

- *The mirror hypothesis* quantifies over d − i sets at once. For variable d this is a quantifier over codes of tuples, so it is one formula. I also checked that (V1) and (V2) use the mirror lemma only for one pair of starts at a time. No sequence of chosen starts is needed.
- *Existence of the truth tables.* The note needs the code of the table for φ, s and i to lie in 𝒮, for variable φ. One true sentence of fixed complexity suffices: "for all φ, s, i, d, N there is an N-bit word whose bits are the results of this evaluation". It is among the sentences that 𝒩 satisfies. No scheme with one instance for each φ is used.
- *Restriction to I.* At a length n in I the evaluation reads only the first n bits of each word, and bits of the sets in s at positions that lie in I. So the choice of representatives outside I does not matter. If the first 1 of a word lies beyond I, the word is read as 0 at all times in I. This is also its value as a member of 𝒮.
- *Addresses.* The product (d + 2)n is in I, because d is below K and I is closed under exponentiation. The proof of that closure does not mention d: it runs one strategy of 𝒩 on all i below 2^c and uses the largest element of one coded set.
- *Strategies.* A bit strategy is one element of 𝒩, and its restriction is a member of 𝒮. So (4.4) applies to one strategy that works for every opponent in 𝒮. No choice over opponents is made.

**5. The axioms.** I went through determinacy and comprehension with φ as a code. In both, the finished axiom is a formula in π. Its winning conditions, its dual parts and χ are covered by D. The case distinction "φ(n) holds or not" in the comprehension game is about the set Sat, so it is an ordinary one. Since B's first 1 at place n comes before A's bit for n + 1, both candidate words of A lead to the same announcement. The set that is produced comes from one strategy by bounded comprehension in 𝒩.

**6. The end, and conservativity.** The contradiction is between Sat for one sentence and a bounded fact in 𝒩. So fact (F) is not needed for (I, 𝒮). This matters, because the axioms used from Z₂ + PD have no bound on their set quantifiers. The result is one proof in ACA₀ + RW of the single arithmetical sentence 1Con(Z₂ + PD). The variable d is quantified inside it. RW is also one arithmetical sentence. Conservativity is therefore applied once, to the implication from RW to this sentence. It is not applied to a family indexed by d.

**7. The other direction, for the variable depth only.** With d = k the formula H_k and the number of cases grow with k. Nothing is claimed about all k inside Z₂ + PD. The map from k to the proof is a primitive recursive construction, and PA proves that its values are proofs. Each of them is used through 1-consistency, for one Σ⁰₁ sentence. I see no induction on a formula of variable complexity here.

## Not checked

- Everything in the note outside this part: Theorem 2 as a statement about D_m, Lemmas 1 and 3, the strict increase, Corollaries 5 and 6, and Theorem 7.
- In the direction from 1-consistency to RW: the compactness step and the invariant were read only for the point in item 7.
- Fact (F), the completeness theorem in ACA₀, partial cut elimination, and conservativity of ACA₀ over PA. I took them as known facts.
- The explicit board and the exponentiation argument in [replay-windows.md](../../results/rw/replay-windows/replay-windows.md) were read for existence of sets and for uniformity in d. Their combinatorics were not rechecked case by case.
- No formal proof was written, and no computation was run. What is above is a list of sets and induction formulas, not a derivation.
- I have no step that I suspect and could not settle.

## Findings

No gap and no needed repair. Two remarks on wording:

1. Place: section 4.6, "The logical rules preserve satisfaction".
   Problem: the quantifier rules use that replacing a variable by another variable in φ has the same effect as changing the assignment, and that Sat depends only on the free variables. The note does not say so.
   Repair: none needed. In the relational language only variables are substituted. Both facts follow from the clauses, by the same induction on δ as in section 4.5. The depth does not change.
2. Place: section 4.1, "The required facts about finite games are uniform in d".
   Problem: the same has to be said about the evaluation of the truth tables, which is uniform in φ, s and i.
   Repair: none needed. Section 4.5 says that it is one bounded computation from these data. One could add that the sentence that the tables exist is among the true sentences put into U.

## What the result depends on

- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), section 1 and sections 3.1 to 3.4: draft by its header, apart from two claims, as report d says.
- [rw-one-word-converse.md](../../results/rw/replay-windows/rw-one-word-converse.md), section 3 for fact (F) and section 4 for the model: checked by a second reader, the same model, as report d says.
