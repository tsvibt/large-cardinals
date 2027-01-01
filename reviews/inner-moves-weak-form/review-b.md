# Report b: Inner Moves with fixed letters allowed, the weak form is equivalent to I

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/laver/inner-moves/inner-moves-weak-form.md`. The file was not yet committed when read. It lay on top of commit 69f6259, and its SHA-256 begins 195b50d2b23c. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), in a separate instance that took no part in the writing. Reader b: computations, small cases and definitions first, then the whole argument
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: ZFC proves that the weak form W of Inner Moves (maps with f(x) >= x, the first letter of the block moved when covered, and the family of a letter given by the letters it strictly moves) is equivalent to I, hence to the consistency of the theory of chains. Also Propositions 1 and 2, Lemmas 1 to 5, Theorems 1 to 3 and the corollary
verdict: holds as written

The verdict assumes the parts of Inner Moves (IM) and of "One request at a time" (OR) that are listed at the end.

## Checked

I read the whole note, all of IM, and section 6 of OR. I did not open the other report on this note, or the reports on IM and OR.

**Definitions (section 1).**

* A witness for I is a witness for W: there the letters that a name moves are its whole domain, and b_i moves when covered. The size rule is the same.
* Pairs y -> y do not change the neighbor relation, because such a triple already has two equal letters. So K depends only on the strictly upward part of each map. The facts on D that the coding needs are therefore those of IM.
* The remark on orbits is right. A covered letter x between b_i and c = f(b_i) has f(x) > c > x, and the same holds further along the orbit.

**Proposition 1.** Added letters: at most d q^d from rejected words, one record, three more letters. This is within rule 3, as (n+1)q^2 >= 4. The name for block i enters at stage i+2, which needs i+1 <= n-2, and that holds. Letters of an earlier word are at most its first letter, so the records stay the largest letters. Tested by script, see below.

**Lemma 1.** The tree and its rank function lie in the collapse extension of L_rho. That is a model with a well-order of the tree, so no choice is missing. The outer universe is used only to say that a tree with a rank function has no branch.

**Section 3.**

* Fact 2 uses one map that covers b_i and moves it. Facts 1, 3, 4, 5 use no other map. Fact 6 is used nowhere; I looked for it in each item of Lemmas 2, 3 and 5 and in section 4.
* Lemma 2: the witness v' = beta_i at level f(beta_i) is legal because f(beta_i) > beta_i, and (1) may be used for all x below beta_i because the map is the identity on all of them. It works for every i, so also for N_k itself.
* Lemma 3: Separation and Collection follow from Lemma 2 and fact 5 with u = v' < beta_i. Infinity needs i >= 1, as stated.
* Lemma 4: the index u may itself be fixed, and nothing in the proof needs it to move. The range 0 <= i < k-1 covers every use (i <= t = k-3).
* Lemma 5: (a) is correct, including that e maps kappa_i onto L_(kappa_i), so small parameters have small, hence fixed, indices. In (b), L_(f(eta)) lies in L_(kappa_(i+1)), which is what the appeal to (a) needs. In (c) the descent starts at i = t, where nothing has to be lifted. The hull contains the transitive set L_(kappa_i), so the collapse does not move y.

**Section 4.**

* The moved parts s_b and the set of moved members are definable from D, so the order is a set of N. The density of Delta_x needs no information about fixed letters.
* The Claim is the delicate step. The filter may contain members that fix a letter which g moves. The proof never says otherwise: it takes b in the filter below an element of each Delta_x, and then a full extension r of f_b. This r lies below b, so it cannot move a letter that no condition below b moves. Since r covers that letter, it fixes it. Tested by script.
* The step from L_eta to L_lambda uses g(eta) >= eta only. Collection in L_lambda is needed for formulas in the sense of N, and this is available because lambda is inaccessible in M.
* Index count: a < beta_(i+3) <= beta_(m+3) < beta_k, and kappa_1, ..., kappa_(m+1) are cardinals of L_rho with rho = kappa_(m+2). So the chain has length m.

**Theorem 2.**

* Each object said to be fixed is definable in L_delta from fixed parameters: the cofinal map c, the set C and the ordinal in step 5. They are elements of L_delta because delta is a cardinal above nu, so delta >= nu^+. The case delta = nu^+ is fine.
* Step 5: if kappa is not in C, the next element of C above sup(C below kappa) is a fixed ordinal in [kappa, nu), against the choice of nu. This is correct, also when C below kappa is empty or {0}.
* The transfer along j needs only that L_nu recognizes the relation, which holds as nu is a limit cardinal. I checked Proposition 2 of IM again for the inaccessible nu.
* The corollary applies the theorem inside an arbitrary model, where nothing in it needs standard natural numbers.

**Theorem 3 and Proposition 2.** The circle closes, and no step uses W or I beyond what was proved before it. In Proposition 2 only single maps and requests are used, as claimed, and L_(kappa_t) has m+1 inaccessible cardinals.

**Computations.** The note has no script. I wrote my own checker of the rules of W from the definitions (standard library Python, not kept in the repository, under a minute).

| test | cases | result |
|---|---|---|
| Proposition 1, with blocks of 5 or 6 letters in place of infinite blocks: (n,d) = (3,2), (4,2), (5,2), (3,3), random F | 612 | all rules hold without the demand on b_i, size rule included; with the demand every case fails in the block rule, as it should. Erasing all fixed pairs never changed K |
| the example of IM, section 1 | 1 | accepted as I and as W |
| the same example with fixed letters 5 and 6 added to some members | 1 | accepted as W, rejected as I |
| the same example with the record b_0 fixed | 1 | rejected |
| the Claim of section 4 on random finite families: three letters at a time, a generic filter for the order on moved parts | 72000 | no failure; in 2093 filters some member fixes a letter that g moves |

The first row replaces infinite blocks by finite ones. The proof of Proposition 1 goes through in the same way for such blocks. No test touches Theorems 1 to 3.

## Not checked

* The coding in OR, section 6.2, was read for what it needs from D. It was not proved again from nothing.
* Standard facts were taken on trust: condensation, forcing over models of ZF without Power Set with Collection, the constructible universe inside such models, and homogeneity of the collapse. No literature was looked up. The note cites none.
* Theorems 4 and 5 of IM, used for the consequences after Theorem 3, were read but not checked line by line.

## Findings

No gap in the mathematics. Three remarks. None is needed for the verdict.

1. Place: "Depends on", and section 7, item 2.
   Problem: the note calls IM a draft. The header of IM now says "checked by a second reader" for its present text, under named assumptions.
   Repair: copy the current status of IM. The equivalence then rests on those assumptions.
2. Place: section 4, after the definition of g.
   Problem: a reader may expect g to extend every map f_b with b in the filter. It extends only the moved parts. A member that fixes x can lie in the same filter as one that moves x.
   Repair: one sentence that says so, and that the Claim is therefore about some r and not about all members.
3. Place: IM, section 8 ("Fixed letters allowed") and section 9, item 2.
   Problem: these passages say that the lower bound for the weak form is unknown. If this note is accepted, they are out of date.
   Repair: a pointer from IM to this note.

## What the result depends on

* `results/laver/inner-moves/README.md`: the coding in sections 5.1 to 5.3, Lemma 1 with its remark, the first half of Lemma 2, Proposition 2 and Theorem 3; for the consequences also Theorems 4 and 5. Status there: checked by a second reader, under the assumptions its header names.
* `results/supercompact/one-request-deletion/README.md`: section 6.2 and facts 1 to 5 of section 6.3. Status: checked by a second reader, as IM and the note report it.
