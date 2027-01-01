# Report: Two Ramsey lengths, a countable statement for weakly compact cardinals, and its exact strength (reader b)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/weakly-compact/ramsey-lengths/README.md). The note was not yet committed when I read it. The repository was at commit 194511bebf6a, and the SHA-256 of the file begins 45de02ec5150. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that took no part in the writing and had not seen the other report
other vendor: no. Writer and reader are the same model, so they can share blind spots
claim: for every m >= 1, ZFC proves that RL_m (m+1 Ramsey lengths, one of them the whole order, in one greedily closed countable order) is equivalent to Con(W_m) and to Con(M_m). So RL_1 is equivalent to the consistency of ZFC with an n-Mahlo cardinal for each standard n. Also Con(T_m) implies RL_m, RL_m implies Con(T_(m-1)), and ZFC proves neither converse if T_m is consistent. RL_m for all m is equivalent to the consistency of the union of the T_m
verdict: holds with repairs named

No gap was found in the proofs of Theorem 1, Theorem 2 and Corollary 3. Finding 1 corrects one clause of a definition on which section 5 rests. Finding 2 concerns a remark outside the theorems. Findings 3 to 5 are small.

## Checked

I read everything. The computations, small cases and definitions got the most time.

**Definitions and small cases.**

* One length: with L = ω the kernels exist because ω^d is well-ordered, and Ramsey's theorem gives f. No proper segment of ω is a Ramsey length, since a Ramsey length has no last point.
* Finite orders with at least three points: the identity is the only increasing map (confirmed by machine for 3 to 6 points), and some coloring is not constant. With two points nothing is asked. So the bound "at least three" is needed and is enough.
* ω+ω: the argument is right, and the coloring is a test, because the limit point is a parameter.
* W_m asks for m-1 *uncountable* weakly compact cardinals, and ω is one more Ramsey length. So the count "m proper segments" is the same in sections 6 and 7.

**Section 4.**

* Steps (i) to (iv) of the note on greedy kernels use only that the family is greedily closed. The relation H and the jumps are not used there.
* Lemma 1 holds, also for a = 0, for partial g, and for several arguments.
* Lemma 2 holds: the bound t exists by regularity, limits cost nothing, and after t the next point can change sides only once. It also holds for the color "down".
* Lemma 3 holds. Every point below s(ω_L) is below some u(s(n)).
* Lemma 4 holds. The pairing may have p(0,b) = b at limits, so a point and its remainder s' can be equal. I looked for a recursion that would go round in a circle for this reason and found none: dec and upd recurse on the place, truth recurses on the formula code, and p(τ,n') > n' because τ > 0.
* Joining, which the note gives in outline, can be carried out. Truth of n depends only on the entries whose numbers occur in n, by induction on n. These numbers are below n. Removing the first k entries commutes with upd at places from k on. The joined sequence stays below a closed point by induction on k.
* Lemma 5 holds. In (+) the indices j(x), x < a, have one common bound in I, so one s(δ) serves for all x at once. In item 4 the sequence i_n stays in I*, and (+) is used with a = ω_L, which lies in I. In item 2 the indices of the sets {y : G_i(y) = x'} are a function of x' in the set of tests.

**Section 5.** Apart from Finding 1, every quantifier of the recursion is bounded by its index. The equality of extensions in the clause for A is bounded too, because E(x,β) implies x < β. Lemma 6 holds: p' is an isomorphism of well-behaved orders, so its value at each pair is the least point above the earlier values. Lemma 7 holds: X contains the points below δ' and z. The collapse g is the identity below δ', its length is below h by regularity of L_(<h), and the transferred structure is an initial piece of the true one. (5.1), (5.2), Lemma 8 and (5.3) hold. In (5.3) the domain of o is an initial segment, which the text uses without saying it. It follows at once by taking the least argument without a value and then the least later argument with one.

**Section 6.**

* Rec_d: a code of a tuple lies above the codes of its entries. So the part of the image of K' below γ is already in the part computed up to a closed c > γ.
* (6.1) needs f(ξ) >= δ as well as ξ >= s(δ), and this can be had.
* The claim that b^ belongs to the constructible part: Lemma 7 puts the codes of the pieces of b^ below h, so the displayed sentence is true in the structure on I. The listing π stops before L does, by regularity of L. The map from I is the identity, and item 3 of Lemma 5 puts h itself into L_(<θ). Then the sentence at δ = h gives the code. I found no circular step.

**Section 7.** The model may have nonstandard natural numbers. This does no harm: d and the arities are standard, and the Ramsey theorem for ω is applied inside the model.

**Section 8, from W_m to M_m.** The induction on n is outside the theory, over a statement about all closed unbounded classes. The set D is an element of M*, so D' is a class. The induction hypothesis is used for D', and elementarity carries the n-Mahlo cardinal up. The point k is regular, a strong limit and in C*.

**Section 8, from M_m to W_m.** Each duty is one first-order sentence, so it passes from V_κ to an elementary V_κ'. In the thinning step Z is an element of V_κ', because κ' is inaccessible. The point κ' is a witness in V_κ, so V_κ' has one. Any x < y < z in the new set have P_i(q,x,y) and P_i(q,x,z) both equal to P_i(q,x,κ'). One Mahlo degree is used for each thinning duty, and a finite part has a standard number of them. The weakly compact cardinals stay below all the κ' used. In the final model a coloring with a parameter q is homogeneous only from the rank of q on, and the text allows for this.

**Corollary 3.** The uses of Gödel's second theorem are right. They need Con(M_m), which follows from Con(T_m), and they need the equivalence of RL_m with Con(M_m), not only one direction.

**Computation.** The note has no script. I wrote a small one, which ran in under a second and is not in the repository. It checked:

* the pairing function on all pairs below 40, with its bounds on components, and upd and dec on 20000 random codes;
* shifting and joining of formula codes against direct evaluation, on 1500 random pairs of formulas over three-point structures;
* the recursion for A and E on the first 6000 finite points, with every code counted as a possible formula;
* that the greedy kernel computes "there is no y" for all 512 relations on three points;
* the step of Lemma 2 at a next point, for all 400 up or down sequences of four subsets of a three-point set.

These finite checks test the coding, not the theorems. The third check led to Finding 1.

**Sources.** In the HTML version of arXiv 2008.07706, through an automated summary, Theorem 2.4.12 is as the note describes it: GBC with "Ord is weakly compact" and ZFC + Λ prove the same sentences about sets. There weak compactness of Ord is the tree property. Of arXiv 1610.02729 I saw only the abstract. The repository's literature page does list finite statements with the announced strength Con(MAH).

## Not checked

* The proofs of steps (i) to (iv) were read in the other note, not checked as a separate report.
* Friedman's announcements and the paper of Enayat from 2004 were not opened.
* The claim that no earlier statement is known for m >= 2 was not searched.
* Textbook facts taken on trust: completeness, compactness, Gödel's second theorem, and that a weakly compact cardinal defined by the partition property is inaccessible.

## Findings

1. Place: section 5, the paragraph after the recursion, "a quantifier 'there is x_v' in Sat ranges over z < γ".
   Problem: it must range over the z < γ that lie in A. Taken literally, Sat is not truth in the structure M_γ. The formula "there is x with not x = x" then comes out true as soon as some z < γ is outside A, because atoms with a value outside A count as false. The small computation shows this at γ = 5. Then (5.1) does not follow as stated, since it needs Sat to be truth.
   Repair: write "over z < γ with A(z)". This is a call to a smaller index, so the recursion stays guarded, the quantifier stays bounded, and Lemma 6 is unaffected. The first bullet of the recursion already says what is meant.
2. Place: section 10, "The greedy rule": the recursions Rec_d "add nothing in consistency strength".
   Problem: this is not proved in the note. Theorem 2 is about W_m, which contains Rec_d. The proof from W_m to M_m uses guarded recursion, for instance for the truth of coded formulas in Lemma 5. So the note does not show that GBC + Ram with m-1 weakly compact cardinals, without Rec_d, already gives Con(M_m).
   Repair: mark the sentence as a remark that rests on Enayat's theorem, or cut it. With that theorem it follows. Let b be as in section 6, for a class tree of height Ord coded on the ordinals, with r_y the set of predecessors of y. Lemma 2 needs no recursion, and it makes b a branch. So Ram gives the tree property. Apply the theorem to the sentence "there are fewer than m-1 weakly compact cardinals". Then ZFC + Λ + "at least m-1 weakly compact cardinals" is consistent. For large n the scheme gives an n-Mahlo κ whose V_κ satisfies "at least m-1 weakly compact cardinals". These cardinals lie below κ and are weakly compact, so each axiom of M_m follows.
3. Place: header, "No published theorem is used in the proofs", and section 9, part 2.
   Problem: the model on V_(κ_m) needs κ_m to be inaccessible, while section 3 defines weakly compact by the partition property only. Section 8 uses the same fact when it says the cardinals lie below κ and stay weakly compact, but there only for κ, which is inaccessible by definition.
   Repair: name the classical fact, or note that Lemma 1 (c) and the corollary of Lemma 2, read for the ordinal κ_m with all relations on it, prove it.
4. Place: "In short", "They are not as strong as one weakly compact cardinal" and "one lies strictly between m-1 and m of them".
   Problem: this is true only if T_m is consistent, as Corollary 3 says. If T_m is inconsistent there is no strict inequality to claim.
   Repair: add "if the larger theory is consistent".
5. Place: section 11, item 2, the list of places where regularity of the whole order is used.
   Problem: the list is not complete. Lemma 4 uses regularity of L to define p on all pairs, and (5.3) uses it for the whole order.
   Repair: add these two places. This matters to a reader who wants to attack that open question.

## What the result depends on

* Steps (i) to (iv) of section 4 of [greedy kernels on a countable order](../../results/vopenka/greedy-kernels/README.md): checked by a second reader, of the same model as the writer.
* No other result of this repository.
