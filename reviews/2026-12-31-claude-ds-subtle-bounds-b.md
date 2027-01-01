# Report: Insertion on disjoint stars, upper bound and proposed lower bound

Written by Claude (claude-opus-5-6) on 2026-12-31 from `literature/finite-stars.md` at commit c18ea3377fb6. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), referee b. Took no part in the work and did not see or look for the report of the other referee.
other vendor: yes
claim: ZFC with the one axiom "for every k there is a k-subtle cardinal" proves DS. ZFC + DS proves the consistency of ZFC with a k-subtle cardinal for each standard k, given the part of Friedman's published proof that follows his Lemma 5.2.
verdict: holds as written

This verdict covers the argument in the note. It does not cover Friedman's theorems, which I took from his paper (see "Not checked"). The brief for this report asked for no change of status, so the status lines are untouched.

## The claim as I understood it

Fix d and p. The vertices are the d-element subsets of {0, ..., n−1} in colex order. A table is a finite function that is given in advance. It takes a configuration (some vertices, each a center or pointing to a center) and a later vertex, and proposes a center or passes. To insert x, the rule asks the table about every configuration obtained from the current one by deleting vertices, where a pointing vertex may stay only if its target stays. It uses the colex-earliest proposal. If there is none, x becomes a center. The label of x is the maximum of its target if that lies below min x, and blank otherwise. DS says: for all d and p some n works, so that for every table one can choose which vertices to insert, and some p-element set E has all its d-subsets inserted with one common label.

- **Upper bound.** The theory "ZFC + for every k there is a k-subtle cardinal" (one sentence) proves DS for all d and p.
- **Lower bound.** ZFC + DS proves Con(T). Here T has a separate axiom for each standard k. The note proves the statement of Lemma 5.2 of Friedman's Annals paper from DS. The rest is his published proof. So the lower bound is conditional on that proof using nothing else that DS does not give.

## Read

- `literature/finite-stars.md`, all of it, line by line. `principles/ds.md`, and the three definition pages it links.
- Friedman, [*Finite functions and the necessary use of large cardinals*](https://arxiv.org/pdf/math/9811187): the introduction with Propositions A to D, the definition of k-subtle in Part 2, Theorem 3.10 and Lemmas 3.11 to 3.13, the statement of Theorem 4.18, Lemmas 5.1 to 5.7 with proofs, the statement of Lemma 5.8, and Lemmas 5.85 and 5.89 to Theorem 5.91.
- Friedman, [tree manuscript of March 1998](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf), section D: D.1 to D.6 and D.14 to D.25.

## Checked

**Upper bound.** Every step follows.

1. Lexicographic order on decreasing listings is colex order on sets. The map U_A sends A to A, also when A contains tuples that are not codes.
2. Let x be a new code and z the first old code whose output changes. The rule at a vertex depends only on earlier vertices, so z is after x. No old vertex before z points to x, because their targets did not change. So deleting x is a legal deletion and gives back the old configuration at z. The set of consulted configurations only grows, and its minimum can only fall. This is the lex #-decreasing condition as Friedman states it: U(A) ⊆ U(A ∪ {x}), or some y after x has a strictly smaller output.
3. A regressive value of f on a set is a value f(x) whose maximum is below min x. This matches the label rule exactly. Proposition B gives at most d^d such values on Q^d, so d^d + 1 colors suffice.
4. Inserting exactly the codes in A is a legal choice of vertices. The order of choices is right: the table is fixed first, then A.
5. Theorem 4.18 of the paper states that the one-sentence axiom proves all forms of Propositions A to D. That includes the lexicographic form of B used here.

**Lower bound, the encoding.** I checked each of these.

1. Availability of i for a block B is settled before the first vertex of B is processed. All its witnesses have maximum at most b_r, which is below b_{r+1}.
2. The pair (v, b_ℓ) asked for in ranks 2 to r+1 exists. Here v is a coordinate of u or belongs to the recorded graph, and all of these are available by induction.
3. In the higher ranks v ≤ c_k. If a is not available, the target still exists and nothing is recorded, so no false value enters.
4. Each target has rank one and so is a center. This uses that the first entry is not one of the last two, and d = k + r + 2 ≥ 4.
5. When F_B(u) is recorded, all records with maximum below c_k = max u are already complete. Hence F_B is the recursion on its final domain. A repeated record gives the same value.
6. Monotonicity from a replayable U to a replayable V. An old record survives with the same value. The case to fear is an old vertex whose rank grows from the low range into the high range. It cannot happen: the preserved target has a marker b_ℓ as maximum, and high ranks give a maximum at most c_k.
7. For the new vertex I went through all cases: pass in U; low rank with equal rank; low to higher low rank; low to high; high to high with a available or not. In each the answer on V is at least as early.
8. The table is a function of configuration and vertex only. It does not need to know the history.

**Lower bound, the readout.** The reserve of 3d initial elements is enough. Each available element needs at most d − 1 smaller ones. The suffix (c, B) needs r + 1 first entries, and at least 3d − k + 1 remain. Vertices of the full configuration that lie outside E can change the ranks, but the vertex of rank exactly j still exists, and it gives the right u. For increasing u the vertex lies in [E]^d, has rank at least r + 2, and records u. Its own minimum is u_1. So the label is blank exactly when F_B(u) ≥ u_1, and otherwise it equals F_B(u). The bound below min E follows from a vertex that contains min E.

**All order types.**

1. Closure: the largest closed subdomain commutes with the cutoff at a maximum, and the modified rule stays decreasing.
2. The codes e(u) end in at least two equal entries for every k ≥ 1, so they are never strictly increasing.
3. The comparison rule is decreasing. Eligible types stay eligible, the minimum is over a larger set, and the default t is above every eligible value. Its outputs lie in the graph field or in the query.
4. With the spare coordinate t, both compared inputs lie strictly below the cutoff.
5. Three blocks: with constant color τ, both outputs are regressive, so the intermediate result makes them equal. The second output is the value that the first comparison found different. This is a contradiction.
6. Default color then gives the full statement of Lemma 5.2: the domain is closed, all types are covered, the comparison is with min, and regressive or not is uniform within a type. Types with more than p distinct entries do not occur on the target set, so small p causes no trouble.

**The criticism of Lemma D.22 is right.** I confirmed both points against the manuscript's text. "Choose the first possible order type" is not decreasing: the note's example goes from 1 to 2. The case s = k uses the last coordinate, which the strict cutoff hides. The manuscript checks there only that the value is in the field.

**Entry into Part 5.** I searched the text after Lemma 5.3 for the working assumption of Part 5 (Proposition A), for function assignments, and for numbered results from Parts 0 to 4. Lemma 5.3 is cited twice, both times in the proof of Lemma 5.5. Proposition A appears only in the statements around Lemma 5.85 and Theorem 5.91, and Theorem 3.14 only in the last line of that theorem's proof. This agrees with the note. It is a text search and cannot show that no implicit use exists.

**Small experiments**, with my own scripts, not kept:

- Upper bound: random tables on 2-element sets (6 or 7 vertices), all sets A of codes, all new x. 19,200 cases, in 7,394 of which some old output changed. No violation of the decreasing condition.
- Lower bound: k = 2, r = 3, d = 7, boards on 14 points, with random decreasing rules H. I compared a configuration with 2,400 random legal deletions of it. 1,196 were replayable, and 669 of those gave a proposal. In 146 the answer on the larger one was strictly earlier, never later. All 44,102 old records survived. The recursion equation and "targets have rank one" held throughout.

## Not checked

- The proof of Friedman's Theorem 4.18 (large cardinals to Propositions A to D). Taken as published.
- The proofs of Lemmas 5.8 to 5.90, apart from those of 5.85, 5.89 and 5.90 of the Annals paper. Taken as published. The lower bound rests on them.
- Lemmas D.7 to D.13 of the tree manuscript. The note does not depend on them, since it gives its own argument.
- The step GT → DS, any claim of priority, and any base theory weaker than ZFC.

## Findings

Errors: 0. Gaps: 0. Minor: 4. None of them affects the verdict.

1. Place: "Upper bound in one step", and "What would follow".
   Problem (minor): the note reduces DS to Proposition B but does not name the theorem that derives Proposition B from the large cardinal axiom.
   Repair: cite Theorem 4.18 of the Annals paper, with Lemma 3.11 for the finite form.
2. Place: "Upper bound in one step", the sentence "Every deletion allowed before at z is still allowed by also deleting x".
   Problem (minor): this needs that no old vertex before z points to x. The reason is given only implicitly.
   Repair: add "since their targets are unchanged, none of them points to x".
3. Place: "Reading out a homogeneous set", second paragraph.
   Problem (minor): "the vertex of the desired rank therefore exists" deserves its reason.
   Repair: say that inserted vertices with a fixed suffix (c, B) have ranks 1, 2, 3, ... without omission, and there are at least r + 1 of them.
4. Place: "Getting all order types", last paragraph of the argument.
   Problem (minor): the order of the last thinning is left to the reader.
   Repair: say that one first thins the default-colored grid so that the predicate is constant in each type, then takes its first p elements as the target and the next 2k + 1 as the reserve.

## What the result depends on

Nothing else in this repository. Outside it: the finite Ramsey theorem; Friedman's Theorem 4.18 for the upper bound; Lemma 5.3 to Theorem 5.91 of the same paper for the lower bound. The wording "proposed" and "conditional" on the principle page is accurate for the lower bound in that sense.

## Confidence

- The upper bound, given Theorem 4.18: about 97 percent.
- The derivation of Lemma 5.2 from DS: about 95 percent.
- The full lower bound: about 90 percent. What is missing is a full reading of Lemmas 5.8 to 5.90.

What would change the verdict: a use in Part 5 of a hypothesis beyond Lemma 5.2; or a pair of replayable configurations, one a legal deletion of the other, where the larger gives a later answer.
