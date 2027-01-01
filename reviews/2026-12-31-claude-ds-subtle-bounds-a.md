# Report: A finite insertion rule on disjoint stars

Written by Claude (claude-opus-5-6) on 2026-12-31 from `literature/finite-stars.md` at commit 8e977eea4f66. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), first of two readers of this claim, working without contact with the other
other vendor: yes
claim: (1) ZFC with the single axiom "for every k there is a k-subtle cardinal" proves DS. (2) ZFC with DS proves Con(T), where T is ZFC with one axiom "there is a k-subtle cardinal" for each standard k. Part (2) uses Friedman's published proof from his Lemma 5.2 onward.
verdict: holds as written

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## The claim as understood

Vertices are the d-element subsets of {0,…,n−1} in colex order. Each inserted vertex is a center or points to an earlier center. A table, known in advance, is consulted on every configuration obtained from the present one by deletions that keep the targets of the retained vertices. The earliest proposed center wins. DS says: for all d and p some n works for every table, in the sense that one can choose the vertices to insert so that all d-subsets of some p-element set E are inserted and carry one common label. The label of x is the maximum of its target if that lies below min x, and blank otherwise.

The upper bound derives DS from the lexicographic form of Friedman's Proposition B. The lower bound derives Lemma 5.2 of Friedman's Annals paper from DS. That lemma says: for every k, p and every decreasing functional H there is a finite closed domain on which the recursion given by H is regressively regular over a p-element set. The rest is Friedman's Part 5. So claim (2) is as strong as that published part, and this report does not vouch for it independently.

## Read and not read

- Read in full: the note, `principles/ds.md`, and the definitions pages for k-subtle cardinals, for T and for the single axiom.
- Looked up in Friedman's Annals paper (arXiv math/9811187): the definitions before Proposition A, Propositions A to D, Theorem 4.18, Lemmas 5.1 to 5.7 with proofs, Lemmas 5.89 and 5.90, Theorem 5.91 with its proof.
- Looked up in Friedman's tree manuscript: the start of Part D (order types, rank, availability), the last part of D.13, and D.14 to D.25.
- Not read: `literature/finitary-search.md` (linked, but the argument does not use it), and any other report on this claim.

## Checked

**Upper bound.** Every step follows.

- Lexicographic order on decreasing listings is colex order. Every U_A maps A into A, as a function assignment must.
- Adding a noncode extends the function. After adding a code x, take the first old code z whose output changes. Everything old before z has its old status and target, so nothing old and retained points to x. Each old deletion is therefore still an allowed deletion, by deleting x as well. The set of proposals at z only grows, and a pass is represented by z, which comes after all its possible targets. So the change is a strict drop at a code after x. This is the definition of "lex #-decreasing" in the Annals paper.
- Proposition B gives at most d^d regressive values on a grid Q^d inside A. All d-subsets of Q are then inserted. A nonblank label comes from a regressive value, and a center is never regressive, also when d = 1. Ramsey with d^d + 1 colors finishes.
- Theorem 4.18 of the Annals paper proves all forms of Propositions A to D, the lexicographic one included, from "for all k there is a k-subtle cardinal". This is exactly the single axiom. The n it gives depends on d and p only, as DS needs.

**Encoding of a recursion.** Every step follows.

- Colex order makes the vertices with a fixed block B consecutive, so availability for B is settled before the first of them. Within B the entry c_k never decreases, so the history below c_k is complete when it is used.
- The requested vertex exists in both cases, and it is a center. It has rank 1, because a vertex with a smaller first entry and the same other entries would meet the same request earlier.
- Two configurations U ⊆ V that both replay have the same pointers on U. A target with maximum at least b_1 shows that the rank is between 2 and r+1, and shows which rank. So the same input and value are recorded in V. In the higher ranks the input does not depend on the rank. Hence the records of U are contained in those of V.
- For a new vertex the three possible changes (pass to proposal, lower marker, lower value) all give an earlier target. This uses the decreasing property of H only where the input is unchanged, which is right.
- The whole configuration is one of those consulted, so by induction the real process follows the algorithm.

**Reading out.** The sizes suffice. The first 3d elements leave at least r+1 first coordinates below the filler. A tuple of type number i is recorded by the vertex of rank i+1 in the full configuration, also when that vertex lies outside E. The vertex with a spare middle element has rank at least r+2 and lies in [E]^d. Its label is F_B(u) when F_B(u) < u_1, and blank otherwise. This gives the intermediate goal, with the constant below min E.

**All order types.** Every step follows.

- The closure step is right, and the restricted recursion is the recursion of H on the closed domain.
- Codes (u, max u, …, max u) of length 2k+1 repeat their maximum at least k+2 times, so they are never strictly increasing. The comparison rule is a decreasing functional: eligible witnesses persist, the minimum can only fall, and the default t is above every eligible value. Its values lie in the graph field or in the query.
- Both comparison inputs have maximum below t, so the strict history cutoff shows them.
- A constant color τ is impossible. For blocks X1 < X2 < X3 < t, the outputs at (X1,X2,t) and (X2,X3,t) are below the first coordinates, so they are equal. They are the τ-values of X1 and X2, which eligibility at (X1,X2,t) requires to differ.
- In the default case all regressive values of one type equal the value at the fixed right block. Making "regressive" constant on each type gives clause (ii) of Friedman's definition as stated on p. 836. The case k = 1 is covered, since the intermediate goal is used at arity 3.

**The objection to Lemma D.22.** It is justified. In the example both order types have two distinct coordinates. The later type is eligible with value 1. The extension makes the earlier type eligible with value 2, and the lemma's "first possible order type" rule then returns 2. The manuscript's check of monotonicity only says that eligible types persist, which does not prevent this. The second objection is also right. In D.22 the colors are defined from the full function, while the rule sees only inputs of maximum below that of the query. So the manuscript's step "by homogeneity, case 2 applies" is not justified when the right-hand input uses the last coordinate. The minimum and the spare coordinate repair both.

**Handover to Part 5.** The final statement matches Lemma 5.2. I read 5.3 to 5.7 and searched the whole extracted text of Part 5 for Propositions A to D, "decreasing", and citations of Lemmas 5.1 and 5.2. Lemma 5.3 is the only user of 5.2, and nothing after it returns to the working assumption. Theorem 5.91 says that its first claim is provable within ZFC, so the base theory in the note is the right one.

**By machine**, with a small script written for this report:

- Upper bound: 150 seeds with random tables for d = 2 on five points, every allowed deletion consulted. In 65 cases an old output changed. The first change was always at a code after the new one and always a strict drop.
- Lower bound: k = 2, r = 3, d = 7 on 14 points, random decreasing functionals H, 120 configurations with up to 3432 vertices. All 10719 records satisfied the recursion. Of 360 replays after random deletions, 167 had a first disagreement with the larger configuration. In each of them the larger configuration gave the strictly earlier target.

These runs test the two monotonicity arguments on small cases. They prove nothing in general.

## Not checked

- Friedman's proof of Theorem 4.18 and the theorems of Part 2 that it uses, taken on trust as published.
- Friedman's Lemmas 5.8 to 5.90, read only in the places listed above. The search for hidden uses of the working assumption was by words, as in the note, and has the same limit.
- Whether the argument works in a base weaker than ZFC. The note does not claim it.

## Findings

No error and no gap. Four minor points, none of which affects the argument:

1. Place: "Upper bound in one step".
   Problem (minor): the section reduces DS to Proposition B but never names the theorem that proves Proposition B from the single axiom.
   Repair: cite Theorem 4.18, p. 836 of the Annals paper.
2. Place: "Encoding a recursion", the sentence "In the second case v ≤ c_k".
   Problem (minor): this needs that no recorded value exceeds the maximum of its input. It follows by the same induction, but is not said.
   Repair: add it to the statements proved together.
3. Place: "Reading out a homogeneous set", last paragraph.
   Problem (minor): the higher-rank rule records u only if u_1 is available. This holds because u_1 is a middle element, but the sentence does not say so.
   Repair: add the reason.
4. Place: "Upper bound in one step", last paragraph, and DS itself.
   Problem (minor): for p < d there are no d-subsets of E and the statement is empty. Nothing fails.
   Repair: say so, or assume p ≥ d.

## What the result depends on

No other result in this repository. Outside it: the finite Ramsey theorem, and Theorem 4.18 and Part 5 (from Lemma 5.3 on) of Friedman's 1998 Annals paper.

## Verdict and confidence

**holds as written**, where claim (2) assumes Friedman's published Part 5 as the note says.

Confidence: about 96% for the upper bound given Theorem 4.18, and about 94% for the derivation of Lemma 5.2 from DS. What would change it: a pair of replayable configurations U ⊆ V for which the larger one gives a later answer; an error in Theorem 4.18 for the lexicographic form; or a place in Part 5 that uses Proposition A beyond Lemma 5.2.

No status was changed by this report.
