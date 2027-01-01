# Report: Private and Shared Team Prices from finite degrees of compactness

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/supercompact/exact-and-cover/Weaker-bounds.md` and `results/supercompact/exact-and-cover/team-prices.md` at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not see the other reader's report
other vendor: yes
claim: over PA, Σ⁰₁ soundness of a fixed finite part of ZFC plus the separate axioms "some κ is strongly compact up to ℶ_m(κ)" implies Private Team Prices. With normal measures it implies Shared Team Prices. Shared implies Private, and each implies Friedman's Lemma 5.3.
verdict: holds as written

Count: 0 errors, 0 gaps, 5 minor points. The further step from Lemma 5.3 to a consistency statement is not covered by this verdict.

## The claim as I understood it

An instance is a number n. The witness is a finite order P and a complex K with a marked face H of 2n+1 points. It is chosen before the offer rule. For every rule there must then be labels: a price for each face, a small indexed team at each cheaper active price, and tokens that agree in pairs at the chosen price. The labels on the marked face must also meet two regularity conditions. For a given board there are finitely many rules and finitely many possible labels. So the statement "n has a witness" is Σ⁰₁, and the whole principle is Π⁰₂.

1. D_m says that some regular uncountable κ has a fine κ-complete ultrafilter on P_κ(ℶ_m(κ)). For Shared it is also normal. For each n, one axiom D_m with m = m(n) proves instance n, by one proof in which n is a variable.
2. Therefore PA proves that soundness of the scheme for Σ⁰₁ sentences gives the principle.
3. The soundness assumption is strictly weaker in consistency strength than the single axiom "D_m for all m", if the latter is consistent.
4. Shared implies Private, with the same board.
5. Each principle gives, over PA, the finite closed domain of Friedman's Lemma 5.3, with the recursion computed by the prices.

## What I read and what I did not

- **Read line by line:** in `team-prices.md`, the question, the forward half of "Why the hypotheses are different", "One-cardinal upper arguments" and "Lower bound from the plain fragment"; in `Weaker-bounds.md`, sections 1 and 2 and the first implication of section 5.
- **Read for context:** `principles/pv.md`, `principles/sh.md`, sections 6 and 7 of `Strength.md`, sections 1 and 2 of the pair-agreement note, and `Overlapping-groups.md`.
- **Looked up:** Friedman, *Finite functions and the necessary use of large cardinals*, printed pages 836 to 842. This has the definitions, Lemma 5.3 and its use in Lemma 5.5.
- **Taken as standard, from memory:** the Erdős-Rado theorem, normal measures on a measurable cardinal, ultrapowers by fine measures, the reflection theorem, the finite Ramsey theorem.
- **Not checked:** Friedman's proof after Lemma 5.5; the reverse half of "Why the hypotheses are different", which the claim does not use; the control with prices only; sections 3 and 4 of `Weaker-bounds.md` and the notes they summarize.

## Checked

**Solving the infinite board.**
- Every label at height h is fixed before a higher rule reads it. A rule reads at most 2n+2 records on faces of at most 2n+2 points, so there are finitely many rule tables, whatever the length of the board.
- Success at price p gives each group of fewer than κ players one row at most p. For Private, completeness fixes the token. For Shared, the owner lies in the group, so normality fixes the owner first. Each bag has fewer than κ tokens. Two large sets meet, which gives the common row.
- The measure on ℶ_m(κ) projects to each smaller set of players, by intersection and renaming. Player sets of size below κ are covered too.
- At a failed price q, one designated player per row suffices, and removing the others removes possible owners only. A player designated at a row below κ gets the least such row as index. These indices are distinct. Fewer than κ are used, so enough remain. Each designated index is at most its row, also when q is at least κ.

**The marks.**
- A table of prices truncated at κ, with low parameters, takes at most 2^κ values. Erdős-Rado therefore applies.
- The price below the least point of F depends only on how many points of F lie below a. There are d such numbers for a d-element F containing a. This gives the bound d. The case with no point below a uses the high marks alone.
- If a free high mark occurred as a first coordinate in a special team, moving it through its gap would put κ first coordinates in one team. The team has fewer than κ members. So the condition on first coordinates holds.
- The special teams depend only on a and the high marks. So the low marks can be chosen later, above all their indices.

**The count of power sets.** One step raises the target to at least 2^κ, and arity i costs at most i steps. The total 1 + r(r+1)/2 is well below m(n) = 4 + r(r+1).

**Measurability of κ.** The seed contains j(α) for each α below ℶ_m(κ) and has size below j(κ) in the ultrapower. If j(κ) were κ, a set of size below κ would contain all of κ. So κ is the critical point, with no use of normality.

**The finite cut.** This is the most delicate part.
- Each request goes strictly down. An index or cheaper price in a requested record is below the height of that record. Closure under subfaces and under adding 0 adds nothing at or above the current height, except subfaces of faces already there.
- So the faces of height L, and the players that must be served there, are final when L is processed.
- After all heights above a, the active points from a upward are final. All triples (face, threshold, row) with row at least a can then be handled at once. Their new indices are below a.
- For a row L below a, all thresholds from L upward and all faces above L are already final. The new index is at most L, and the rows below it are still to come.
- Every offer of the finite board is an offer of the infinite board. So failures persist. The witnesses for all needed successes were kept.
- One complex serves all rules, since all tables are cut together.

**From ZFC to PA.** One proof uses finitely many axioms and has n as a variable. PA can verify that numerals may be substituted and that the value m(n) is computed. Each instance then follows from one axiom of the scheme. Soundness for Σ⁰₁ sentences gives the instance. The argument does not confuse the scheme with the single quantified axiom.

**Strictness.** The fixed base is what makes ordinary reflection usable inside the theory, for all coded proofs at once. Section 2 treats the base of full ZFC. I counted the sizes: P_κ(λ), its power set and the projected measure need at most two power sets above λ, so closure at four is enough. The ultrapower sees the witness at κ below j(κ). Hence there is one below κ, and V_κ is the required model. Closure of the ultrapower uses normality, and the text rightly limits this section to Shared.

**Shared implies Private.** An order pattern can test whether the owner is the player. If all offers are of a player's own tokens, both readings of "no offer owned by any team member" agree.

**The lower reduction.**
- The record budget is right: one record for the row and two for each of the t lower words, against code size above 2t + 2r + 4.
- A complete row at price s excludes a price above s, because no team can fail there. A chosen price below the height needs a complete row, because the cone demands player (0,0). So the price is the least complete row, or the height. This is Friedman's function at every code of a word in the domain. Invalid codes do no harm, because each code record is checked by a second record.
- The faces with d+1 points have another size than codes. Their rule needs two records, which is allowed since d is at least 1. The bound for d+1 points gives at most d+1 regressive values and one blank. Ramsey's theorem then gives the definition of regressive regularity on page 836.
- Player (0,0) uses only its own token, so the argument holds for both versions.

**Small computations.** I wrote two short scripts.
- For words of length 2 and one lower word, 40 random complexes on up to 10 points: the price forced by the coded rule agreed with a direct computation of Friedman's function at all 9,015 codes of words in the domain. At 4,603 of them the value was below the default. I assumed that the price is the least complete row, as argued above. I used smaller code sizes than the text, chosen large enough for the records needed.
- A toy form of the cut, on boards with 5 points, two rules at once and rules that read one record of any kind: 5 private and 22 shared boards were solved, cut and then checked against the literal finite rules for teams, indices and pairs. All passed. They contain 697 failures at cheaper prices and 1,872 token choices. The toy boards use one row for everybody, and boards without enough low indices were skipped. So they test the bookkeeping only, not the measures or the marks.

## Findings

All are minor. None changes a statement.

1. Place: `Weaker-bounds.md`, section 1, "The finite-degree calculation".
   Problem: the proof is given as changes to another file. It does not say that the labels, the thinning and the cut must all be read there.
   Repair: state the theorem "D_m(n) gives instance n" in full and prove it in one place.
2. Place: `team-prices.md`, "Marks", first paragraph.
   Problem: the values allowed for the truncated tables are not stated. The text only says that they are "truncated at κ". A price of at least κ must be recorded as one blank value, or the color count fails.
   Repair: say so. The next paragraph already uses the word "blank".
3. Place: `team-prices.md`, "Marks", second paragraph, "Choose low marks above their index bounds using normality on κ".
   Problem: normality is not what gives this. It is used for the constant prices. For the index bounds it is enough that a measure-one set is unbounded.
   Repair: separate the two reasons.
4. Place: `team-prices.md`, "Finite cut", step 1, and "One-cardinal upper arguments".
   Problem: two short reasons are left to the reader. First, an index in a requested team record is below the height of its face, because it is at most q when q is below κ, and below κ otherwise. The text says only "by the indexing convention". Second, when there are fewer than κ players the ultrafilter is concentrated on the set of all players.
   Repair: one sentence each.
5. Place: `team-prices.md`, "Lower bound from the plain fragment", first paragraph, and the same bound on the principle pages.
   Problem: the consistency conclusion rests on a published proof entered in the middle. The file says this. Friedman states a standing assumption, Proposition A, for the whole part (page 836). A reader should be told that the later lemmas must be checked for other uses of it.
   Repair: say that Lemma 5.3 replaces Proposition A, and that this was not checked lemma by lemma.

## Confidence and what would change it

About 93% that the claims hold as stated, for both versions. What would change it: a request in the finite cut that adds a face or an active point at a height already processed, or a label on the infinite board that depends on a choice made after the marks. I looked for both and found neither.

## What the result depends on

- The pair-agreement note, `results/supercompact/finite-operations/supercompact-pair-agreement.md` (draft). Only the forward direction is used, and `team-prices.md` repeats its proof.
- `Strength.md`, section 7, for the earlier bound that `Weaker-bounds.md` improves. The argument does not need it.
- Published: the Erdős-Rado theorem, the standard theory of fine and normal measures, and the statement of Friedman's Lemma 5.3. For the step to consistency only, also the rest of Friedman's Part 5.
