# Report: Private and Shared Team Prices from finite degrees of compactness

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/supercompact/exact-and-cover/Weaker-bounds.md` and `results/supercompact/exact-and-cover/team-prices.md` at commit 955a9dd2d97b. Not peer reviewed.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not consult the other reader
other vendor: yes
claim: Over PA, arithmetic reflection for the scheme of finite degrees of strong compactness implies Private Team Prices, and reflection for the matching scheme with normal measures implies Shared Team Prices. Shared implies Private, and both compute the recursion of Friedman's Lemma 5.3.
verdict: holds as written

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## The claim as understood

For each n ≥ 2 there is one finite board: an ordered set P, a complex K with apex 0, and a marked face H of size 2n+1 with middle a. On this one board every offer rule has labels satisfying the three groups of conditions (prices with failure teams, pairwise served choices, few regressive prices and controlled teams on the marks). A finite board can be checked mechanically, so each instance is a Σ⁰₁ sentence.

D_m says: some regular uncountable κ has a fine κ-complete ultrafilter on P_κ(ℶ_m(κ)), normal in the Shared case. The scheme has one axiom D_m for each numeral m, over a fixed finite part F of ZFC. The claims are:

1. PA proves that if every Σ⁰₁ theorem of the scheme is true, then the principle holds for all n. This is claimed for each of the two versions.
2. PA proves that Shared implies Private.
3. PA proves that each version implies the statement of Lemma 5.3 in Friedman's 1998 paper: for every bounded existential test there is a finite closed domain on which the least-value recursion is regressively regular over a set of any prescribed finite size.

## Read and not read

- Read in full: the principle pages `principles/pv.md` and `principles/sh.md`, and the two result files.
- Read in part: `Strength.md` §6 and the Team Prices part of §7; `supercompact-pair-agreement.md` (§2 checked, the rest only read).
- Friedman's paper (arXiv math/9811187): I read pp. 835 to 840, for the exact statement of Lemma 5.3 and its definitions.
- Relied on without reading: Friedman's argument after Lemma 5.3. It matters only for the step from Lemma 5.3 to Con(T), which is not part of this claim.

## Checked

**Solving the infinite board.** Each step follows.

- *Success.* If every group of fewer than κ players is served at one row of price at most p, then for almost every group there is a serving row and assignment. The owner of a player's token lies in the group. Normality fixes the owner in Shared. It is the player in Private. The token index is at most d < κ, so completeness fixes the token. Intersecting two large sets gives a common row. This also covers a pair with equal members, and fewer than κ players in all.
- *Failure.* For q < p one group fails at all rows s ≤ q at once. Keeping one designated player per row preserves each failure, since fewer owners remain.
- *Indices.* Two different players designated at low rows have different least rows. The team has fewer than κ members, so unused indices remain and all indices are bounded below κ. The index never exceeds the designating row, also when the height is at most κ.

**Marks.**

- There are at most 2^κ colors. For μ ≥ 2^κ, Erdős–Rado gives ℶ_{i-1}(μ)⁺ → (μ⁺)^i_μ. This costs at most i power sets at arity i. The total is at most 1 + r(r+1)/2, below the stated m(n) = 4 + r(r+1).
- A free high mark in a marked team would put κ different first coordinates into a team of size below κ. The spacing keeps the order type of the tuple fixed, so this step is sound. Arity n+2 suffices for it.
- The truncated price of a face with l low points does not depend on its high points. It is regressive in the low points, so a normal measure makes it constant. The values l = 0, ..., d−1 give at most d values.
- The marked teams with an index requirement use only points at or above κ. They are fixed before the low marks are chosen, so there is no circle.
- A normal measure on κ exists also in the Private case. If j fixed every ordinal up to and including κ, the seed would contain κ and have internal size below κ.

**Finite cut.**

- Every request made at height L adds only faces of smaller height, or subfaces and the adjoined 0 of faces already present. A face F ∪ {v,d} demanded at F has the same height as F. So the demanded set at F is final when F is processed.
- Negative witnesses add only indices below a, or at most L at row L. Every later row is handled when its own height is reached. The descent in the ordinals ends.
- A pattern accepted on the finite board is accepted on the infinite one, so failures survive. Every needed positive offer is kept with its records.
- One board serves all rules, because face sizes are at most 2n+2 and so only finitely many rule tables matter.

**Passage to PA.** One ZFC proof with n free uses finitely many axioms. Substituting a numeral gives, primitive recursively in n, a proof of instance n from F and D_{m(n)}. PA proves this and applies reflection. The quantifier over n stays outside the reflected sentence, and no reflection for the single axiom "for all m, D_m" is used.

**Strictness (Weaker-bounds §1 and §2).** These go beyond the claim, and I checked them too.

- §1 reflects one fixed sentence, F together with "for all m, D_m", to some V_γ. That certifies every proof from the scheme. An inaccessible V_δ then gives the model.
- §2 needs the projected normal measure on P_κ(ℶ_m(κ)) inside the ultrapower. The measure has at most ℶ_{m+2}(κ) members, and the ultrapower is closed under ℶ_{m+4}(κ)-sequences. Elementarity gives a witness below κ.

**Shared implies Private (§5).** Given a private rule, let the shared rule accept exactly when the private rule accepts and the token's owner is the player. Equality of points is visible to the rule. A member's own token is always owned by a team member, so the two failure tests are the same. All labels transfer on the same board, over PA.

**Friedman's recursion.**

- The word domain is closed under reselection. A code has more than 2t+4 points, so the 2t+1 records fit.
- A row is full or empty. A full row below the price would contradict the failure team at that threshold. A price below the height has a nonempty, hence full, row at most that price, because the cone demands (0,0). So the price is the least full row, or the height.
- By induction on height this is Friedman's Df(B;A), for every padding of the code. His definition takes the least j in the field with j = |x| or B(x,j), which matches.
- For regularity, a face A ∪ {a} has size d+1, so it is not a code. Its code record is padded by the lowest M marks. Its price equals the word score. There are at most d+1 regressive values and one blank, and finite Ramsey finishes the proof.

**Why the hypotheses are different.** I checked both directions of the infinite characterization. They hold. The upper bound uses only the forward direction.

**Small computations, with my own scripts.**

- Lower bound, pairs of points (r = 2, t = 1): on 12 random complexes with random order tests I compared the forced price with the recursion at 218,120 valid code faces. There were no mismatches, and 99,238 prices were below the default.
- Finite cut: I solved toy boards on 5 points completely, then ran the three cutting steps and rechecked all offers, failure teams and pairs on the cut. This was done for 42 private and 47 shared random rules, and every check passed (3,415 failure tests, 5,381 pair tests). In the toy the group of all players plays the role of the small groups, a rule reads one record at a time, and the conditions on marks are not tested. Another 31 rules were skipped because the toy had too few low indices.

## Not checked

- Friedman's Lemmas 5.5 to 5.90 and Theorem 5.91, hence the bound Con(T).
- The last section of `team-prices.md` (offers that see only prices, from one measurable) and `Weaker-bounds.md` §§3 and 4. I read them. They are separate claims and this verdict does not cover them.
- The Erdős–Rado theorem, the regressive form of Rowbottom's theorem and the standard facts on ultrapowers are used from memory, within their usual hypotheses. I did not look them up.

## Findings

No errors and no gaps. Four minor points of exposition. None affects the proof.

1. Place: `Weaker-bounds.md` §1, the fragment F.
   Problem (minor): F is "sufficiently large" and is never listed. The theorem is therefore about some finite fragment read off from a fully written proof. The proof also speaks of ultrapowers of the universe, which are classes.
   Repair: say that a fixed rank can be used in place of the universe, and that F is whatever the written proof uses.
2. Place: `team-prices.md`, "Finite cut".
   Problem (minor): the final board is never written out. The reader must infer that K is the set of retained faces, V its vertices, and P is V with the names of retained players, owners and tokens.
   Repair: add that sentence.
3. Place: `Weaker-bounds.md` §5, first two sentences.
   Problem (minor): the conversion of a private rule to a shared one is left to the reader.
   Repair: state the rule given above under "Shared implies Private".
4. Place: `team-prices.md`, "Lower bound from the plain fragment", last paragraph.
   Problem (minor): it is not said that the code record of a word on the low marks is padded by the lowest M marks, or that its price is an active point below a. Both are needed for the full row to exist.
   Repair: one sentence.

## What the result depends on

- `team-prices.md`, sections "One-cardinal upper arguments" and "Lower bound from the plain fragment": draft, read here in full.
- `supercompact-pair-agreement.md` §2: draft. Its forward direction is repeated in `team-prices.md` and was checked here.
- Published: Erdős–Rado, normal measures, and the statement (not the consequences) of Friedman's Lemma 5.3.

## Confidence

About 93 percent that the claim is correct and that the argument proves it as written. The likeliest place for an overlooked error is the finite cut, where many requests interact. A concrete board on which a request at height L forces a new face of height at least L would change the verdict. So would an offer on the cut board that is absent on the infinite one.

This report changes no status line, because the job's brief excluded that.
