# Report: One request at a time, Deletion and Local Partial Swaps (reader c, the repaired text)

Superseded in one point by [report e on Inner Moves](../search-virtual-notions/review-e.md) on 2027-01-01: the coding leaves out a condition on recursive calls.

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/supercompact/one-request-deletion/README.md) at commit e91f91d (SHA-256 beginning e1204085af9f). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6), for the first text and for the repairs, in separate jobs
reader: Anthropic Claude (claude-opus-5-6), a separate job that wrote no part of the note and no earlier report. It formed its own view of every proof before it opened the earlier reports
other vendor: no. The writer and all three readers are the same model, so they can share blind spots
claim: (1) One-Request Deletion holds for every n by a finite construction with primitive recursive bounds. (2) ZFC proves that Local Partial Swaps (R), R without its size bound, and the consistency of ZFC with at least r remarkable cardinals (one axiom for each standard r) are equivalent. For each n ≥ 3, ZFC with at least n−2 remarkable cardinals proves R for that n. (3) Over ZFC, Partial Swaps implies R. If ZFC + R is consistent, it does not prove Partial Swaps. ZFC + 0♯ proves R.
verdict: holds with repairs named

The repairs are two sentences in one paragraph of the proof of Theorem 3. Everything else holds as written.

## Verdict for each part

| part | verdict |
|---|---|
| Theorem 1 | holds as written |
| The example of section 2 | holds as written |
| Propositions A and B | holds as written |
| Lemmas 1 and 2, assuming the absoluteness lemma cited | holds as written |
| Theorem 2, assuming also that remarkable cardinals are inaccessible | holds as written |
| Corollary of section 5, assuming the bound by 0♯ and Proposition C | holds as written |
| Theorem 3 | holds with repairs named (findings 1 and 2) |
| Theorem 4 | the proof from Theorems 2 and 3 holds as written, so it is as good as Theorem 3 |
| Proposition C, assuming the calibration of Partial Swaps | holds as written |
| The remark that one map for all requests gives 0♯ | could not be checked. The note uses it nowhere |

## What was read

- The note, every line, and its script, which I ran (0.1 seconds, no failure, the output stated in section 10).
- The pages on [Deletion](../../principles/deletion.md), [Partial Swaps](../../principles/partial-swaps.md) and [virtually Woodin cardinals](../../definitions/virtually-woodin.md), sections 1 to 4 and 6 of [virtual.md](../../results/woodin/partial-swaps/virtual.md), and the 0♯ part of [destinations.md](../../results/woodin/partial-swaps/destinations.md). Mostly for statements.
- Through a tool that quotes passages of the web copies: Lemma 2.1, its footnote on Collection, and Theorem 3.4 of Dimopoulos, Gitman and Nielsen (arXiv 2109.06079). Definition 1.1 of Wilson (arXiv 1807.02207), with his remark that remarkable cardinals are Σ₂-reflecting and his definition of that word, which includes inaccessible. They say what the note needs.
- After that, reports a and b, the summary, and section 11 of the note.

## Checked

**Theorem 1.** New letters go above k only, so the induction on old letters ends. The place for the new letter exists. I derived the row law at the new letter and at the extended row again. Insertions keep old jumps. The exception y = k in the description of Deletion is right.

**Propositions A and B.** In A the tested pairs survive the restriction to the sample. In B the hull meets ω_{i+1} in an ordinal above ω_i, the collapse has height below b_i, and the names of the family lie below b_{j+1}.

**Section 4.** I checked where each of κ, λ, θ and the collapse lives. V_μ and the smaller rank compute cardinals of L correctly, because μ is a limit cardinal. In Lemma 2 the sentence that is pulled back has η itself as witness in L_θ. The paragraph on Collection covers both kinds of model that occur.

**Theorem 2.** The index of a set that involves γ is at least γ, so labels and names carry what they should. The families have names below b_{j+1}. I followed the indices: a name for (i, l) enters at stage l+1, requests start one stage later, and every partner that is needed is in A. The size count is right.

**The coding, section 6.2.**

- The bit of a head does not depend on the suffix, by a direct argument with no induction along the order. So an ill-founded order does no harm.
- The disjunction gadget, the chain of links, and the treatment of D-atoms are right in both directions. All auxiliary letters can be taken among tags and target letters.
- The proof that a local recursion has the same answer at every level is right. The set of bad stages is defined at level u by one call to first letter u′, and its guard is true. Recursions are treated in the order of phases, as needed.
- I wrote a compiler of my own, for larger formulas than readers a and b report. This was done after I had read their reports and after the check on paper. One graph codes the relation Q(x,y,r) of section 6.3, with its two alternating quantifiers, the order of pairs as an earlier phase, recursive calls, and a last phase that lowers the first letter behind the guard. It has 152 transitions. A second graph replaces Q by a recursion that also uses D-tests. On two random systems of matchings each, with 12 letters of which 10 are tags, all 4059 bits at every first letter at or above the tags were right, and so were 3000 guarded calls. For about 350 pairs of heads per system, correct and damaged, I searched all suffix letters up to the first letter of the target. A suffix existed exactly when a listed transition was allowed. As a control I kept only three of the five tag pairs. Then 36 and 40 mismatches appeared. This tests two formulas on small systems and is not a proof. The program is not in the repository.

**Section 6.3.** Facts 1 to 6 follow. Each least letter is taken of a bounded formula. In fact 2, "codes nothing" can be read as "codes no predecessor of w", which is bounded. In fact 6 one map is the identity on all letters below b_i at once. The passage to one structure needs findings 1 and 2.

**Section 6.4.** I checked every axiom. Replacement and Power Set compare the levels β_i and f(β_i) and use (1) only for bounded formulas. N_i is an element of N_k and equals the rank claimed.

**Section 6.5.** The collection of maps is a set of N. Both restrictions, to maps that cover β_m and the letter of λ, are kept under extension. The relations on the target side are read in a transitive set of N that satisfies χ, so they have their true meaning, although different members may send β_m to different places. Only a fixed number of inputs occurs in each relation, so nonstandard lengths do no harm. The map h is elementary, and remark (i) applies inside N. The count m = r+1 is right.

**Section 7.** The failing n may be nonstandard from the point of view of a model, and Theorem 2 is one theorem about all n, so this is harmless. The use of the second incompleteness theorem in Proposition C is right.

## The gaps named in reports a and b

| gap | closed by the present text? |
|---|---|
| a1, b1: size of the example | yes. I computed q₀ to q₂ by hand, and the script tests the bound |
| a2, b2: locality credited alone | yes, in all places |
| a3, b4: guard for calls that lower the first letter | yes, with a proof that levels agree |
| b3: auxiliary letters | yes |
| a4: axioms on D | yes for D. One more axiom was missing, see finding 1 |
| b5: which letters are kept | yes. The reason given beside it was wrong, see finding 2 |
| a5: Collection | yes |
| a6: the row y = k | yes |

## Findings

1. Place: section 6.3, "One structure", the list of axiom schemes.
   Problem: the list has "members are earlier", but not that members are active. N_i in section 6.4 consists of active letters. Without this axiom it need not be a transitive part of N_k, and Extensionality in N_i does not follow.
   Repair: add "if x E y, then x and y are active and x < y". It holds in every limit order, since members are defined as active letters.
2. Place: the same paragraph, "Every axiom has bounded quantifiers and speaks only about letters below one β_k".
   Problem: false for linearity of the order, the facts on D, least letters and extensionality, which speak about all letters.
   Repair: say that these are universal statements with inner quantifiers bounded by their variables, or by some β_k, and that such statements stay true in an initial segment. The conclusion is unchanged.

The repairs are written into the note (its section 12). I made them, so I cannot also be their reader.

## Not checked

- The proofs of the published results.
- The two results on Partial Swaps used in section 7 and in the corollary. I read them as statements.
- The literature search in section 9 and the comparison with the Laver period statement.
- A graph for the whole list of formulas of 6.3 and 6.5.

## What the result depends on

- [virtual.md](../../results/woodin/partial-swaps/virtual.md), its lower bound, for Proposition C: checked by a second reader, assuming published results.
- [destinations.md](../../results/woodin/partial-swaps/destinations.md), the bound by 0♯, for the corollary: checked by a second reader, assuming Silver's theorem and published results.
- Theorems 1 to 4 use no other result of this repository.

## Status set by this report

Checked by a second reader: Theorem 1, Propositions A, B and C, Lemmas 1 and 2, Theorem 2 and its corollary, with the assumptions above. Draft: Theorems 3 and 4. What is left to read is the paragraph "One structure" at the end of section 6.3.
