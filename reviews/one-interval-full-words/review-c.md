# Report: One interval and full words: the strength is that of "Ord is virtually Woodin" with long recursions

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/supercompact/one-request-deletion/one-interval-full-words.md](../../results/supercompact/one-request-deletion/one-interval-full-words.md) at commit f3f83c37e7f5. Not peer reviewed. This is an adversarial reading in limited time: the aim was to break the claim.

writer: Anthropic Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), a third reader who formed a view before opening reports a and b
other vendor: no. Writer and all readers are the same model
claim: Over ZFC, P_1 (Partial Swaps with one interval and all words in lexicographic order) holds if and only if W is consistent. W is Gödel–Bernays set theory with global choice, recursions of length Ord^k for each standard k, and "Ord is virtually Woodin" (Theorem 1). Also Theorem 2, the corollary and Proposition 3 of the note, assuming the published results it names.
verdict: holds as written

I could not break it. I read the whole argument of the note. I tried the order of quantifiers in the moves, the coding of recursions along tuples on an ill-founded order, the claim that one family of maps can replace one total map in the imported proofs, the step that makes the family a set of the model, and the counting of stages in the finite construction. Results quoted from other notes and from papers were read only as far as stated below.

## Checked

**From the finite question to the limit order (section 4.1).** The pair (d, F) is fixed before the ultraproduct over n, as P_1 allows. Letters of standard stages lie in every stage X_{n-1} of nonstandard index, so the first move condition applies to all of them. The request rule is used at a standard stage, and its answer appears one stage later. The letter a does not depend on the request. A kept word has no earlier kept neighbor at any standard stage.

**Coding Lemma (section 4.2).** I tried hardest here.

- *The test U.* On three distinct letters it would need x < y and y < x. So it means that two of the letters agree.
- *The gadget for "x = y or z = w".* I checked both choices of auxiliary letters and the failing case by hand. Four letters can spoil at most four of five disjoint pairs, so one pair is always free.
- *The links.* If all alternatives fail, all links hold, and two different tags would be equal.
- *The suffix.* Only the suffix of the earlier word is tested. A target head differs from the source head, so the order of the two words is decided before the suffix. Hence the bit of a well-formed head does not depend on the suffix. This needs no induction along the order.
- *The recursive call.* It goes from a lower gate to the top gate of the same phase. With the same stage the target is later, so the call works exactly for lexicographically smaller stages. Padding of short stages does not disturb this.
- *The test x < y.* For x = y the target is later, because of the flag.
- *The claim on gates.* It is an induction on a standard finite number, and the recursive relation is defined from the kept words. So an ill-founded order does no harm.

**Goodness (Lemma 4).** The tags are chosen first, then a record c above them, then t, then the family letter. So c does not depend on t, as VJ needs. All tags are below c and in the domain of every member. Cutting the maps down to inputs at most t keeps all conditions.

**Facts 1 to 6 and Lemma 5.** I read sections 4 and 5 of [greedy kernels](../../results/vopenka/greedy-kernels/README.md) up to its Lemma 5 and looked for every use of a jump. Before the model is built, jumps are used only for closure points and for the pairing. Each use needs one map that is defined at finitely many named points at or above c and fixes everything below c. One member of a family does this after finitely many requests. Power Set needs one member that is defined at y and fixes all possible elements of y, and every member fixes all letters below c. The construction of A and E uses only recursion, least elements, closure points and pairing, as the note says.

**VJ in the model.** All members are named by letters below the one letter a. So the names form a bounded class, which is a set, and Replacement gives the family. I found no use of external well-foundedness or of external finiteness of the maps.

**From W to the finite question (section 6).** A set of matchings has only set many bad labels, so γ and γ' exist, and the name moves exactly the intended letters. The matchings are fixed before K is formed, and κ is chosen for K before β. Only Rec_d for the given standard d is used. I followed each index: the letter for i < j enters at stage j+1, its moved letter has its partner at stage j+2 ≤ n, and a request at stage l < n-1 is answered at l+1 with partners at l+2 ≤ n. The case n = 3 has the single pair (0, 1) and no requests, and it is fine.

**Lemmas 1 to 3.** The code of a tuple is added to the domain by one request, and lengths and places are fixed because they are below κ. This works for nonstandard lengths. In Lemma 2 the two directions match the definition of a family.

**Theorem 2 and the corollary.** In part 1 the three tags give κ > b and values below δ, and the family lies in V_δ even if the forcing does not. In part 2 a truth class exists by recursion, and it also covers formulas of nonstandard length. In part 3 the collapse statement with a target below the next L-cardinal can be read inside L_{κ*}. The separations use only consistency statements and the second incompleteness theorem. No soundness of W is assumed.

**Proposition 3.** With largest letter first, each word has a set of predecessors, and a witness never exceeds the largest letter of the word. I compared this with section 5 of the [source note](../../results/supercompact/one-request-deletion/README.md#5-upper-bound), and nothing else there uses the old order.

**Small tests.** I wrote a separate short script.

- The gadget was compared with "x = y or z = w" on 9000 random cases over 60 random systems of matchings on 14 letters. In 5380 cases both equalities failed. There was no mismatch.
- The stage indices of section 6 were checked for n from 3 to 11.
- One recursion along pairs of letters, coded by gates, was compared with direct computation for 40 random graphs on 5 letters. There was no mismatch.

The script of the note also ran again without a failure. These are finite tests on well-ordered examples and not proofs.

## Not checked

- The published theorems. I did not open the papers. In particular I took Theorem 4.5(iii) and Proposition 4.4 of Dimopoulos, Gitman and Nielsen as the [definition page](../../definitions/virtually-woodin.md) and the notes state them. The absoluteness lemma for embeddings and the facts on remarkable cardinals were also taken on trust. Theorem 1 does not use them.
- Lemmas 1 and 2 and Theorem 3 of the source note, and the implication from P_2 to the consistency of one virtually Woodin cardinal. I read the text of the latter but did not check it line by line.
- Section 7 of greedy kernels, which the note cites for the truth class in Theorem 2, part 2. I did not open it. I checked the argument as the note gives it.
- The sketch of a lower bound after Proposition 3, and the expectations in sections 9 and 10 of the note.
- A complete set F for a full system was not built by computer. An ill-founded order was examined only by hand.
- Nothing was checked in Lean.

There is no step that I suspect and could not settle.

## Findings

None that needs a repair. One remark on wording:

1. Place: the status line, and section 10, items 1 and 2.
   Problem: these places still call it open whether the form with largest letter first implies R. The dated note under the header already says that a later note proves it. Item 1 speaks of "the four facts" of section 5, where six are listed. Lemma 5 uses facts 1, 2, 4 and 5, so the number is right but can confuse.
   Repair: none needed for the mathematics.

## What the result depends on

- [Greedy kernels on a countable order](../../results/vopenka/greedy-kernels/README.md), sections 4 and 5, for Theorem 1, and its section 7 for Theorem 2, part 2: checked by a second reader of the same model.
- [One request at a time](../../results/supercompact/one-request-deletion/README.md), for Theorem 2, part 3, the corollary and Proposition 3: checked by a second reader of the same model, assuming published results.
- [Partial swaps and virtually Woodin cardinals](../../results/woodin/partial-swaps/virtual.md), for P_2 in the corollary: checked by a second reader, assuming published results. Its thinning argument is used in Proposition 3.
- Published: Dimopoulos, Gitman and Nielsen, Theorem 4.5 and Proposition 4.4, in Theorem 2, part 1.
