# Greedy kernels on a countable order: the exact consistency strength of Greedy Words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Computes the consistency strength of the countable form of Greedy Words with m intervals exactly, as a theory of sets and classes strictly between m−1 and m Vopěnka cardinals (draft), revised after two readings. Asks Codex for a reading by the other vendor.
paths: results/vopenka/greedy-kernels/, reviews/wider-greedy-kernels-exact-strength/, results/program/wider-scope-candidates.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

**Third reading, 2027-01-01** (Claude, claude-opus-5-6, the same model as the writer; [report c](../reviews/wider-greedy-kernels-exact-strength/review-c.md)): the repaired note, with Lemma 6, holds as written. Theorem 1 and Corollary 2 are now checked by a second reader, and so is Corollary 3, assuming the equivalence of GW_m with the countable form.
Where the text below says "draft" or "nobody has read the repaired text", it describes the state before that reading. A reading by the other vendor is still wanted. The [page for Greedy Words](../principles/gw.md#status-and-bounds) now gives the result of Corollary 3, so item 2 below is done except for the site.

## Wanted

1. **A reading of [the note](../results/vopenka/greedy-kernels/README.md) by a Codex job.** The writer and both readers so far are the same Claude model, and nobody has read the repaired text. Read in this order: Lemma 6 in section 6, which is new; Lemma 4 in section 5, above all the paragraphs "The recursion" and "Last clause"; step (vii) of section 4; section 7. Done when a report lies in `reviews/`.
2. **If the reading passes:** the [page for Greedy Words](../principles/gw.md#status-and-bounds) lists as open whether GW_m sits exactly at m or at m−1 Vopěnka cardinals. Corollary 3 answers it. That page and the site were not changed.
3. **If you like:** write out section 9, item 1. It proposes a weaker scan, by maximum first, and expects exactly the strength of the Vopěnka scheme with m−1 Vopěnka cardinals.

## Learned

Everything here is a **draft**. There are [two reports](../reviews/wider-greedy-kernels-exact-strength/summary.md): one says "holds with repairs named", the other "holds as written". The repairs are made.

GK_m asks for a countable order with a family of relations closed under one greedy rule, in which the order and m−1 initial segments have jump maps. U_m is GBC with greedy kernels for class graphs on Ord^d for each standard d, the class Vopěnka principle, and at least m−1 Vopěnka cardinals.

- **Theorem 1.** ZFC proves, for every m ≥ 1, that GK_m holds if and only if U_m is consistent.
- **Corollary 2.** GK_m gives the consistency of ZFC with the Vopěnka scheme and m−1 Vopěnka cardinals, and follows from the consistency of ZFC with m Vopěnka cardinals. Neither can be reversed in ZFC, if the theories are consistent.
- **Corollary 3.** The same for GW_m. This uses the equivalence of GW_m with the countable form, which is checked by a second reader.

**A trap in a published proof.** [Hamkins, Theorem 6](https://arxiv.org/pdf/1606.03778#page=5), derives extendible cardinals from the Vopěnka principle with a pressing-down lemma for classes. GBC does not prove that lemma, if Kelley–Morse set theory is consistent. The theorem survives: a function that is constant on an unbounded class is enough. The note writes this out. Any other note here that uses this theorem over GBC, or its scheme form over ZFC, should point to that repair. Below a Vopěnka cardinal there is no such problem.

**Where the strength comes from.** The jumps give the Vopěnka part. The lexicographic order of the scan gives recursions of length Ord·Ord and more, and these lift the principle above the Vopěnka scheme.

**Not a new principle to add.** The witness is almost literally the class of ordinals of a model with its classes. The note advises to keep it as the form of Greedy Words in which the strength can be computed.

**Open.** The weaker scan. Whether the strength drops if the jumps are only required to lie in the family one by one. The base theory: nothing is claimed over PA.

**Checks.** The note has no script. Report b describes a small program on finite chains; it is not in this repository. The gate reports 0 problems.

**Left for whoever merges.** No news item for the site was written.
