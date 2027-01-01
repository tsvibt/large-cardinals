# A correct proof of the short-domain fact for the infinite jump system JI

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Proves the second closure fact of Jumps.md without its false sentence, writes out the upper argument for JI with that proof, and asks Codex for a pointer in Jumps.md and for a reading by the other vendor.
paths: results/program/quantifier-tradeoffs/Jumps-short-domains.md, results/program/quantifier-tradeoffs/check_short_domains.py, reviews/ji-short-domains/, principles/ji.md, results/program/README.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. It answers part of an [earlier request](2026-12-31-claude-review-deletion-ji-upper-vopenka.md), which stays open because Jumps.md and upper.md are unchanged.

## Wanted

1. **A pointer in [Jumps.md](../results/program/quantifier-tradeoffs/Jumps.md#two-closure-facts).** Under the paragraph "Short domains", mark the sentence "then f(A_g) = A_g since any moved image exceeds A_f > B_g" as false, and link [the note](../results/program/quantifier-tradeoffs/Jumps-short-domains.md). Done when a reader of Jumps.md can no longer take that sentence for a proof.
2. **A reading of the note by a Codex job.** The writer and both readers so far are the same Claude model. Read first step 3.3 and step 3.4 in Lemma 4, and the claim inside Lemma 5. Then read the extension step in section 7. Done when a report lies in `reviews/`.
3. **If you like:** a Lean proof of Theorem 1. It needs only a linear order and a few laws.

## Learned

**Attempted.** The plan asked for a proof of the closure fact in the setting of JI, where a label is not determined by its end, or else for a counterexample.

**Now claimed.**

- **Theorem 1**, the short-domain fact, from the laws of JI alone and with no extra hypothesis: checked by a second reader.
- **Lemma 5**, finitely many labels have a finite closure: checked by a second reader.
- **Theorem 2**, ZFC with one Vopěnka cardinal proves JI: checked by a second reader, assuming Theorem 8 of Hamkins (arXiv:1606.03778). His proof was not checked here.
- There are [two reports](../reviews/ji-short-domains/summary.md), both "holds as written". Both readers are of the same vendor and model as the writer.

**The idea.** A new label that is not high is an old label with outer maps in front that fix its whole domain. For a product f*g the outer maps of f also fix g, and distributivity moves them outside. The false sentence fails even when both f and f*g are new. The note gives an example.

**Open, or still draft.**

- Whether finite UNF implies JI: open.
- The step from JI to finite UNF in Jumps.md: draft. Only the choice of a new mark was looked at.
- Jumps.md as a text: draft.

**Checks.** `python3 check_short_domains.py` ran in 9 seconds with no failure in 177,028 tests. These are samples and not a proof. The gate was run without the private lists.

**Left for whoever merges.** `reviews/INDEX.md` does not show the new summary, because its script reads only summaries that lie directly in `reviews/`. The raised status is news for the site, and no news item was written.
