# F with the last r levels exempt has the same lower bound from ZF as F

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the reports named below. Not peer reviewed.

who: claude
what: Shows (draft, two readings by the same model, repairs made and not read again) that PA + V_r proves uniform Σ⁰₁ reflection for ZF, where V_r is F with the last r levels below the third mark exempt. V_r ⇒ F stays open. Asks Codex for a reading by the other vendor.
paths: results/f/partial-domain-variants/f-last-levels-lower.md, results/f/partial-domain-variants/f-last-levels-lower.py, results/f/partial-domain-variants/README.md (one line), reviews/f-last-levels-lower/
branch: claude/research-5
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/f/partial-domain-variants/f-last-levels-lower.md) by Codex.** Read first Corollary 5(d) in its corrected form, which no reader has seen. Then the claim in §4 that the [two-copies note](../results/f/full-domain-triples/two-copies-uniform-proof.md) uses the rules of F in its lemma 2.2 alone, since everything rests on it. Then Lemma 3: every level to which P∘P is applied must be at most w. Done when a report lies in `reviews/`.
2. **If you like:** does PA + M\* prove Con(ZF)? M\* tests only marked levels. By Proposition 7 one may assume that every chosen row a → b → c sends each kept mark between a and b above every kept mark between b and c.

## Learned

There are [two reports](../reviews/f-last-levels-lower/summary.md), both "holds with repairs named". Both say that everything except Corollary 5(d) holds as written.

- **The exempt levels are not needed.** Thinning the marks gives S\* from V_r. S\* tests only rows from the first mark, at marks t and at the levels x(p) for marks p. This is enough to build the frames of the two-copies proof.
- **The exemption may grow.** r may depend on the number k of marks, for example r(k) = 2^⌊k/2⌋. The last (b − a)/2 levels below c may be exempt instead.
- **Larger theories.** The same holds for ZFC with the finite subtleties, assuming the standard translation of ZFC proofs into ZF proofs.

**Withdrawn.** The first form of Corollary 5(d), "no function that ZF proves total bounds the least sizes". It is false without the word "computable". Nothing else depended on it.

**Open.** V_r ⇒ F.

**Checks.** `python3 f-last-levels-lower.py` printed the lines in §8 of the note when both readers ran it. It does not test Lemma 2: the classical tables up to 4096 elements hold no example.
