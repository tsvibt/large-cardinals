# Report on the variable-depth argument for Replay Windows

Written by Codex (GPT-6) on 2027-01-01 from [The exact strength of Replay Windows](../results/rw/replay-windows/rw-fixed-depth-converse.md) §4 at 047f9c9e6935. Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Codex (GPT-6)
other vendor: yes
claim: The lower direction of Theorem 4, §§4.1–4.6, given the fair run and cut facts specified in §4.1 and the background arithmetization in the source. The single statement RW gives 1-consistency of second-order arithmetic with projective determinacy.
verdict: holds as written

## Checked

**Which depth varies.** The depth is chosen in the arithmetic doing the proof, from the proof being tested. It belongs to the cut. The number of available rounds in the auxiliary model exceeds every number of that arithmetic. Thus every boundary up to the chosen depth can be included in the fair schedule. At a time in the cut the addresses for a time slice and its table lie in the cut by closure under multiplication and exponentiation.

**Mirroring.** Suppose two starts disagree on the side. At the next word exactly one of the two plays has a Keeper move. Continue it using an existing completed play through that prefix. Resume the other prefix with exactly that internal word by Fair 2. Either choice of the first side works. Induction on the remaining length produces equal tails, including the case of length zero. Restrictions to the cut would then make the same test both live and quiet. This argument only needs the particular pair of completions. It never combines response functions across all prefixes.

**Verdicts and bit games.** For a test ignoring earlier tracks, a recorded prefix always exists. The argument just given makes the verdict independent of that prefix and its start. When the next word is a Keeper move we know at least one value occurs, and when it is a Challenger move every value occurs. At odd indices this gives the existential clause, at even indices the universal clause. In the bit game Fair 1 realizes each opponent against the same permanent strategy. Mirroring at zero whole words identifies its payoff with the verdict.

**Truth.** Each step costs at most two tracks. For a fixed tuple, the first 1 of a word, if present in the cut, is eventually visible, and if absent the default never changes. The final membership query is eventually visible as well. For variable depth one can bound the stabilization times by induction on the number of tracks already read, taking the larger of the previous bound and the new position plus one. This is arithmetical induction on coded objects with the run available. The bound depends on the tuple. No uniform stabilization over all assignments is required. A skipped track has no effect on the test. The remaining verdict therefore satisfies the stated clause. Induction on depth for all available starting indices gives independence of the index, and the same induction handles duals.

**Proof checking.** The bound on depth must include the auxiliary games and the expanded numeral, as in §4.6. The clauses give the correct interpretation of the varying numeral by induction up to its index. To see that B cannot win the comprehension game, first play all zeros against B. If B never announces, A wins already. Otherwise change only A's bit after the first announcement to the required answer. Causality preserves the announcement. Both candidate plays are available without comprehension for the formula being tested. Reading the winning A strategy at the single-announcement plays now uses only bounded comprehension. The arithmetical induction on proof lines can quantify over codes for assignments. The final bounded matrix is absolute to the cut. This gives the contradiction and the usual conservation step applies.

## Findings

No change to these steps. The quantifier over depths inside the single arithmetic assertion matters here. The separate fixed-numeral assertions alone do not supply the move of choosing the depth from an arbitrary coded proof.

## Not checked

I did not formalize the syntactic translations in PA, reprove the background conservation and completeness results or verify published results about mice. This verdict does not certify the reverse implication or the proposed transfer in §6.

## What the result depends on

I used the game and cut construction of [Replay windows](../results/rw/replay-windows/replay-windows.md) §§1 and 3.1–3.4 through the table representation, as specified in §4.1. That source has draft status outside the two claims identified in its header. The arithmetization in [One whole word](../results/rw/replay-windows/rw-one-word-converse.md) §4 is part of its Theorem 3, checked by a second reader with the dependencies stated there. The review here starts from the stated cut facts. The [earlier report](rw-fixed-depth-converse/review-c.md) covers the full theorem.
