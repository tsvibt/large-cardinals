> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/README.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped, one pointer and a self-link restated, a closing line cut. Not peer reviewed.

# Exact and Cover · Research checkpoint

30 December 2026

**Further bounds, 30 December.** [Common-source Exact](source-exact.md) and [common-source Cover](source-cover.md) both follow from the regressive ω-Erdős property, below a measurable. The Cover note has the shared indiscernibles argument. An [alternative proof](source-reflection.md) explains the obstacle with actual rank embeddings. [Weaker bounds](Weaker-bounds.md) gives strict arithmetic improvements for both full Team Prices questions. The [owner comparison argument](shared-combinatorics.md) and [simultaneous partial assignments](shared-models.md) lower the cost of two restrictions of Shared. Whether one strongly compact suffices for full Shared remains open here.

**Updated strength assessment.** Read [Strength.md](Strength.md) first for bounds. A new paper argument proves separated Rank Exact at order $n$ from an $(n+1)$-subtle cardinal. The main Exact and Cover family lies between consistency and arithmetical 1-consistency of ZFC with the finite-subtlety scheme. The older compactness upper bounds below are historical. The same note treats crossed matchings, the Team Prices restriction with visible failures and hidden successes, and what remains open for full Team Prices.

Start with [ordinary ranks](Rank-Exact-Cover.md), §1 for the complete statement. §2 gives the local coloring lemma and a consequence of the return. §§3–5 give the reduction and the large-cardinal upper bounds. The last section includes a control from a measurable and executable Python checks of the finite conversion.

## What the proofs claim

* [Return maps](Return-maps.md) gives the original pair, their controls and the connection to Friedman's lower bound.
* [Supported colorings](Exact-Cover-simplified.md) gives a PA-equivalent simultaneous form. Its stronger literal-copy variants have separate upper proofs.
* [Pointed faces](pointed-faces.md) replaces rows by flags and gives a two-way reduction over PA.
* [Ordinary ranks](Rank-Exact-Cover.md) removes pointers and free map data. Rank Exact implies Exact and Rank Cover implies Cover over PA. A supercompact cardinal suffices for Rank Exact, a strongly compact cardinal for Rank Cover.

These are paper arguments. The reverse implications from the originals to the rank versions and a separation of the two versions remain open. The newer upper bound rules out compactness-level consistency lower bounds under the corresponding consistency assumptions. The conversion checks test just the finite gap-filling construction.

## Next questions

Can locality be replaced by a familiar combinatorial property? Can the rank construction be recovered from the original pair? How much strength survives if ranks cease to act in the same complex as the copied faces? For the tests to apply, read the [rules for searching and simplifying](../../../method/search-rules.md) and the [criteria](../../../method/criteria.md).

## Follow-up · 30 December 2026

The sections above describe the first stage of the work. For the work that followed it, start with these notes.

* [One rank expression](One-rank-expression.md) introduces Bids and Selectors. The paper reductions over PA run from Rank to Selectors to Bids to the original principles. Giving one expression at a time is equivalent to requiring one board for all expressions up to the given depth. Separation also gives a converse for Selectors. Small finite checks of the expression translation are described near the end.
* [Two games](rank-games.md) gives a price audit and a losing-price interpretation on each individual Rank board, with a reason the witness bound matters.
* [Team prices](team-prices.md) takes a separate route via pairwise compatible offers. The private control studies what happens when later offers cannot inspect earlier failed teams.

These are paper drafts. There was no Lean development in this investigation. The implications in the first item leave the unrestricted converse open.

### Earlier alternatives and controls

* [Bids on overlapping groups](Overlapping-groups.md) is the corrected precursor of Team Prices.
* [Copying jumps in blocks](Block-jumps.md) studies an algebraic alternative with a higher sufficient hypothesis.
* [Every subset is a copy](common-source.md) replaces the regularity clause with additional copies. Its upper hypothesis is stronger.
* [Crossed matchings](crossed-matchings.md) is an early candidate. Read the final measurable upper argument before pursuing it.
