> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/RAW.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: none. Not peer reviewed.

# Definable signs on a growing domain from F

The main result is [fair_in_model](Cardinals/Triples/RawFair.lean) in
`Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw`.
For a schedule that need not be fair, use [growing_in_model](Cardinals/Triples/RawLimit.lean).
[Active.extend](Cardinals/Triples/RawExtend.lean) handles adding a formula record.
All three use the original F.

## Exact scope

Work in any model V of PA satisfying F. Fix an arithmetically definable binary
relation R, an internal formula budget N, numerals 0 through s, and m prior
records. A history P supplies a code P(d) for each possible compiler width
parameter d. The hypothesis `∀ d, RequestsAt N s m d (P d)` says that the
formulas fit the budget and refer only to those numerals and earlier records.
Only P(D) is used once D is chosen. Neither m nor N needs to be standard.

Put a = s + 1 + m. A request x consists of a set-language formula code c, an
arity n and an address array. Legality at t names means c + n ≤ N, the
internal syntax check succeeds, and all addresses read by zget are below t.
A token pairs x with 0 for positive or a nonzero tag for negative. An internal
set S of tokens makes a simultaneous request. A new address may name an
already named label. Distinctness is not part of the construction.

Given any arithmetic template H(r,i,v) returning a token set, the theorem
produces D, an arithmetic sequence f of reference frames and **one** arithmetic
predicate B on requests. Parameters are allowed in the definitions.

* At every internal time i there are a + i names. For any height demand h
  and reserve demand k a single realized trial with the prescribed history
  meets both. On that page, for every legal x on those names, the positive
  token holds iff B(x), and the negative token holds iff ¬B(x). There is no
  further bound on x. The remaining path has length blocks(height,k+1).
* At stage i the requested set can depend on i and f(i). Its tokens can
  refer to the new address a + i. [Progress.meets](Cardinals/Triples/RawRun.lean)
  says f(i+1) satisfies the entire request iff the joint extension with
  the old decisions is open, meaning realizable at all size demands.
  If it fails the name count still increases.
* For any template index r and lower bound l, the stage i = pair(r,l) is
  at least l. Either every sign of H(r,i,f(i)) agrees with B, or a single
  pair of bounds excludes every assignment of the new address on every
  sufficiently large realization retaining the old decisions. The exclusion
  is relative to that stage. In particular a requirement that always has
  an open extension when scheduled succeeds.

The choices and induction take place over V. The construction fixes N for
the entire sequence. It does not claim a satisfaction predicate for all
formulas or that every externally specified demand is dense.

## How the proof works

1. [RawCert](Cardinals/Triples/RawCert.lean) checks numerical data for the
   actual label and tuple frames and the packed compiler. The raw geometry,
   enumeration, transport and atomic tests expose the varying trial as a
   parameter. Soundness recovers the ordered compiler. [RawSupply](Cardinals/Triples/RawSupply.lean)
   gives certificates above a threshold. Full-height trials with one D suffice.
2. [RawCondition](Cardinals/Triples/RawCondition.lean) reduces arithmetic
   recognition of trial room to a numerical test on well-formed pages.
   The retained ledger is checked using [RawLedger](Cardinals/Triples/RawLedger.lean).
   [RawJoint](Cardinals/Triples/RawJoint.lean) supplies open initial pages from F.
   This discharges the recognition assumption of [NamedPlan](Cardinals/Triples/NamedPlan.lean)
   on the restricted trials used in the proof.
3. [RawClip](Cardinals/Triples/RawClip.lean) replaces an argument array by
   the graph of its first D + 1 + n entries. This is bounded uniformly in
   D, N and the name count. The compiled test is unchanged on every frame
   of that width. Hence one bounded common realization fixes the answers
   on **all** legal codes. [RawComplete](Cardinals/Triples/RawComplete.lean)
   uses it as an arithmetic reference. [RawSeal](Cardinals/Triples/RawSeal.lean)
   retains the selected signs under transport. Exclusion on a long enough
   path recovers the reverse implications.
4. [RawSeek](Cardinals/Triples/RawSeek.lean) proves the witness dichotomy.
   The identity action ensures a condition on a realized page cannot use
   an arbitrary unused tail of the name array. [RawStep](Cardinals/Triples/RawStep.lean)
   proves the exact compression equivalence. To search again, keep the
   original history and a current reference. An enlarged active reference
   that agrees on earlier signs and satisfies S recovers the old conditions
   and S on arbitrarily large trials. This is why erasing the intermediate
   witness conditions is sound.
5. [RawLive](Cardinals/Triples/RawLive.lean) gives one arithmetic test in
   the varying name count and reference. [RawPick](Cardinals/Triples/RawPick.lean)
   selects the least admissible next code. [RawRun](Cardinals/Triples/RawRun.lean)
   proves stability over arbitrary internal intervals by PA induction.
   Compare any two stages at their sum. This justifies defining B(x) by
   existence of a stage with its positive token.

## Adding a record

[Active.extend](Cardinals/Triples/RawExtend.lean) works for any active
condition and a legal formula with addressed parameters. It gives an
internal set S coding a binary relation on the old names and an enlarged
active reference agreeing with the old one. [Table](Cardinals/Triples/RawTable.lean)
quantifies over every realization of the saved condition and every pair of
reading paths. Membership of the address pair in S determines the compiler
bit at the source and the literal row at the reading column, with the opposite
bit and row excluded. The old reference already fixes the answer before
the record is installed. One actual realization suffices to code the set.

This step is repeatable in Lean. The internal iteration above grows the name
array while keeping the record history fixed. It does not yet iterate an
adaptive sequence of record insertions inside a nonstandard model.

## Further results

[Uniform separation](CLAUSES.md) proves both quantifier clauses, the
assignment padding law and negation for bounded internal syntax. It uses
one temporary record to transfer the existence of a separating set. The
same method gives transitive sets containing pairs. The broader task of
iterating arbitrary permanent record insertions remains open.

## Verification

Use the pinned Lean 4.37.1 project setup in [README](README.md#run-it).
Run `bash check-raw.sh --replay` for the new modules. The script builds
with warnings as errors, checks transitive axiom dependencies and invokes
the Lean kernel checker. Run `bash check.sh` for the aggregate build,
examples and project audit. The focused audit accepts only propext,
Classical.choice and Quot.sound.
