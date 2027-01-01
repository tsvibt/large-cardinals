> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/SAVED-RECORDS.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 2 private links removed, remarks on build runs and branches restated or cut, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# Saved parameters and an existential record from F

[Common.uniform](Cardinals/Triples/SavedUniform.lean) is the end-to-end theorem. Fix a PA model satisfying F, an arithmetically definable binary relation $R$ in it, a height $h\ge 6$ and an input bound $n$. All three numerical inputs and the bound can be nonstandard. The formula is

$$
\varphi_R(k,x,y)\quad\equiv\quad \exists b\; (R(k,b)\land R(x,b)\land R(y,b)).
$$

There is one trial with an installation column $T$ and a later observation column $W$. Every number through $n$ has a fully qualified representative at $T$ that stays a representative at $W$. For each $k\le n$ there is a single fully qualified record $i_k$ at $T$, with a saved representative of $k$. For every $x,y\le n$ and **every** pair $u,v$ representing them at $T$, write $e$ for extension to $W$. The record remains qualified and the two raw row tests satisfy

$$
\begin{aligned}
\operatorname{pos}_W(e(i_k),e(u),e(v)) &\iff \varphi_R(k,x,y),\\
\operatorname{neg}_W(e(i_k),e(u),e(v)) &\iff \neg\varphi_R(k,x,y).
\end{aligned}
$$

The choice of $i_k$ precedes the choice of $x,y,u,v$. The existential ranges over the entire arithmetic model. For example, with $R(a,b)$ given by $b=a+1$, the input $(n,n,n)$ has its unique witness strictly above the input range.

[Common.separate](Cardinals/Triples/SavedSeparate.lean) gives a check that distinct parameters can force distinct records in one trial. Take $R$ to be equality and ask each row about $(x,x)$. The positive answer is equivalent to $k=x$, and the negative answer to $k\ne x$. Thus the observation labels chosen for $k\le n$ are pairwise distinct. The choice function here is external. The proof does not assert an internally coded list of all the chosen labels.

## Where the quantifier enters

1. [SavedMatrix](Cardinals/Triples/SavedMatrix.lean) defines the three conjuncts on the assignment $((q,(u,v)),z)$. Each conjunct checks for numerical labels and applies $R$ to their values. The matrix is invariant under live actions on valid assignments.
2. [SavedBinder](Cardinals/Triples/SavedBinder.lean) applies the existing `Signs.existential` to a rank-two literal and obtains rank four. Its guard permits every valid label. The matrix itself forces a successful witness to be numerical. [SavedProgram](Cardinals/Triples/SavedProgram.lean) proves safety with cost $m=2$ and monotonicity in the two query slots.
3. A visible witness forces the [positive sign](Cardinals/Triples/SavedWitness.lean) by transporting it to any purported denial. If no numerical witness exists, [the negative proof](Cardinals/Triples/SavedAbsent.lean) rules out every candidate on every allowed image by recovering its numerical field. [Safety](Cardinals/Triples/SavedDecision.lean) prevents both signs from holding together.
4. [SavedBound](Cardinals/Triples/SavedBound.lean) uses PA induction on the codes of triples. When a triple has a witness, increase the running bound to include one. Otherwise keep the old bound. This supplies $s\ge n$ simultaneously for all triples through $n$. The construction uses F at support $s$. The table predicate itself never consults this witness bound.
5. [SavedModel](Cardinals/Triples/SavedModel.lean) obtains the columns and representatives from `seed_in_model`. [SavedReadback](Cardinals/Triples/SavedReadback.lean) connects the formula signs at $T$ to the two actual row tests at $W$.

## The reusable construction

[Job](Cardinals/Triples/SavedJob.lean) takes a trial, arbitrary parameter slots, rank $2\le r<h$, and signed tests on the parameters and one fresh pair of labels. [Program](Cardinals/Triples/SavedRequest.lean) asks for the base column, a parameter test, a context, safety at cost $m$, a proof that the intended inputs satisfy the context, and monotonicity of both signs under the prior comparison on the pair. It uses the plain filter of the arithmetic trial.

[Job.obtain_label](Cardinals/Triples/SavedLabel.lean) starts from an available $X$, three edges $X\to O\to A\to S$, and a valid parameter passing its test at $O$. A chain of $2m+4$ edges from $S$ to $T$ installs one record. The construction supplies the following data.

- The [header](Cardinals/Triples/SavedHeader.lean) holds a short public prefix, two full-height cuts and the parameter at the first cut. The full cuts are internal to the construction. Only the short prefix consumes the tag-6 metadata budget. The [normalized action](Cardinals/Triples/SavedCompose.lean) composes literally, including the parameter. [Current](Cardinals/Triples/SavedCurrent.lean) retrieves its value at the present time.
- [SavedPredicate](Cardinals/Triples/SavedPredicate.lean) makes the fixing cutoff in the one-pair test vary with the header. [SavedObservations](Cardinals/Triples/SavedObservations.lean) proves finite comprehension for the table. At a key $(x,r,s)$, a mark asks for a rank-two column whose first two coordinates tie $x,r$ and whose final coordinate is at most $s$. [Job.mark_iff](Cardinals/Triples/SavedWrites.lean) recovers the exact test at an actual query column by raising the final coordinate. Tag 2 uses the negative formula test and tag 3 the positive one.
- [Job.fields](Cardinals/Triples/SavedFields.lean) proves the source and layout obligations, including transport, increase and rollback. [Job.begin_record](Cardinals/Triples/SavedBegin.lean) produces the valid header and the saved past from the actual columns.

There are two different conclusions about time. At $T$, [Job.exclusions](Cardinals/Triples/SavedResult.lean) uses $m+1$ future edges to exclude a raw rejection when the positive sign holds and a raw hit when the negative sign holds. This alone gives no equivalence with a current hit.

[Job.delivery](Cardinals/Triples/SavedDelivery.lean) uses $m+1$ edges from $T$ to $W$ and a further $m+1$ edges from $W$. For any qualified pair in range, a sign at $T$ gives the corresponding raw hit at $W$ and excludes the opposite raw hit there. The [delay lemma](Cardinals/Triples/SavedDelay.lean) applies one-pair forwarding for the hit and passes the opposing test to $W$ for the backward clash. When the signs are exhaustive this yields both biconditionals. The common-witness example uses eight installation edges and two paths of three edges each.

## Scope and next step

The rank in the general construction is internal. The concrete example uses a fixed syntactic shape and a supplied arithmetic relation. It uses the signed binder directly. The arithmetic definability of the existential itself would also permit treating each fixed parameter as a new binary primitive, but doing so would skip the saved parameter and the binder.

The [common array of formula records](PRIOR.md) now feeds uniformly compiled signed tests and assignment slots into `Job.Program` for the arithmetic and predecessor language, including the context and monotonicity proofs. The [history and selection argument](ONE-PAIR.md#8-formalization-handoff) needs simultaneous requests, including the interpretation of names and membership. This work leaves `Rise.Builds` and the proposed reflection lower bounds open.

## Verification

Declarations are in `Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord`. After the [project setup](README.md#run-it), run `bash check-saved.sh --replay`. [SavedAudit.lean](SavedAudit.lean) rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

The source reports one build run on the proof revision. All 43 new modules built with warnings treated as errors and passed kernel replay. The focused audit checked 8,260 declarations. The full build and examples passed, and the project audit checked 10,649 declarations.
