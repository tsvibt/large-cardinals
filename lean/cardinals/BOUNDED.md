> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/BOUNDED.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 2 links remapped, 1 private link removed, remarks on build runs and branches restated or cut. Not peer reviewed.

# Bounded arithmetic in the F lower bound

The [previous reduction](ROWS.md) took the comparison of one bounded verification matrix as an input. [Arithmetic.transfer](Cardinals/Triples/BoundedTransfer.lean) now proves agreement for both truth values of any fixed bounded formula, given supported arithmetic on names and a search for each quantifier body. [Backend.downward](Cardinals/Triples/BoundedApplication.lean) instantiates those searches on ground trials. It gives downward transfer for a fixed unary Σ₁ predicate, including the partial truth predicate used in reflection.

**The lower bound is still conditional.** [lower_of_bounded](Cardinals/Triples/BoundedLower.lean) proves that `InterpretsBounded` suffices for $\mathrm{PA}\vdash F\to\mathrm{rfn}$. The [target](REFLECTION.md) concerns arithmetic reflection for all finite numbers of blocks of iterated ineffability. Constructing the whole interpretation from F remains open.

Import `Cardinals.Triples.BoundedApplication` and open `Cardinals.Triples.Selection`. The starting point is the row integration in [ROWS.md](ROWS.md). The mathematical reference is [step 3 of the lower audit](../../results/f/full-domain-triples/reports/F-lower-bound-audit.md).

## Why one name suffices

Let $M$ be the source PA model, $V$ the presented set model, $N=\omega^V$ and $j:M\to N$ the initial embedding from [assignments](ASSIGNMENTS.md). A name $i$ for $x$ in $N$ has a value $v_w(i)$ in $M$ depending on the trial $w$. A supported property holds on all sufficiently tall and long trials realizing some internally finite set of selected tokens. Two supports combine by union.

For $\exists z<t\,\psi(z)$, pick a name for the value of $t$ in $N$. On a trial let $b$ be the value of that name and $e$ the vector of parameter values. Use the following arithmetic test on a proposed output $i$.

$$
 i\le b\quad\land\quad
 \big((\exists z<b\ B_\psi(z,e))\ \longrightarrow\ i<b\land B_\psi(i,e)\big).
$$

Here $B_\psi$ evaluates the quoted body by bounded satisfaction in $M$. If the search fails, $i=b$ works, even for $b=0$. Otherwise every possible witness is present because the bound is present and the numerical domain is an initial segment. [BoundedPick](Cardinals/Triples/BoundedPick.lean) proves totality and [BoundedSlots](Cardinals/Triples/BoundedSlots.lean) implements the test at rank zero. Only entries of a tuple must be present.

- When $N$ has a witness, use its name and combine the supports for the term, strict comparison and the body.
- When $N$ has no witness, select one name for the search output **before** invoking the induction hypothesis. On the resulting common trial, any witness in $M$ would force the value of that particular name to witness the body below the bound. This contradicts agreement for the named instance.
- For a universal quantifier, search for a counterexample. Conjunction and disjunction combine two supports.

This is the argument in [BoundedQuantifier](Cardinals/Triples/BoundedQuantifier.lean). It avoids combining a potentially external infinity of supports. [BoundedTerms](Cardinals/Triples/BoundedTerms.lean) handles zero, one, addition and multiplication. [BoundedReadback](Cardinals/Triples/BoundedReadback.lean) applies the comparison to the fixed prenex matrix of [RowKernel](Cardinals/Triples/RowKernel.lean). The syntax induction is external on a standard formula. Its arguments, the original sentence code and its proof code may all be nonstandard. A witness in $N$ need not belong to the image of $j$.

## Ground implementation

[BoundedRequest](Cardinals/Triples/BoundedRequest.lean) uses the existing fair record schedule. A single name must work at every height and length, while the output value can depend on the trial.

1. [BoundedStore](Cardinals/Triples/BoundedStore.lean) keeps the six ground fields and splits the free payload into an opaque part and a numerical array. The opaque part is a pair of the current column and arbitrary remaining data. For a condition coded by $g$, every token $p\in g$ has $p<g$. The fresh slot is $g$. PA array choice copies all entries below it in one step. The table, height, length and opaque data stay fixed.
2. [BoundedColumns](Cardinals/Triples/BoundedColumns.lean) and [BoundedPresent](Cardinals/Triples/BoundedPresent.lean) prove uniform arithmetic definitions of the column, edge, chain and presence tests while the table itself varies. At a valid ground trial the decoder agrees exactly with `Code.Internal.Present`. [GroundCode.seed](Cardinals/Triples/BoundedApplication.lean) puts a supported column in the payload. Given F in $M$, `declarations_open` proves openness of declarations through the initial numerical reserve. This last lemma concerns the declarations alone.
3. [BoundedToken](Cardinals/Triples/BoundedToken.lean) checks all vector entries by lookup. [BoundedSyntax](Cardinals/Triples/BoundedSyntax.lean) and [BoundedProgram](Cardinals/Triples/BoundedProgram.lean) add two record tags and preserve the rules for other requests. Each search needs the parameter declarations and the bound declaration. Its package is the output declaration and one search token.
4. [BoundedGround](Cardinals/Triples/BoundedGround.lean), [BoundedInstall](Cardinals/Triples/BoundedInstall.lean) and [BoundedDispatch](Cardinals/Triples/BoundedDispatch.lean) verify the read and write operations. `GroundCode.backend` takes three distinct reserved tags, an arithmetic decoder for the remaining tokens and a proof of locality. A token $p$ must be preserved by changes confined to numerical entries above $p$. The other data in the payload are unrestricted. The numerical tests themselves satisfy locality.

Use `Backend.select` for search outputs, even at a nonstandard bounded test code. Use `Backend.localArithmetic` to supply **all** the required searches to the lower reduction. Use the extended program from the start. Extending a program can change its selected history.

## Where the operations come from

[BoundedNames](Cardinals/Triples/BoundedNames.lean) and [BoundedLabels](Cardinals/Triples/BoundedLabels.lean) derive comparison in both directions from positive equality and strict order on bottom labels. They use the earlier proof that distinct bottom labels survive the quotient.

For each fixed second operand, the extra records concern the binary graph of a **trial** operation. [BoundedDecisions](Cardinals/Triples/BoundedDecisions.lean) reduces support to selection of an equation token by a two-way numerical decision. [BoundedRecords](Cardinals/Triples/BoundedRecords.lean) takes one representative of $\omega\times\omega$ and filters its literal members by the selected token on the two coordinates. Support transfers between equal representatives. The row therefore defines a relation on the set quotient.

[BoundedGraphs](Cardinals/Triples/BoundedGraphs.lean) uses induction inside $V$ on that definable relation, first with the graph of addition and then with the graph of multiplication. Neither totality nor agreement with the interpreted operations is a field of the record hypothesis. [BoundedRows](Cardinals/Triples/BoundedRows.lean) combines these arguments with the search construction. The optional direct row proof still assumes Choice.

## Subsequent work

The [numerical order handoff](NUMERICAL-ORDER.md) gives the current status. The [signed decisions](Cardinals/Triples/Numeric.lean) and [strict ascent](Cardinals/Triples/Rise.lean) now give the bottom order. [Tagged names](Cardinals/Triples/RiseNames.lean) keep the numerical slots separate from positive codes. The [unary filter argument](Cardinals/Triples/UnaryTokens.lean) replaces the two ordered-pair filters on the new route. The original graph argument above remains available.

The next task is constructing the positive recording operations in the joint language. The [new reduction](Cardinals/Triples/RiseReflection.lean) also needs the compiler, the two-cutoff comparison, a route to Choice and the local block entry, successor and terminal checks.

## Checks and project fit

Run `LEAN_NUM_THREADS=2 bash check.sh --replay` as described in the [build notes](REFLECTION.md#building). See the [latest check and proof inventory](TRIPLES.md#verification-and-decision).

**Continue.** The [complete finite statement and four-mark example](TRIPLES.md#the-finite-question) are unchanged. Interval survival lets the proof keep earlier columns available and obtain numerical initial segments. The bounded searches use only the proof's trial payload and the selected history. They add no conditions on the table. The [project criteria](../../method/criteria.md) still require independent work on direct constructions, priority and strict comparison with LT.
