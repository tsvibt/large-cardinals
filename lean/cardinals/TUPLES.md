> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/TUPLES.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 2 private links removed, remarks on build runs and branches restated or cut, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# Interpreting internal programs on the label enumeration

**What is proved.** For every internal cutoff $N$ in a model of PA there is a height bound. Above it, one numerical program covers every internal set-language semiformula code $c$ at every depth $n$ with $c+n\le N$. The label domain can be chosen **after** the height. This matters because the row checks inspect available columns at that height. The construction gives assignment frames, qualification, both signed answers and both denials. It proves the two incompatibilities at the required chain length.

[Cell.compile_predecessor](Cardinals/Triples/TuplePredecessor.lean) uses the actual predecessor relation of [§7](ONE-PAIR.md) on the entire screened label domain. The other binary primitive still has to satisfy the two local exclusions. [Cell.compile_auxiliary](Cardinals/Triples/TupleArithmetic.lean) supplies it for any arithmetic binary relation on bottom arguments, with a negative answer whenever either argument is positive. For example one may take equality of numbers. This gives a fully specified two-relation program on the whole domain. Tag 0 then means numerical equality, and tag 1 means literal predecessor. Neither tag by itself implements the well-founded quotient.

**Scope.** These are theorems about trials and programs. The established reduction is $\mathrm{PA}\vdash F\to C$. The implications to [uniform arithmetic reflection](CHOICE-FREE.md) for $Z$ and $ZF$ still need the construction in `Rise.Builds`. In particular, an admission test proves something about every label that passes it. Existence of a positive label encoding each requested formula needs another proof.

The namespace below is `Cardinals.Triples.Code.Internal.MatrixPA.Tuples`.

## How to use the compiler

[compile_domains](Cardinals/Triples/TupleTrial.lean) works with any bounded domain $L$ of slots on the trial, any unary qualification $E$ of rank at most six, and two signed binary relations of rank two. The trial has a valid table, and the base column starts at its specified base. For either relation, on available columns with a successor and on qualified pairs, the two readings cannot both hold and neither can their two denials. These are the hypotheses called `Safe` at cost one. [compile_on](Cardinals/Triples/TupleTrial.lean) fixes the domain in advance.

The result gives a single bank $b$ and free-variable bound $D$. The program's world is the original trial, its cutoff is $N$ and its height is the one requested. The two conclusions concern the same program.

* [LiteralLaw](Cardinals/Triples/TupleLiterals.lean) identifies output 11 for a relation with its supplied positive test at the values of its two arguments, and output 12 with the supplied negative test. A negated atom reverses these tests. The equivalences need only a valid tuple on a column of the assigned rank. They do not require qualification or a long chain.
* [Verified](Cardinals/Triples/TupleTrial.lean) applies simultaneously to all the indicated internal formulas. At a valid, qualified tuple on an available column with the required chain, neither 11 and 12 nor 13 and 14 can both hold. Turning these exclusions into selected truth requires the joint request argument.

[Room.six](Cardinals/Triples/SyntaxPrimitive.lean) explains why a rank-six qualification fits the old compiler. A quantified formula has a nonzero body code $u<c$. The allowance at $u$ already covers the rank at code zero, hence is at least two. The allowance at $c$ covers the charge at $u$, hence is at least six. This uses the existing schedule without increasing the trial height. The qualification test applies to the fresh variable, and the context retains qualification of every older variable.

## From syntax to tuples

A tuple of length $m$ ends in zero after $m$ left projections. Its coordinate $i<m$ is the right projection after $i$ left projections. [Lookup](Cardinals/Triples/TupleLookup.lean) and [transport](Cardinals/Triples/TupleMap.lean) use arithmetic induction, including for nonstandard lengths. [domain_next](Cardinals/Triples/TupleDomain.lean) identifies the slot system at $m+1$ with the product of the system at $m$ and $L$, including the transport function. [frames](Cardinals/Triples/TupleFrames.lean) collects all the required frames into an array.

At depth $n$ the width is $D+1+n$. Bound variable $i$ uses position $i$ and free variable $j$ uses $j+n$. [enough](Cardinals/Triples/TupleTerms.lean) bounds both entries of all atomic payloads up to $N$. When $a$ becomes $\langle a,x\rangle$, bound position zero becomes $x$, old bound positions move up by one, and the parameters keep their values. `Matches.args` identifies the two argument values with [assignment semantics](ASSIGNMENTS.md). [populate](Cardinals/Triples/TupleFill.lean) constructs a tuple from arithmetic realizations of the names.

[Projection.denial](Cardinals/Triples/TuplePull.lean) proves that denial commutes with extracting the arguments. Transport commutes with projection, so a failure witness uses the same action and image column on either side. [Uniform finite parts](Cardinals/Triples/TupleTables.lean) turn arithmetic families of tests into bit tables. [Fields](Cardinals/Triples/TupleFields.lean) use the current frame for contexts and literals and the next frame for a binder guard. [Relation decoding](Cardinals/Triples/TupleAtoms.lean) and [assembly](Cardinals/Triples/TuplePrimitives.lean) supply the compiler's primitive input.

## Qualification and both row checks

The [screen](Cardinals/Triples/TupleFilter.lean) adds two checks to the [enumeration](LABELS.md) of positive labels. An input pair strictly below the candidate boundary is looked up in the earlier part of the enumeration at that time. Both hits are forbidden on a qualified triple at an available column admitting a successor. Both denials are forbidden already at the available column. `Row.independent` proves that the checks on given codes are unchanged when the admission filter changes. The evaluations use the candidate fields and the action on codes. This does not identify the domains obtained with different filters.

[Row.enforced](Cardinals/Triples/TupleChecked.lean) recovers the two checks from admission. Outside the boundary, the fixed negative answer holds and its denial fails at the identity. The same reasoning covers a bottom first label. [Row.coordinates](Cardinals/Triples/TupleRows.lean) lifts the result to any three in-range assignment coordinates, including repeated positions.

[Cell.Shape](Cardinals/Triples/TupleSpine.lean) uses tag 6 for the stored prefix of a positive cell. Tag 5 records its first coordinate, and tag 4 is the boundary. The top is strictly above the base. The prefix is a column, its endpoint is tied to the top, and its coordinates transform up to ties under every live action. [Cell.transfer](Cardinals/Triples/TupleEligible.lean) transports a position witness through these ties, allowing the last query coordinate to increase. For $k=5$ this gives the required rank-six eligibility.

[Cell.guard](Cardinals/Triples/TupleQualified.lean) conjoins low qualification $KS_1\land S_2$ and eligibility. The latter is automatic at the bottom, where both low tests also hold. The positive-label screen uses precisely this predicate. `Cell.triples` proves the exclusions for the actual reading on tuples governed by that guard. `Cell.compile_cells` supplies the same guard to the compiler, including at each binder.

## From a ternary reading to the predecessor relation

For a child $x$ and parent $y$ the [predecessor](Cardinals/Triples/TuplePredecessor.lean) has the following exact clauses.

| Parent | Positive test | Negative test |
| --- | --- | --- |
| Bottom | $x$ is bottom and its numerical value is less than that of $y$ | The complement of that numerical condition |
| Positive | $R^+(y,z,x)$ | $R^-(y,z,x)$ |

Here $z$ is the current label for zero. [zero_at](Cardinals/Triples/TupleZero.lean) constructs it uniquely at every available start using the empty support chain. Its index can vary across columns. [Substitution](Cardinals/Triples/TupleSubstitute.lean) transports it together with the two arguments. If the binary test is denied, a violation of the corresponding ternary denial would give a violation of the binary denial using that pushed zero. This is `deny_at_zero`. It allows `predecessor_safe` to use the two row checks with no further sign assumptions.

For example, suppose the two addressed variables denote admitted bottom labels with stored values 2 and 5, in that order. For an in-range positive predecessor literal on a valid assignment at the required column rank, output 11 holds and 12 fails. For its negation these values switch. In this case the result follows directly from `LiteralLaw` and `Cell.numerical`, even at a column where a separate label for zero has not been supplied. For a positive parent the corresponding calculation uses `Cell.reads_at` and requires a zero label.

On the [bottom subdomain](Cardinals/Triples/TupleGround.lean) alone, [Numeric.bottom](Cardinals/Triples/TupleNumeric.lean) already supplies both primitives by numerical equality and strict order. [Numeric.realize](Cardinals/Triples/TupleRealize.lean) constructs a unique physical tuple for an assignment whose $n$ bound values and first $D+1$ free values are present. Its field 5 values recover the requested numbers.

## Next proof obligations

1. The [positive-record proof](RECORDS.md) now constructs the flags, proves admission from the unflagged field laws and connects a saved formula request to the qualified label and its later queries. The [saved-parameter construction](SAVED-RECORDS.md) supplies the source, the action on tied representatives, the metadata bound and the table equation for signed programs on a plain trial. The [common array](PRIOR.md) now instantiates [Job.Program](Cardinals/Triples/SavedRequest.lean) for all in-range arithmetic and predecessor formulas. Extend the construction to successive requests with the past retained.
2. Finish the equality-free auxiliary language, including its cells, full ternary reading atoms and arithmetic graphs. Build the simultaneous row requests and fresh witnesses on one selected history. Show that rejection rules out a raw reading. Prove the induction and substitution laws for that history.
3. Expand set equality by coded bisimulation, membership by matching a literal predecessor, and restrict quantifiers to well-founded labels. Relate the result to the graph interpretation and the bounded arithmetic tests. The segment and range comparison needed for Replacement is additional work.

This continues the adaptation of Boyang Hu's [matrix programs](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixProgram.lean) and [binder calculations](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixBinder.lean) to the PA model and trial conventions here. These modules import no Hu source and take no LT assumption. The closest set-theoretic comparison is [Hu §6.1](https://hexagonmath.org/pdf/2612.03816v1), with the adaptation to F detailed in the [one-pair argument](ONE-PAIR.md).

## The finite question

For every $k$ seek a nonempty finite algebra with $e*x=x$, $x*e=e$ and $x*(y*z)=(x*y)*(x*z)$. With $L_x(y)=x*y$, require $x\le y$ defined by $L_x^3(y)=e$ to be a total preorder. Write $\delta(x)$ for the quotient level of $x$ and $x(i)$ for its action on levels. Mark $k$ distinct levels below the top. Each marked triple $a<b<c$ requires a row $x$ with $\delta(x)=a$, $x(a)=b$ and $x(b)=c$. Each marked quadruple $a<b<c<d$ requires such a row also taking every level $i<c$ below $d$. The row may depend on $d$.

In the size-32 classical residue table with label 1 deleted, mark $0,1,2,4$. Triple witnesses in lexicographic order are $17,13,3,2$. Row 17 handles the quadruple. See the [example and comparison](TRIPLES.md).

## Verification

After the setup in `check.sh`, use `bash check-tuples.sh --replay`. [TupleAudit.lean](TupleAudit.lean) checks project declarations in the imported closure against the allowlist `propext`, `Classical.choice` and `Quot.sound`.

The source reports one build run on the proof revision, which passed. All 27 new assignment modules and the revised syntax primitive module built with warnings treated as errors and passed leanchecker replay. The focused axiom audit covered 4,775 declarations including dependencies. The full build and examples passed, and the aggregate audit covered 9,606 project declarations.

**Decision.** Continue with F. Left distributivity transports a fixer past an action word. The interval condition keeps intermediate images below the next marked point when transporting a chain. Restricting the interval test to marked points would leave intermediate levels uncontrolled during compression. The labels, qualification tests, programs and assignments are constructions in the proof. They add no requirements to the algebra. Neither ZFC provability nor strict separation from LT has been settled.
