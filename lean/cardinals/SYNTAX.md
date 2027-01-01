> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/SYNTAX.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 2 private links removed, remarks on build runs and branches restated or cut, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# Compiling internal set formulas on an F trial

**Result.** One arithmetic program handles every internally coded set-language semiformula $c$ at every assignment depth $n$ with $c+n\le N$. The cutoff $N$ can itself be nonstandard in the model of PA. Given primitive trial data, the proof constructs both signed answers and both rejection commands and verifies the two incompatibilities at the stated chain length. No list of subformulas, local derivations or answers to compound formulas is supplied.

Start with [compile_all](Cardinals/Triples/SyntaxPrimitive.lean), [Inputs.correct](Cardinals/Triples/SyntaxCorrect.lean) and [compiled_exclusions](Cardinals/Triples/SyntaxOutput.lean). The namespace is `Cardinals.Triples.Code.Internal.MatrixPA.Syntax`. The PA implication from $F$ to [arithmetic reflection](CHOICE-FREE.md) still depends on `Rise.Builds`.

## What is uniform

For each $N$ there is a height threshold depending only on $N$. Above that threshold take an arithmetic function $g$ supplying the following fields. The theorem gives a numeric input $b$ with the requested cutoff and height, and a program `compile b` on the specified trial. Whenever the fields satisfy `Primitives`, this same program works for **all** well-formed pairs in the cutoff. For one query take $N=c+n$.

| Key of $g$ | Data |
| --- | --- |
| $(5,0)$ | Numeric trial |
| $(0,n)$ and $(1,n)$ | Assignment frame and the frame of a new argument |
| $(2,n)$ | Retained context for assignments at depth $n$ |
| $(3,n)$ | One qualification test of rank at most six for the product of the old assignments and new argument |
| $(4,n,(k,R,v),s)$ | Bit table for side $s$ of the atomic payload with arity $k$, relation $R$ and term vector $v$ |

The trial must be valid and the base column must start at its base. The frames and context must represent the stated domains and tests. The next domain is a product and its context conjoins the old context with qualification. Each pair of primitive atom tests has rank two and must satisfy the [two exclusions](SIGN-BOUNDS.md) at cost one. [pack_all](Cardinals/Triples/SyntaxSupply.lean) constructs a single bit table for a given test and frame that works at every larger rank up to the height. In the same file, `supply` packs an arithmetic field function. [Assignments on labels](TUPLES.md) now constructs this field function from a bounded domain, unary qualification and two binary signed relations satisfying the local filters. The [binder bound](Cardinals/Triples/SyntaxPrimitive.lean) allows rank six because every quantifier has a nonzero body code.

## How compilation works

The [compiler](Cardinals/Triples/SyntaxCompile.lean) chooses the least numeric program satisfying the [instruction equations](Cardinals/Triples/SyntaxBlocks.lean). The program and [output query](Cardinals/Triples/SyntaxOutput.lean) are arithmetically definable. The [address](Cardinals/Triples/SyntaxAddress.lean) of offset $k$ is

$$
  16\bigl(c(N+1)+n\bigr)+k.
$$

Offset 0 stores the context. Offsets 1 through 10 hold temporary calculations. Offsets 11 and 12 give the two answers, 13 and 14 their respective rejections. Offset 15 is spare. The physical rectangle includes unused and malformed locations. Correctness is proved at well-formed queries satisfying the bound. No global typing claim is made about the unused locations.

| Internal constructor | Instructions |
| --- | --- |
| Positive or negative relation | Load the same two atomic tables in the corresponding order. |
| Truth or falsity | Use the full bounded set of addresses and the empty set in the corresponding order. |
| Conjunction or disjunction | Pad both operands to a common rank and apply signed conjunction. For disjunction interchange both child polarities and the result polarity. |
| Existential or universal | Read the body at depth $n+1$, combine witness qualification with the corresponding test on the product, then project. Use the dual orientation for a universal. |

The [block equations](Cardinals/Triples/SyntaxDecode.lean) check the instruction words and [evaluation](Cardinals/Triples/SyntaxEvaluate.lean) checks the signed operations they compute. Rejection tests all permitted images. Flipping a bit at the current column would lose that condition. For example, an existential over a negated relation gets its positive body input from the negative atomic table at $n+1$. Only qualified witnesses contribute to the projection. Two outer denials on that projection implement the positive existential test.

[Allowances](Cardinals/Triples/SyntaxAllowances.lean) use the [matrix estimate](MATRIX.md#one-bound-for-the-height-and-the-number-of-edges). A parent allowance $x$ covers every earlier code's rank and edge cost. Its signs have rank $x+2$ and its cost is $2x+5$. A body code $u<c$ satisfies $u+(n+1)\le c+n$, so increasing depth neither exhausts the rectangle nor creates a forward reference. The schedule is deliberately conservative.

## Why the proof covers nonstandard syntax

External recursion over Lean expressions would miss the nonstandard codes in a model of PA. The induction here uses the arithmetic predicate

$$
  P(c) = \forall n\; [c+n\le N\;\land\; \mathrm{IsSemiformula}(n,c)
             \;\to\; \mathrm{Cert}(b,c,n)].
$$

[Cert](Cardinals/Triples/SyntaxCertificate.lean) checks two numeric rows, their frame and rank, and both exclusions at a six-field directory containing the cost and five addresses. [Site.iff_cert](Cardinals/Triples/SyntaxResult.lean) converts this statement to the existence of safe signed rank tests read from those rows. Thus the induction predicate never quantifies over Lean objects. At each step we recover the child tests, apply the [literal](Cardinals/Triples/SyntaxLeaves.lean) or [compound](Cardinals/Triples/SyntaxCombine.lean) rule, and convert back to numbers. [Inputs.step](Cardinals/Triples/SyntaxCorrect.lean) handles all eight cases of Foundation's [internal syntax](https://github.com/FormalizedFormalLogic/Foundation/blob/b06643305a1cda8dd449c35a9fc52301b16970ca/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Formula/Basic.lean).

The adaptation follows Boyang Hu's [arithmetic sign programs][program], [bounded table production][produce] and [induction on numerical observations][clash]. Here the two orientations implement Foundation's normal-form constructors, and the induction carries both exclusions with availability from the base of an F trial. The Lean proofs are written for this project's encodings. No Hu sources or LT hypothesis are imported.

[program]: https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixProgram.lean
[produce]: https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixProduce.lean
[clash]: https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixClash.lean

## Using the result

For the query $(c,n,S,a)$ call the four output bits $P,M,KP,KM$. On a valid assignment satisfying the context at an available column $S$, given a chain of the stated cost starting there, [compiled_exclusions](Cardinals/Triples/SyntaxOutput.lean) proves

$$
  \neg(P\land M)\qquad\text{and}\qquad\neg(KP\land KM).
$$

This leaves open the possibility that neither sign holds at a particular trial. [Inputs.packet](Cardinals/Triples/SyntaxSelect.lean) also exposes the directory as a verified matrix packet. The theorem `Syntax.opposite` uses raw token hits implying the four bits on the **same** assignment in each sufficiently large fitting trial, together with selected prerequisites and the two request rejection proofs. It yields the [selection](SELECTION.md) predicate `Opposite`. Those hypotheses still have to be verified for the intended requests.

## Next proof obligations

1. The [compiled records](PRIOR.md) now establish the hypotheses of [Job.Program](Cardinals/Triples/SavedRequest.lean) for the guarded compiler on the arithmetic and raw predecessor language. Interpret the remaining auxiliary language and the well-founded quotient.
2. Prove that the raw sign and rejection requests give a common [Observation](Cardinals/Triples/SyntaxSelect.lean). Check the logical and fresh-name requests and assignment laws to obtain selected truth.
3. Complete graph and arithmetic checks on that same history for $Z$. For $ZF$ also supply the smaller-domain comparison and range requests of [§6](ONE-PAIR.md#6-direct-cutoff-comparison). The stronger large-cardinal bounds require further arguments.

### Progress on the label interpretation

[compile_domains](Cardinals/Triples/TupleTrial.lean) builds the provider after choosing the trial height. [TupleTerms](Cardinals/Triples/TupleTerms.lean) verifies lookup and binder extension. [Cell.compile_predecessor](Cardinals/Triples/TuplePredecessor.lean) uses the screened domain with the actual rank-six guard and raw predecessor relation. See [TUPLES.md](TUPLES.md) for the exact scope and remaining work.

## The finite problem stays the same

For each $k$ seek a nonempty finite algebra with $e*x=x$, $x*e=e$ and $x*(y*z)=(x*y)*(x*z)$. Write $L_x(y)=x*y$. The relation $x\le y$ defined by $L_x^3(y)=e$ must be a total preorder. Write $\delta(x)$ for the level of $x$ in the quotient order and $x(i)$ for the induced action of $L_x$ on levels. Mark $k$ distinct levels below the top. Each marked triple $a<b<c$ requires a row $x$ at level $a$ with $x(a)=b$ and $x(b)=c$. Each marked quadruple $a<b<c<d$ requires such a row also satisfying $x(i)<d$ for **every** level $i<c$. The row can depend on $d$.

For example, in the size-32 classical residue table with label 1 removed, mark $0,1,2,4$. In lexicographic order the triples use rows $17,13,3,2$. Row 17 also works for the quadruple. See the [inventory](TRIPLES.md) for details.

## Verification

After the dependency setup in `check.sh`, run `bash check-syntax.sh --replay`. [SyntaxAudit.lean](SyntaxAudit.lean) checks project declarations in the imported closure against the allowlist `propext`, `Classical.choice` and `Quot.sound`.

The [assignment run](TUPLES.md#verification) covers the subsequent extension to rank-six guards. The source reports one build run on the syntax revision, which passed. All 19 syntax modules built with warnings treated as errors and passed leanchecker replay. The focused axiom audit covered 4,341 declarations including dependencies. The aggregate build and examples passed. The full audit covered 9,172 project declarations.

**Decision.** Continue with the [unchanged finite problem and example](ONE-PAIR.md#1-the-unchanged-problem-and-the-geometric-input). The interval requirement preserves intermediate levels during compression. Testing just marked levels leaves those images uncontrolled. Every program here is constructed in the proof. The finite algebra supplies no formulas, truth tables or model fragments. Neither ZFC provability nor strict separation from LT is settled.
