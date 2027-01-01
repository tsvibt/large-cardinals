> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/lean/ONE-WOODIN.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 3 links remapped. Not peer reviewed.

# One Woodin from Replay Windows

27 December 2026 · [Finite game](../../results/rw/replay-windows/README.md#the-finite-question) · [Proof guide](README.md) · [Project criteria](../../method/criteria.md)

**Lean proves the PA lower bound conditional on a coded-model version of Koellner–Woodin.** The result uses a concrete first-order sentence for one Woodin in terms of embeddings on rank segments. The last section gives the paper comparison with the class-embedding formulation. Neither that comparison nor Koellner–Woodin is a theorem of the Lean package.

## The statement to inspect

Open [WLower](Replay/WLower.lean) for the syntactic input and [WSemantic](Replay/WSemantic.lean) for the model-theoretic input. All names beginning with `W.` below live in `Replay.Refutation.Hilbert`.

Let $T$ be the [two-sorted theory of arithmetic with formula determinacy](README.md#the-deductive-system). Let $W_1^{\rm seg}$ be the [set axioms](Replay/RefSetTheory.lean) with the [single extra sentence](Replay/WWoodin.lean) below, using [ordinary first-order logic with equality](Replay/FolInstantiation.lean). Write $R^*$ for the [direct PA encoding of the diagonal game](README.md#direct-feedback-in-pa).

$$
\boxed{\quad
T\vdash\mathrm{CodedModel}(W_1^{\rm seg})
\quad\Longrightarrow\quad
\mathrm{PA}\vdash R^*\to\mathrm{Con}_\beta(W_1^{\rm seg}).
\quad}
$$

**How to read the two qualifiers**

- $\beta$ names Gödel’s coding of finite sequences. Line $i$ of a [coded proof](Replay/RefTape.lean) is the remainder of $s$ modulo $1+(i+1)m$. The sentence $\mathrm{Con}_\beta(U)$ says that no number codes a proof of falsity from $U$. Lean checks that this is ordinary syntactic consistency over $\mathbb N$. Comparing this coding with another **inside PA** would take a further proof.
- $\mathrm{seg}$ names the domain of the embeddings in the [Woodin sentence](#the-first-order-woodin-sentence). For each $A\subseteq V_\delta$, one $\kappa<\delta$ works for every required strength $\alpha$ and every rank segment $V_\theta$ with $\theta>\delta$. The [argument comparing these embeddings with embeddings of $V$](#paper-comparison-with-the-usual-formulation) remains a proof sketch outside Lean.

`W.lower` proves this implication. `W.calibration` includes the standard meanings of both arithmetic formulas. `W.one_woodin` starts from a semantic version of the same external input and also gives an external countable model from $RW$. Both inputs are ordinary Lean hypotheses. No theorem assumes consistency, the soundness of the numerical proof checker, or any transfer from the standard naturals to a nonstandard model.

| Result | What Lean checks |
| --- | --- |
| [W.conW_standard and W.checker](Replay/WLower.lean) | Over $\mathbb N$, the closed arithmetic sentence excludes exactly the existence of a finite textbook refutation. The executable checker has the corresponding acceptance theorem. |
| [W.fixed and W.cofinal](Replay/WLower.lean) | The conclusion follows in PA from cofinal diagonal wins. If the source proof uses fragment $d$, cofinal wins at depth $\max(d,50)$ suffice, even allowing any depth at least that large. |
| [W.semantic_lower](Replay/WSemantic.lean) | A semantic consequence over all $T$-models also yields a single finite fragment. For every fixed tower height $r$, PA proves that sufficiently late individual wins above the depth bound exclude all refutations with code at most $E_r(K)$. |
| [W.countermodel](Replay/WCountermodel.lean) | In a countable PA model, one winning diagonal test with nonstandard budget $K$ and horizon $N$ yields a cut containing $K$ below $N$. Every refutation code in that cut fails in the original arithmetic. The same cut carries a model of the set axioms with the extra sentence. |
| [W.fixed_model and W.model_of_RW](Replay/WCountermodel.lean) | Externally, $RW_d$ at the supporting fragment's depth already yields a countable model. The diagonal $RW$ suffices as well. There is no external well-foundedness assumption or conclusion. |
| [W.countable_model_iff](Replay/WCountable.lean) | In standard arithmetic with the full set domain, the coded-model sentence is equivalent to existence of a countable model. |

Here $E_0(K)=K$ and $E_{r+1}(K)=2^{E_r(K)}$. The constants 24 and 50 are the respective costs of one comprehension and one induction instance in the [internal proof-checking argument](Replay/RefDepth.lean). The contribution $d$ of the external theorem is unknown.

## What the black box supplies

[Koellner and Woodin, *Large Cardinals from Determinacy*, Theorem 7.10, printed p. 186](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=186) work in second-order arithmetic with boldface $\boldsymbol{\Delta}^1_2$ determinacy. Their conclusion gives a model of ZFC with a Woodin containing any prescribed real. Here we need only existence. We take the application to the project's source language and its particular coding of a model as external. This includes matching the determinacy conventions and the internal interpretation of satisfaction. A relative consistency implication in the metatheory would be insufficient for this method.

There are two ways to use the result.

1. **Give a derivation.** `W.KW` means `Two.Provable Theory W.hasModel`. The two-sorted [sentence](Replay/WCode.lean) quantifies over four sets coding membership on the number domain, the graph of assignments, one-coordinate changes, and satisfaction. Every value can be substituted at every variable. The clauses handle equality, membership, falsity, implication, universal quantification, the dummy code and the nonlogical axioms.
2. **Give a model theorem.** `W.KWmodels` concerns every two-sorted model of $T$, including nonstandard number domains with restricted set domains. It asks for the four internal tables, the eight ordinary fixed axioms for their membership relation, a cardinal satisfying `W.Woodin`, and Separation and Collection for every predicate represented by the satisfaction table, with parameters. This input contains no axiom recognizer and no proof predicate. [WInternal](Replay/WInternal.lean) reads each fixed template around an arbitrary internal formula number. [WCollection](Replay/WCollection.lean) proves that the two semantic schemes validate precisely the requisite instances, with slots 2 and 3 universally bound inside the body. `W.realizes` then validates the coded-model sentence.

The model theorem requires internal satisfaction even for formula numbers exceeding every standard numeral. Raw numbers are allowed as inputs to the constructors. The standard implementation uses [total decoding](Replay/RefDecode.lean), with the dummy interpreted as a tautology and unknown nodes as falsity. Generalizing a conclusion that speaks only about a standard model of arithmetic would leave exactly the nonstandard gap this argument needs to close.

[SourceProduct](Replay/SourceProduct.lean) and [SourceCompact](Replay/SourceCompact.lean) prove Łoś's theorem for this two-sorted language and the compactness step. If each fragment admitted a model falsifying the fixed sentence, their ultraproduct would satisfy every standard scheme with all its parameters and would still falsify that sentence. The two sorts are quotiented separately. A coordinatewise choice of distinguishing numbers proves extensionality on the set sort. This supplies a common finite depth without assuming completeness of the custom source proof system.

## Where nonstandard soundness enters

[WTransfer](Replay/WTransfer.lean) checks all logical axioms from the assignment and truth clauses, including instances at nonstandard addresses. The proof uses one comprehension to form the set of lines true at every assignment and [one internal induction](Replay/RefSound.lean) along the remainder tape. The induction covers every index up to the final line, however large in the model. The local rules preserve truth, and falsity is rejected.

A hypothetical PA countermodel can have a nonstandard refutation number $z$. Choosing a win with budget above $z$ puts $z$ in the exponentially closed cut. The bounded test has the same value in the host and the cut. On that very cut the table argument rules out $z$. The [ground tableau completeness theorem](Replay/PAConservative.lean) turns exclusion of countermodels into derivability in ordinary PA.

The additional model conclusion reads membership at $(x,y)$ from the bit of a single host number at address $(x+y+1)^2+x$. [WRead](Replay/WRead.lean) proves correctness on every standard first-order formula by induction. Only finitely many variable positions matter for each such formula. Changes to individual coordinates therefore cover arbitrary external assignments even when those assignments are absent from the model. [WStandard](Replay/WStandard.lean) constructs the tables in the converse direction over $\mathbb N$. This separate standard check cannot replace internal induction.

## Which consistency statement?

[Memo on the proof tape](README.md#why-nonstandard-proofs-are-covered). [FolSyntax](Replay/FolSyntax.lean) and [FolTest](Replay/FolTest.lean) use a basis inspired by Tarski's system as presented by [Megill and Wheeler, §§3.3.1–2](https://us.metamath.org/downloads/metamath.pdf#page=89). The numerical clauses only compare local patterns and variable names. [FolBasis](Replay/FolBasis.lean) proves their validity at internal codes. [FolInstantiation](Replay/FolInstantiation.lean) derives universal instantiation and substitution of equals for arbitrary formulas with the capture proviso. [FolEquivalence](Replay/FolEquivalence.lean) proves the converse translation using a deduction theorem with the freshness restriction on generalization.

Thus for all finite proofs and arbitrary extra axioms, the two presentations have the same theorems. The numeral coding, bounded verifier, and textbook interpretation of `W.conW` are all specified. The equivalence of proof trees is an external Lean theorem. A proof in PA relating two independently chosen Gödel numberings would require a further translation.

The set axioms are Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Foundation, Choice for disjoint families, Separation and Collection. Parameters are permitted in both schemes. [WClosed](Replay/WClosed.lean) checks syntactic closure of the eight fixed axioms and the added sentence.

## The first-order Woodin sentence

[WWoodin](Replay/WWoodin.lean) uses the following formulation. There is an uncountable cardinal $\delta$, a limit ordinal, such that for each $A\subseteq V_\delta$ there is a cardinal $\kappa<\delta$ satisfying the following condition. For every $\kappa<\alpha<\delta$ and **every ordinal** $\theta>\delta$, there is a transitive set $M$ and an elementary embedding $j:V_\theta\to M$ with

$$
\operatorname{crit}(j)=\kappa,\qquad
j(\kappa)>\alpha,\qquad V_\alpha\subseteq M,\qquad
j(A)\cap V_\alpha=A\cap V_\alpha.
$$

The quantifier over $\kappa$ precedes the choices of both $\alpha$ and $\theta$. No satisfaction predicate or embedding symbol occurs in the language of this sentence.

* [WRank](Replay/WRank.lean) uses graphs of Kuratowski pairs and the recursion $V_i=\bigcup_{j\in i}\mathcal P(V_j)$. [WRankLaws](Replay/WRankLaws.lean) proves existence, uniqueness, the zero, successor and limit laws, transitivity, and the correct ordinal height in any model of the set axioms. Foundation applies to a set obtained by Separation. The recursion proof does not assume externally well-founded ordinals.
* [WEmbed](Replay/WEmbed.lean) expresses elementarity by a set of pairs of predicates on the assignment spaces of the two structures. The set admits the atomic predicates and is closed under implication and universal quantification in each coordinate. Every related pair agrees on tuples related by the embedding. [WEmbedSound](Replay/WEmbedSound.lean) and [WEmbedModel](Replay/WEmbedModel.lean) deduce preservation and reflection of every standard formula for arbitrary external assignments. [WEmbedFull](Replay/WEmbedFull.lean) also checks the converse when the index set is externally enumerable and the relevant predicates and relations are all available. That fullness assumption occurs only in this converse.
* [WStrong](Replay/WStrong.lean) proves nonvacuity in arbitrary models of the set axioms. For every internal $A$ a single cardinal $\kappa$ above the model's $\omega$ works for all the specified heights. In particular there are witnesses for cofinally many strengths with $\theta=\delta+1$. The graph gives an actual injection preserving all standard formulas. It fixes every smaller ordinal and sends $\kappa$ to an ordinal strictly above $\alpha$.

### Paper comparison with the usual formulation

This paragraph is a mathematical argument outside the kernel. Compare [Boney, Dimopoulos, Gitman and Magidor, Definition 2.3](https://bpb-us-e1.wpmucdn.com/wp.txstate.edu/dist/0/1970/files/2023/08/largeCardinalLogicsFinal_08_04_2023.pdf#page=5) and [Martin, chapter 6](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=339). The usual strongness criterion has the displayed clauses with domain $V$. In ZFC, the paired predicates for a set-sized elementary map can be collected by ranging over codes of first-order formulas and forming their satisfaction sets. Conversely, induction on formulas proves elementarity from those predicates.

**From the usual formulation.** Restrict an elementary embedding witnessing $\alpha$-strongness for $A$ to $V_\theta$ with target $(V_{j(\theta)})^M$. Relativization to the rank segment gives elementarity. The target still contains $V_\alpha$, and the images of $\kappa$ and $A$ are unchanged. One may use the usual extender witnesses so these restrictions are sets.

**Back to the usual formulation.** Here are the details to check in a future formal comparison.

1. Fix $A,\kappa,\alpha$ as above. Choose $\alpha+\omega\cdot 2<\beta<\delta$ and a limit $\theta>\delta$. Use the witness $j:V_\theta\to M$ for strength $\beta$. The extra height ensures that $M$ contains every countable sequence of seeds from $S=V_{\alpha+1}$. Use the same $\kappa$ throughout.
2. For each finite tuple $a$ from $S$, put $X$ in $E_a$ exactly when $a\in j(X)$, for $X\subseteq(V_\kappa)^{|a|}$. These are coherent ultrafilters by elementarity and projection. The seeds are eligible since $V_\beta\subseteq M$ and $j(\kappa)>\beta$.
3. Form the usual direct-limit ultrapower of $V$ by these measures. To check well-foundedness, a descending sequence of representatives would give countably many measure-one conditions on finite subtuples of a single countable list of seeds. The sequence of conditions and the finite coordinate maps are in $V_\theta$, even if the original representing functions have very high rank. In $M$ the seed list satisfies their images. Reflect existence of a simultaneous solution back to $V_\theta$ to obtain an actual descending membership chain by evaluating the original functions. This is why the argument used a higher strength than $\alpha$.
4. Let $i:V\to N$ be the collapsed ultrapower map. On $(V_{i(\kappa)})^N$, representatives can be chosen with values in $V_\kappa$ by changing them off a measure-one set. The map $[a,f]\mapsto j(f)(a)$ on this part preserves and reflects equality and membership. Its range contains every seed via projections. Transitivity of $S$ and extensionality imply by induction that each seed has itself as preimage. In particular $V_\alpha\subseteq N$ and $\alpha<i(\kappa)$. Constants below $\kappa$ are fixed, so the critical point is $\kappa$. Finally for $x\in V_\alpha$, the projection at the seed $x$ belongs to $i(A)$ exactly when $x\in j(A)$, hence exactly when $x\in A$. This comparison uses only functions and parameters on which the set embedding is defined.

## What remains

The first external input is the application of Koellner–Woodin to either of the two precise interfaces above. The comparison of the class and rank formulations and a PA-internal comparison with other proof codings are separate tasks. No part of the argument yields an external transitive model, a numerical value of the supporting depth, or uniform arithmetic reflection over all internal $T$-proofs.

**Decision. Continue with the interface to the published theorem.** The [finite rules and example](../../results/rw/replay-windows/README.md#the-finite-question) are unchanged. Replay of actual outputs with saved choices and a common inspection schedule supplies the cut. All model and syntax constructions in this guide occur only in the proof.
