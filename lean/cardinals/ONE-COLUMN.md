> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/ONE-COLUMN.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 1 link remapped. Not peer reviewed.

# One column and repeated copying in Lean

[OneColumn.lean](Cardinals/Triples/OneColumn.lean) proves `Cardinals.Triples.OneColumn.f_implies_c : 𝗣𝗔 ⊢ F 🡒 C`. For a request of size $n$, the conversion uses $n+1+n(2n+4)$ marks from [F](TRIPLES.md). It keeps the table and its labels. [OneColumnSeeds.lean](Cardinals/Triples/OneColumnSeeds.lean) shows that C supplies the paired columns used to start the lower-bound construction. Both arguments cover nonstandard indices in arbitrary models of PA.

## Finite question

Take a finite table with $e*x=x$, $x*e=e$ and $x*(y*z)=(x*y)*(x*z)$. For $L_x(y)=x*y$, require $x\le y\iff L_x^3(y)=e$ to be a total preorder. Let $\delta$ send a label to its level in the quotient chain and let $\infty=\delta(e)$. The row of $x$ starts at $\delta(x)$ and acts by $P(\delta(y))=\delta(x*y)$.

**C** asks for such a table for every $n\ge 1$, with one fixed list $s_0<\cdots<s_n<\infty$ and $n$ successive moves. Set $b_0=s_n$. At step $k<n$ choose a row $P$ starting at $s_0$ with

$$
 b_k<P(s_0),\qquad b_{k+1}=P(P(b_k))<\infty.
$$

For each $i<n$ there must also be a row $Q$ starting at $s_0$ with

$$
 Q(s_j)=P(s_j)\quad(j\le i),\qquad Q(P(s_i))\le P(s_{i+1}).
$$

The main row can change at every step. The replacement row may also depend on the prefix. The update uses composition of level maps.

For example, suppose levels are numbered consecutively, $S=(0,1)$, $P(0)=2$, $P(1)=3$ and $P(3)=5<\infty$. The first move passes both bounds. A replacement would need $Q(0)=2$ and $Q(2)\le3$. Since the latter output is below the top, strict increase gives $2<Q(1)<Q(2)\le3$, an impossibility. The prefix test can reject a proposed move even when both copies fit.

[OneColumnCodes.lean](Cardinals/Triples/OneColumnCodes.lean) uses the same valid-table predicate as F. A certificate stores the operation, identity, carrier, list of representatives and array of successive bounds. The checker searches the carrier for each required row. It uses literal label equality for the array updates and equality of levels for the prefixes. Input zero passes automatically. Theorems `primitive` and `sentence_iff` give the primitive recursive check and the interpretation of the arithmetic $\Pi^0_2$ sentence. All names here are relative to `Cardinals.Triples.OneColumn`.

## Why F suffices

The existing edge predicate allows a word of rows at each position. C asks for a single row. [OneColumnFresh.lean](Cardinals/Triples/OneColumnFresh.lean) strengthens the induction in [InternalSeeds.lean](Cardinals/Triples/InternalSeeds.lean). The auxiliary word $f$ acts on one label $A$, so the current row is the row of $f(A)$. Extending the construction replaces $f$ by $f\circ L_R$. The new row agrees with the old row through the current prefix, so all earlier replacements still work. The old row itself supplies the new replacement. The lemma `fresh` also bounds the second image of every input below the first reserved mark.

Number the F marks from zero and let $m_k=n+k(2n+4)$. The induction in `plays` keeps $b_k$ at or below mark $m_k$. The next row places $P(s_0)$ at or above mark $m_k+1$ and sends $b_k$ twice to a level strictly below mark $m_{k+1}$. This is why the second-image estimate must cover the accumulated bound. The first $n+1$ marks stay fixed throughout. The lemma `of_data` constructs the bound array, and `from_check` converts a bounded witness. Arithmetic completeness gives the PA derivation.

## What one certificate supplies

[OneColumnMoves.lean](Cardinals/Triples/OneColumnMoves.lean) proves `edge_of_good`. For an edge position $i<j$, use the replacement at $i$ as a word of length one. Monotonicity gives $P(s_{i+1})\le P(s_j)$. The lemma `certificate.allocate` gives the edge on any requested prefix and the estimate $P^2(y)\le b_{k+1}$ for every $y\le b_k$.

[OneColumnPrefix.lean](Cardinals/Triples/OneColumnPrefix.lean) proves `certificate.truncate`. A shorter list changes the initial bound. Replaying the moves from that bound and using monotonicity at each step gives a new array on the same table. The lemma `check_of_certificate` packages a certificate under one numerical bound.

[OneColumnSeeds.lean](Cardinals/Triples/OneColumnSeeds.lean) proves `certificate.paired_supported`. For height $h$, remaining chain length $l$ and numerical support $r$, a certificate of size $n\ge\max(h,l+3+r)$ suffices.

1. Build a chain of length $l+1$ by repeatedly moving the old chain and prepending the new edge.
2. Spend one move on the double image for `Pair.create` and a further move to separate the pair from the original column.
3. Spend $r$ moves to extend the prefix before the pair. The last coordinate always stays under the current bound.

The result gives `Available`, `Pair` and `Present` simultaneously. The wrapper `paired_supported` accepts the older F budget $h+1+(l+3+r)(2h+4)$. The theorem `seed_in_model` uses the smaller bound directly in any model of PA satisfying C.

## Scope

The construction follows the project's [two-copy argument](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md). Compare [Hu, §§5 and 12](https://hexagonmath.org/pdf/2612.03816v1) for column edges and synchronized trials. No priority claim is intended.

The [transferred bound](Cardinals/Triples/OneColumnBounds.lean) applies the existing upper bound for F to C. The [lower-bound handoff](CHOICE-FREE.md) follows C through the numerical order and positive cell construction. The seed theorem supplies an input to the finite interpretation. Proving uniform reflection still requires the rest of that interpretation. Whether PA proves $C\to F$ remains open here. A separate route worth investigating is a direct construction of the repeated moves from a weaker set-theoretic hypothesis, since the list in C is fixed throughout.
