> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/Z-REFLECTION.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: none. Not peer reviewed.

# Full-Domain Triples implies uniform Σ₁ reflection for Z

[WireLower.lean](Cardinals/Triples/WireLower.lean) proves both of the following
in the namespace `Cardinals.Triples`.

```lean
theorem f_implies_z_reflection : 𝗣𝗔 ⊢ F 🡒 zReflection

theorem z_reflection_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection 𝗭
```

The first theorem gives **one PA derivation** of the implication to the
arithmetized reflection sentence. The second says that if the required
finite tables exist for every size, then every arithmetic Σ₁ sentence whose
ω translation is provable in Z is true in the ordinary natural numbers.
[WireAudit.lean](WireAudit.lean) checks both statements while expanding
the conclusion and the hypothesis into the earlier definitions.

Here Z is the project's Zermelo set theory with Power Set, Infinity,
Foundation and full Separation. It includes neither Choice nor Replacement.
The argument uses the same F, proof predicate and arithmetic interpretation
as the earlier [consistency proof](SEPARATION.md). The implication leaves
the truth of F open. The subsequent [ZF reflection proof](ZF-REFLECTION.md)
uses readback from this construction. The proposed large-cardinal lower
bound remains open.

## What the consistency proof left to do

Fix a possibly nonstandard source model M of PA + F and a bound on an
internal Z proof. The [bounded interpretation](SEPARATION.md) can validate
that proof in a quotient of names. Write Q for the quotient's ω. There is
an initial embedding of M into Q. A witness for a Σ₁ assertion in Q can
still exceed every number in the image. We need to recover a witness in M.

The [section criterion](Cardinals/Triples/NumCriterion.lean) reduces this
to one [ternary query](Cardinals/Triples/WireQuery.lean). Its three cases
test bounded search, addition and multiplication. For each y in Q, we need
a definable relation on u and v in the quotient which holds exactly when
the query on their trial readings eventually holds. All parameters must
use the same quotient and proper filter L of arbitrarily wide trials.
Write p_G(x) for the value in M of a name of x on trial G. Each eventual
claim can have its own threshold in L.

## One binary relation for all parameters

The arithmetic atom available to the construction takes two arguments.
[WireCode.lean](Cardinals/Triples/WireCode.lean) uses the two directions of
the order to give it several roles. Write B(n) = 3n + 3 and c(x,y) = B(⟪x,y⟫)
where ⟪·,·⟫ denotes Foundation's arithmetic pairing function.

| Condition | Pairs (a,b) for which the atom holds |
| --- | --- |
| b < a | (b+1,b) |
| 0 < a < b | (x+1,c(x,y)) and (y+1,c(x,y)+1) for all x,y |
| a = 0 < b | (0,c(c(y,u),v)) exactly when query(y,u,v) holds |

The atom is false on the diagonal. [Guarding the successor test](Cardinals/Triples/WireGuard.lean)
preserves the earlier construction of ω. [WireBST.lean](Cardinals/Triples/WireBST.lean)
keeps the trial realizations needed to interpret the set axioms and the
enriched atom together.

A [raw Separation instance](Cardinals/Triples/WireCut.lean) selects ordered
pairs of numerical names for which the atom holds. [WireKpair.lean](Cardinals/Triples/WireKpair.lean)
identifies these pairs with Kuratowski pairs in the quotient.
[common_relation](Cardinals/Triples/WireRelation.lean) obtains a single
set X in the quotient such that for each x,y in Q, eventually in L,

    rel(p_G(x),p_G(y))  ↔  ⟨x,y⟩ₖ ∈ X.

The quantifiers matter. Each fixed pair gets eventual agreement in both
directions. There is no assumption that one trial works for every pair.

## How to transfer pairing before addition and multiplication

Test the two forward entries (x+1,z) and (y+1,z+1), including strict
order at each entry. The [spacing lemma](Cardinals/Triples/WireSpacing.lean)
says this is equivalent to z = c(x,y). The two positions for a pair are
followed by an unused position, and the zero row cannot match either
positive input. The same test on X defines [Recorded](Cardinals/Triples/WireTable.lean)
inside the quotient.

Call an index n in Q good if, whenever ⟪x,y⟫ = n, eventually

    p_G(B(n)) = c(p_G(x),p_G(y)).

The projection already preserves zero, comparisons and successor eventually.
Thus the two-entry test at z = B(n) lets us express goodness using X and
the arithmetic *inside Q*. [good_coded](Cardinals/Triples/WireIndex.lean)
proves that the good indices form a set in the quotient. This is what
licenses induction through every nonstandard index.

The pairing index is y²+x for x < y and x²+x+y otherwise.
[step_pair](Cardinals/Triples/WireWalk.lean) verifies the four transitions.

| Current coordinates | Coordinates at the next index |
| --- | --- |
| x+1 < y | (x+1,y) |
| x+1 = y | (y,0) |
| y < x | (x,y+1) |
| x = y | (0,x+1) |

Only order, zero and successor are needed to take the same step on both
sides. Also B(n+1) is exactly three successors of B(n). The initial pair
is (0,0) and its block begins at 3. [Induction](Cardinals/Triples/WireInduction.lean)
therefore proves that for all x,y in Q, eventually

    p_G(c(x,y)) = c(p_G(x),p_G(y)).

This avoids assuming that p_G preserves arbitrary sums or products.
It also identifies Recorded with the actual graph of c in Q.

## Recovering the witness

[WireSection.lean](Cardinals/Triples/WireSection.lean) defines the section
at y by asking for two recorded values p = c(y,u), z = c(p,v) and testing
whether ⟨0,z⟩ₖ belongs to X. Two uses of the projection theorem and a
lookup in X recover exactly the query on trial readings. We can intersect
the finitely many required events in L. No ultrafilter is needed.

Now [supply_sections](Cardinals/Triples/WireLower.lean) discharges the
hypothesis of `lower_of_sections`. The [numerical argument](NUMERALS.md)
first transfers addition, then multiplication and bounded searches. It
recovers a witness on a common trial even when the original witness lies
outside the initial segment. This completes arithmetic reflection for Z.

## Verification

Use the [pinned Lean project](README.md#run-it) and run these commands from
the project directory.

```bash
bash check.sh
bash check-wire.sh --replay
```

The focused check builds with warnings treated as errors, audits transitive
axiom dependencies and asks Lean's kernel to replay 32 numerical modules
and 19 modules for this construction. Both top-level theorems use only
`propext`, `Classical.choice` and `Quot.sound` as Lean axioms.
