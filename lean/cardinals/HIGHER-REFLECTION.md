> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/HIGHER-REFLECTION.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 1 link remapped. Not peer reviewed.

# Full-Domain Triples and reflection over iterated power sets

The [earlier checkpoint](ZF-REFLECTION.md) established uniform arithmetic
Σ₁ reflection for ZF. This checkpoint extends the target theory. Its new
axioms assert the existence of rank levels with Collection and reflection
for specified formulas that can quantify over iterated power sets of the
level. The same smaller level can be required to agree on all the listed
tests and have its height in a specified definable club.

## Exact endpoints

All four results below live in `Cardinals.Triples`. The first three are
in [HigherScheme.lean](Cardinals/Triples/HigherScheme.lean).

```lean
theorem f_implies_higher_fragment (S : Finset SetTheorySentence)
    (h : (S : SetTheory) ⊆ Higher.theory) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection S

theorem higher_scheme_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection Higher.theory

theorem higher_scheme_satisfiable
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    Satisfiable Higher.theory
```

For each externally fixed finite S from the scheme, the first conclusion
is a PA derivation of F implying the uniform arithmetic reflection sentence
for **ZF ∪ S**. It covers internal proof codes of nonstandard length. The
[definition of extensionReflection](Cardinals/Triples/ExtensionTheory.lean)
uses the original syntax tests, proof predicate and ω interpretation.

The second conclusion ranges over the entire external theory. If F holds
and this theory proves the ω translation of an arithmetic Σ₁ sentence, that
sentence is true in ℕ. The proof extracts a finite subset of the axioms
used in the derivation. There is no single PA derivation here quantifying
over an internal enumeration of all the new axioms.

The fourth result, [higher_model_of_triples](Cardinals/Triples/HigherModel.lean),
gives one ZF model W with an elementary rank level w = Vκ in it. The same
w realizes `Higher.Simultaneous` for all standard queries. This goes beyond
having one model for each list. Neither structure is assumed externally
well-founded.

There is some freedom in the model theorem that is useful for further
work. Take **any** parameter-free one-place set formula P with W ⊨ P(w).
Fix a finite list of queries and p ∈ w. There is b ∈ w containing p
such that w ⊨ P(b) and all the queries agree at b and w on all triples
from b. Its height can also be required to lie on a club specified by a
separate query with parameter p. The new axioms use this result with P
equal to the description of the preceding reflection step.

## The new axioms

All expressions below are first-order in pure set theory. Write h(a) for
the set of ordinals in a. A **query** q is an ordinary natural number m
and a formula R with four slots. To evaluate

    q(a,p,x,y)

evaluate R at (a,p,x,y) with every quantifier restricted to the m-fold
power set of a, taking the zeroth power to be a. The four arguments remain
fixed. In particular a can occur as a parameter even at m = 0. At m = 1
the formula can quantify over every subset of a in the surrounding model.
The test cannot use an arbitrary additional subset of a as a parameter.
See [HigherPower](Cardinals/Triples/HigherPower.lean).

For example, take an input set b and a parameter p in a. Suppose a
formula quantifying over subsets of a assigns each x ∈ b at least one
possible output y ∈ a. The new Collection requirement gives one z ∈ a
containing a possible output for every x ∈ b. The outputs need not be
unique. In symbols, for every query on the list,

$$
\forall p,b\in a\quad
 (\forall x\in b\;\exists y\in a\ q(a,p,x,y))
 \ \Longrightarrow\
 \exists z\in a\;\forall x\in b\;\exists y\in z\ q(a,p,x,y).
$$

Here are the inputs to [Higher.assertion](Cardinals/Triples/HigherLower.lean).

| Input | What it controls |
| --- | --- |
| ps | A finite list of previously obtained axioms, starting with ZF axioms |
| ts | A finite list of ordinary set formulas, of arbitrary finite arities |
| qs | A finite list of queries, possibly with different power set depths |
| n | A finite number of further reflection steps |

The axiom says that every set belongs to some level a with the following
properties. At depth zero it requires all of these.

* a = Vκ for an uncountable initial ordinal κ with no largest element.
  For every X ∈ a, κ does not inject into X and no function from X onto κ
  exists. These are tests in the surrounding model.
* a is transitive and contains all subsets of each of its members. It
  satisfies ps. It agrees with the surrounding model on every formula
  in ts for every tuple of arguments from a.
* The Collection condition above holds for every query in qs.

At depth n + 1, retain the depth-zero properties. For every p ∈ a
there must be b ∈ a with p ∈ b such that

1. a satisfies the depth-n requirements of b, using the same lists.
2. For **all** q in qs and **all** t,x,y ∈ b, the ambient model satisfies
   q(b,t,x,y) if and only if it satisfies q(a,t,x,y).

There is an additional requirement for each q in qs. If the ordinals
i below h(a) satisfying q(a,p,i,i) form a closed unbounded class in h(a),
then b can be chosen as above with h(b) in that class. Closure is tested
at nonempty limit points using strict cofinality. This choice of b can
depend on the club. The entire list must still agree at that one b.

The [inductive definition](Cardinals/Triples/HigherScheme.lean) starts
with ZF and allows any previous instances in ps, including ones with
different lists and depths. All inputs here are ordinary external syntax.
A stronger formalization would supply a single internal presentation of
the scheme and check its axiom predicate on nonstandard inputs.

## Why comparing the domains in the surrounding model matters

Write Q for a Zermelo model and A ∈ D for two transitive sets in Q. In
the construction A and D represent models U and W of ZF, with U elementary
in W. Both sets are closed under ambient power sets of their elements.
[AmbientPair](Cardinals/Triples/AmbientPair.lean) retains an additional
comparison for any ordinary formula θ and tuple u from A.

$$
 Q\models\theta(A,u)\quad\Longleftrightarrow\quad
 Q\models\theta(D,u).
$$

The quantifiers in θ range over Q. The parameter restriction is essential.
The proof is in [AmbientCode](Cardinals/Triples/AmbientCode.lean),
[AmbientSlots](Cardinals/Triples/AmbientSlots.lean) and
[AmbientTruth](Cardinals/Triples/AmbientTruth.lean). For each marker r
one writes a raw formula saying that some row lists exactly the good
names below r and that its quotient object satisfies the desired test.
The existential quantifier is inside the comparison. This supplies a
row for the second region without a third marker. Equality of the raw
membership rows gives equality of quotient objects. The marker occupies
its own slot and never has to be passed as an old parameter.

[AmbientModel](Cardinals/Triples/AmbientModel.lean) chooses all the
translation and proof budgets before selecting the structures. The
[finite extension criterion](Cardinals/Triples/ExtensionCriterion.lean)
uses the ZF proof interpretation and arithmetic readback from the earlier
checkpoint. [AmbientLower](Cardinals/Triples/AmbientLower.lean) lets a
finite list of consequences of this joint construction enter that proof.

### Collection

Suppose the relation is total on b in the sense stated above. For each
x ∈ b choose a witness y ∈ A in the argument for that one x. The tuple
(p,x,y) is old, so comparison moves this witness to the test at D. Now
A itself is an element of D containing sufficient witnesses for every x.
Move the existence of a common bound back to A with parameters p,b. This
gives [Collection](Cardinals/Triples/HigherCollect.lean) even for a relation
defined by an arbitrary formula of Q. For the arithmetic conclusion we
use queries whose interpretation is absolute between W and Q.
[Initiality and full power sets](Cardinals/Triples/HeightAmbient.lean)
give that absoluteness at every fixed finite power set depth.

### Reflecting levels and clubs

Write w for the element of W represented by A. At D, use A as the proposed smaller level. All the old tuples agree on
all the tests. The relativization of a property P of w to D holds at A
precisely when W satisfies P(w). Transfer the existence of such a level
to A. This is [HigherReturn](Cardinals/Triples/HigherReturn.lean).

For a club test write κ = h(A) and λ = h(D). The two heights satisfy κ ∈ λ.
Every point of the club below κ remains a point of the corresponding
test at D. Closure transfers to D, so the test at D must hold at κ.
This lets the same witness A meet the extra requirement before transferring
existence back. [HigherClub](Cardinals/Triples/HigherClub.lean) proves
this step. [HigherInitial](Cardinals/Triples/HigherInitial.lean) verifies
ordinal, height, closure and cofinality comparisons needed in W. The
argument does not transfer stationarity between arbitrary models.

## Ordinal consequences and the remaining large-cardinal question

[HeightLevel](Cardinals/Triples/HeightLevel.lean) identifies the smaller
domain with Vκ in W using an internal rank hierarchy in ZF.
[HeightRanks](Cardinals/Triples/HeightRanks.lean) codes an ordinal
enumeration of X by its induced relation on X × X. Foundation proves the
target ordinal is unique even in an externally ill-founded structure.
[AmbientSize](Cardinals/Triples/AmbientSize.lean) uses indiscernibility
with that small relation as a parameter to exclude a surjection onto κ
even in Q. Reversing an injection on its range gives the other size bound.

[Indiscernibles from triples](Cardinals/Triples/AmbientLower.lean) proves
that every uniquely specified map into κ with shorter ordinal domain is
bounded when its defining parameters are the height and a smaller ordinal.
A general cofinal map in W might use a parameter outside A.

The [class order argument](Cardinals/Triples/TwinsOrder.lean) works with
a parameter-free definable class of objects admitting a definable order
with internally well-ordered set-sized initial segments. For any such
class, call a height good if it is an ordinal above ω with no short
unbounded map or injection into a smaller ordinal's power set in the
class. [TwinsMahlo](Cardinals/Triples/TwinsMahlo.lean) shows that κ is
good and every club in the class at κ meets the good points. The
[diagonal argument](Cardinals/Triples/TwinsTower.lean) iterates this
test internally through κ itself. [TwinsRegions](Cardinals/Triples/TwinsRegions.lean)
also gives unboundedly many diagonal successes and hits on each club in
the class. These claims quantify over class orders satisfying the stated
hypotheses. The class could omit the relevant maps or clubs.

Here is why a definable order helps. If a short cofinal map exists in
the class, take the least such counterexample of the given domain length.
Its definition only needs the height and that length. The preceding
boundedness result applies to this particular map. The same selection
argument works for a club missing all points with a specified property.
It never requires every individual member of the class to be definable
from small parameters.

The [subsequent Mahlo proof](MAHLO.md) resolves the coverage problem from
the [two-cutoff draft, §7](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md)
by building a definably enumerated inner ZFC class in W. Every map and
club in that class is covered by the order in Q. This yields external
arithmetic Σ₁ reflection for ZFC with a diagonal Mahlo iteration.

## Checks

With the [pinned setup](README.md#run-it) in place, run

```bash
bash reflection-lake.sh --wfail build Cardinals
bash reflection-lake.sh env lean -DwarningAsError=true Examples.lean
bash reflection-lake.sh env lean -DwarningAsError=true Audit.lean
bash check-inner.sh --replay
bash check-higher.sh --replay
```

[HigherAudit.lean](HigherAudit.lean) expands the arithmetic conclusion, the
finite table hypothesis and the quantifier domains in Collection. It checks
all imported project declarations for transitive axiom dependencies. The
only permitted Lean axioms are propositional extensionality, classical
choice and quotient soundness. The first-order models need no Choice axiom.

At this checkpoint the Lean 4.37.1 build and examples passed with
warnings treated as errors. The full audit checked 15,454 declarations
and the focused audit checked 12,708. Lean's independent kernel checker
replayed all 38 modules listed in the focused script.
