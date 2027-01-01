# Report: Do the other Lean theorems about F and Q say what the prose says?

Written by Claude (claude-opus-5-6) on 2027-01-01 from [the page for F](../principles/f.md), [the page for Q](../principles/q.md) and the Lean files named below at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated) for the Lean files and their guides; Claude (claude-opus-5-6) for the two pages
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes for the Lean files; no for the pages, which other jobs of the same model wrote
claim: The Lean theorems `q_implies_f_isigma1`, `q_implies_f`, `Table.five_points`, `Code.fill_in_isigma1`, `OneColumn.f_implies_c`, `zfc_reflection_of_triples` and `mahlo_reflection_of_triples` state what the pages for F and Q say they state.
verdict: holds as written

The verdict is about statements and definitions only. No build was run here, so "Lean-checked" stays "as reported by the source". The Lean proofs were not read for correctness. This report therefore does not support the status "checked by a second reader" for any bound.

## The claim in my own words

1. F and Q are arithmetic sentences of the form "for every n some w passes a bounded test". IΣ₁, and so PA, derives the single implication from Q to F.
2. In one table, two overlapping windows of four marks give the three missing quadruples of the five marks, by explicit products. IΣ₁ derives this: if a coded table of order four has a row for every four consecutive marks, then the same table with the same marks has a row for every increasing quadruple.
3. PA derives the single implication from F to C. C asks, for every n ≥ 1, for a table of order three with one fixed list of n+1 levels and n successive moves.
4. If the finite tables of F exist for every n, then every arithmetic Σ₁ sentence whose translation to ω is proved by ZFC is true. The same holds for ZFC plus "above every ordinal there is a Mahlo cardinal". Both are theorems of Lean's own logic, with the existence of the tables as the only hypothesis.

## Checked

**Tables** ([Basic.lean](../lean/cardinals/Cardinals/Triples/Basic.lean)).

- `Table α r` has the three laws, and the relation L_x^r(y) = e is reflexive, transitive and total. `lt x y` is "not y ≤ x" and `tie` is equality of levels.
- `Marked` is a strictly increasing list of levels below e. `IsQ` asks that every increasing quadruple is the list of levels of x, x∗x, x∗(x∗x), x∗(x∗(x∗x)). With r = 4 this is the Q of the page.
- `IsF` has the triple rule and, separately, the rule for quadruples with control on all labels below the third mark. With r = 3 this is the F of the page. The witness comes after the quadruple, as in the prose.

**Q implies F** ([Statements.lean](../lean/cardinals/Cardinals/Triples/Statements.lean), [Codes.lean](../lean/cardinals/Cardinals/Triples/Codes.lean), [Decode.lean](../lean/cardinals/Cardinals/Triples/Decode.lean), [Standard.lean](../lean/cardinals/Cardinals/Triples/Standard.lean), [Arithmetic.lean](../lean/cardinals/Cardinals/Arithmetic.lean)).

- The flag `true` selects exponent four and the fourth point, and the flag `false` selects exponent three, the triple rule and the interval rule. `Q` uses `true` and `F` uses `false`. They are not exchanged.
- I compared `Valid`, `Marks`, `Triple`, `Fourth`, `TripleRule`, `Quads` and `Data` with the definitions above, clause by clause. They agree. Closure of the carrier is tested.
- The witness is slot zero and the size is slot one, and the sentence is ∀n ∃w. `sentence_iff` states this meaning in every model of IΣ₁. `F_iff` and `Q_iff` state the finite meaning over the ordinary numbers.
- The theorems read 𝗜𝚺₁ ⊢ Q 🡒 F and 𝗣𝗔 ⊢ Q 🡒 F. There is no further hypothesis. The base theory in the prose is the one in Lean.
- The implication is between the statements for all n. The argument in [Reduction.lean](../lean/cardinals/Cardinals/Triples/Reduction.lean) uses Q at n+3 to get F at n. The pages claim nothing for one fixed size, so this loses nothing.

**Consecutive marks** ([Windows.lean](../lean/cardinals/Cardinals/Triples/Windows.lean), [InternalWindows.lean](../lean/cardinals/Cardinals/Triples/InternalWindows.lean)).

- `five_points` takes p < a < b < c, a row x through p, a, b, c and a row y through a, b, c, d. It gives rows for (p,b,c,d), (p,a,c,d) and (p,a,b,d). With the two given ones these are all five quadruples from five points. The rows are (y∗x), ((y∗y)∗x) and ((y∗(y∗y))∗x), as in the paper source. It holds for every exponent r and does not need c < d, so it is a little more general than the page says.
- `fillSentence` says: for all codes g, e, s, m, n, if the table is valid, the marks are valid and every window of consecutive indices has a row, then `dataDef true` holds of the same five codes. "In the same table" on the page is therefore exact. For n ≤ 3 there is no quadruple and the statement is trivially right.
- `fill_in_isigma1` is 𝗜𝚺₁ ⊢ `fillSentence`, with no hypothesis. The quantifiers cover nonstandard n.

**The one-column principle** ([OneColumnCodes.lean](../lean/cardinals/Cardinals/Triples/OneColumnCodes.lean), [OneColumn.lean](../lean/cardinals/Cardinals/Triples/OneColumn.lean), [ONE-COLUMN.md](../lean/cardinals/ONE-COLUMN.md), [the paper statement](../results/f/columns-and-reflection/F-one-column.md)).

| prose | Lean |
|---|---|
| a valid table of order three and a list s₀ < … < sₙ below the top | `Valid false` and `Marks false … S (n+1)` |
| b₀ = sₙ | `zget B 0 = zget S n`, as labels |
| the row P starts at s₀ | `starts`, a tie with the first entry |
| b < P(s₀) | "not P(s₀) ≤ b" |
| P(P(b)) is below the top | "not e ≤ x∗(x∗b)" |
| for each i < n a row Q starting at s₀ with Q = P at s₀, …, sᵢ and Q(P(sᵢ)) ≤ P(sᵢ₊₁) | `good`, with Q a label of the carrier |
| b becomes P(P(b)), n times in all | the second clause of `play`, with length n |

- The paper statement numbers the replacement rows by j = i+1. The conditions are the same. Q may depend on the move and on i in all versions.
- Input n = 0 passes automatically in Lean. The prose starts at n = 1, so this is the same principle.
- The theorem is 𝗣𝗔 ⊢ F 🡒 C with the F above. There is no further hypothesis.
- "Of the lower-bound proof" is justified. The paper notes isolate C from that proof, and `f_implies_c` is used in files that `ConstructLower.lean` imports indirectly.

**Soundness of ZFC and of the Mahlo theory** ([ConstructLower.lean](../lean/cardinals/Cardinals/Triples/ConstructLower.lean), [Bounds.lean](../lean/cardinals/Cardinals/Bounds.lean), [Omega.lean](../lean/cardinals/Cardinals/Omega.lean), [SequenceReflectionInner.lean](../lean/cardinals/Cardinals/Triples/SequenceReflectionInner.lean), [SequenceReflectionMahlo.lean](../lean/cardinals/Cardinals/Triples/SequenceReflectionMahlo.lean), [Iteration.lean](../lean/cardinals/Cardinals/Triples/Iteration.lean)).

- The hypothesis is the right side of `F_iff`, word for word: for every n a table on some `Fin k` with n marks and `IsF`. No model, closure or standardness hypothesis is left.
- `ArithmeticReflection T` says: for every arithmetic Σ₁ sentence σ, if T proves the translation of σ then σ is true in the natural numbers. This is a Lean statement, not a PA theorem. The page says so.
- The translation bounds number quantifiers by ω, sends < to membership and uses recursive addition and multiplication on ω. It is the usual reading of arithmetic in set theory.
- `mahloTheory` is ZFC with `mahloAssertion` added. By `mahloAssertion_iff` this says that every ordinal is an element of some Mahlo κ, which is "arbitrarily large".
- `Inaccessible` asks for an ordinal above ω such that functions from smaller ordinals are bounded and power sets inject into smaller ordinals. This gives uncountable, regular and strong limit. `Club` tests closure at nonzero limit points below κ.
- `Mahlo` asks for an inaccessible above each a < κ in each club. The page asks for one inaccessible in each club. These agree, because a tail of a club is a club.

**Small cases, with a script of my own.**

- In the classical Laver tables of sizes 32, 64 and 128 with exponent four, I tested `five_points` on up to six rows for each pair of windows. All 262 cases hold, including cases where d is the top.
- In the table of size 32, row 1 visits levels 0, 1, 2, 4, as the page for Q says.
- In the table of size 64 with exponent three, row 3 acts as (0,…,5) ↦ (2,3,4,5,6,6), as the paper note says. For lists of two and three levels I compared one move in the Lean form and in the paper form, over all rows. They never differ. Only one candidate passed the first rule there, so this test is weak.

**Text search.** I found no `sorry`, no `axiom` declaration and no `native_decide` in the Lean sources of the package. This is a search of the text, not a check by Lean.

## Not checked

- No build was run and no proof was checked for correctness, including the long chain of files behind `pa_reflection` and `inner_mahlo`.
- The library Foundation is not in this repository. I relied on it unread for IΣ₁, PA, ZFC, provability, the class of Σ₁ sentences, the lookup function `zget`, ω and direct translations. Local proofs show parts of this: [Peano.lean](../lean/cardinals/Cardinals/Peano.lean) treats PA as basic axioms plus full induction, and `inner_zfc` splits ZFC into basic axioms, Separation, Replacement and Choice.
- No cited theorem was looked up on the web. None was needed for comparing statements.
- I formed my verdict from the definitions. Before writing, I also saw part of a [report on other Lean theorems about F](2026-12-31-claude-f-lean-statements-a.md), which covers some of the same definitions. I did not see another report on this claim.

## Findings

Errors: 0. Gaps: 0. Minor: 2. Neither makes a Lean statement differ from the pages.

1. Place: [f.md](../principles/f.md), "What F implies: Lean", the row for `OneColumn.f_implies_c`, and "Variants".
   Problem: minor. The page never states C and links only the Lean file of the proof, which does not define C either. It warns that another principle is also called C, but a reader cannot tell from the page what was proved.
   Repair: link [ONE-COLUMN.md](../lean/cardinals/ONE-COLUMN.md#finite-question), or add one sentence with the statement.
2. Place: the short form of the claim given to this reader ("arithmetic soundness of ZFC"), and the title of [MAHLO.md](../lean/cardinals/MAHLO.md).
   Problem: minor. Lean proves soundness for Σ₁ sentences only, not for all arithmetic sentences. The row on the page for F and the text of MAHLO.md say Σ₁ correctly.
   Repair: keep "Σ₁" wherever the result is shortened.

## Confidence

High, about 96 percent, that the statements match the prose. What would change it: a definition in Foundation that differs from its usual meaning, for example a ZFC without full Replacement or a provability relation that is not ordinary first-order provability; or a build that fails for one of these theorems.

## What the result depends on

- The theorems themselves: Lean-checked, as reported by the source.
- The comparison rests on `F_iff` and `Q_iff` in [Standard.lean](../lean/cardinals/Cardinals/Triples/Standard.lean): Lean-checked, as reported by the source.
