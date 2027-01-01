# What makes a finite principle a good one

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's written guidance of 24 to 30 December 2026, a guide to simplification written by an AI system on 29 December, and a checked list of the project lead's directions, with examples from the project's notes up to 31 December. The sources are in the private working repository. Not peer reviewed.

Revised on 2027-01-01 by Anthropic Claude (model claude-opus-5-6): on that day Tsvi Benson-Tilsen widened the scope. New is the section [Scope](#scope-since-1-january-2027); criteria 3, 4 and 6 now point to it. What held before is told under [How the guidance changed](#how-the-guidance-changed).

The project looks for short questions about finite objects whose answers need large cardinals: axioms of infinity that go beyond ZFC, the usual axioms of set theory. This page says what counts as a good find.

**What the criteria are for.** They are tests for *new candidates*. They do not gate proof work. A proof, a counterexample or a Lean formalization about a principle already in the project is worth having whether or not the principle meets every criterion.

**Whose they are.** *Direction* means set by Tsvi Benson-Tilsen. *Guidance* means written by an AI system from his direction and adopted by the project. Criterion 9 is the one exception: it is an AI system's generalization from the direction set for one principle. The lines marked *Why* are the writer's explanations, and the examples were chosen by the writer. Neither should be read as his words or his reasons.

**About the examples.** They come from the project. Every bound mentioned is a **draft**, an AI-written paper argument, unless the text says otherwise.

## Names used in the examples

- **Laver tables.** For each n there is exactly one operation ∗ on the numbers 1 to 2ⁿ with a ∗ 1 = a + 1 (and 2ⁿ ∗ 1 = 1) and a ∗ (b ∗ c) = (a ∗ b) ∗ (a ∗ c). The second law is called *left distributivity*. Each row of the table repeats with some period.
- **The Laver period statement.** As n grows, the periods of the first rows are unbounded. Laver proved it from a very strong large cardinal axiom. [Hu's preprint](https://hexagonmath.org/pdf/2612.03816v1) claims that, over Peano arithmetic, it is equivalent to a form of arithmetic soundness for ZF with a weak Wholeness Axiom. This is the model for the whole project, and its upper benchmark.
- **Full-Domain Triples (F).** For every k there is a finite left-distributive table with k marked levels. Every marked triple is realized by a row that is defined on everything below the triple's top level.
- **Replay Windows (RW).** A family of finite games in which the opponent may replay earlier decisions. **Conflicting Trees** is a later form of it with no game.
- **Deletion.** A family of finite sets obeying one identity, in which some indices must survive a given number of rounds of deletion. **Delayed deletion** is a different principle, about strings of bits that act on one another.
- **Unique normal forms (UNF).** A finite system of jumps that can copy one another, where undoing jumps always leads to a unique root.

## The statement itself

1. **Simple to ask.** *(Direction; that this weighs most is guidance.)* The whole statement should be short, and a small example should fit beside it. Count everything needed to state it: auxiliary notions, scores, procedures, parameters.
   - *Why:* a short question is one that people will think about. The proof may be as hard as it likes.
   - *Example:* Deletion is stated in a few lines, with a worked table for indices up to 10.

2. **Interesting without the set theory.** *(Guidance.)* A combinatorialist should care about it before hearing of large cardinals.
   - *Why:* otherwise the question is only a code for the axiom behind it.
   - *Example:* Conflicting Trees asks about the largest families of finite trees that pairwise conflict.

3. **Really finite.** *(Direction.)* Finite data and finite checks. No countable family, infinite strategy or infinite side condition may be hidden inside. Since 1 January 2027 there is one exception: a statement may ask *openly* for one countably infinite object, under the conditions in [Scope](#scope-since-1-january-2027).
   - *Why:* the surprise is that finite objects need large infinities.
   - *Example:* one version of Replay Windows speaks of computable colorings of integer tuples. The next form needs only one finite board size that serves every coloring.

4. **Not a model in disguise.** *(Direction.)* A larger size parameter must not mainly buy a larger piece of a model of the theory one hopes to recover. Calling the pieces graphs, games, tables or maps changes nothing. Ask what the finite object has to supply.
   - *Why:* any strong theory can be coded this way, so the strength would teach nothing.
   - *What is allowed:* finite approximations to one particular mathematical object, and proofs that rebuild models from the finite answer.
   - *Example of a failure:* an early graph principle, "First hits and partners", had rules for membership, witnesses and collecting. With the one rule that came from the large cardinal removed, the rest still had a proposed link to the soundness of ZFC.
   - *What happens to such ideas:* they are still recorded. The atlas may show them, drawn as the least elegant kind of principle, and Lean proofs about them are welcome. Since 1 January 2027 they may also be included in the collection, if they carry a visible mark of their own ([Scope](#scope-since-1-january-2027)). *(Direction.)*

5. **Few rules, and natural ones.** *(Direction.)* Each rule should come naturally to someone who studies the finite operation for its own sake. It should not be there only to help a lower-bound proof. Best of all, a few laws force everything.
   - *Why:* added machinery is the usual way in for a disguised model.
   - *Example:* two laws determine every Laver table.

6. **Quantifiers: no limit, but each one has a cost.** *(Direction; the details of the trade are guidance.)* A quantifier is a "for every" or a "there is". No candidate is ruled out for having many. Between two candidates that are otherwise alike, take the one with the shorter quantifier prefix, or with fewer unbounded switches between the two kinds. What follows the prefix counts as well: the plainer that part is, the better. These two aims can pull apart. No fixed rule says which wins, so say what was traded. Which classes are in scope, and when, is said in [Scope](#scope-since-1-january-2027).
   - *Why:* extra quantifiers can make a statement much simpler to read, and few quantifiers make it more concrete.
   - *Example:* "Moving words", a form of the Partial Swaps principle, says that a search of stated, bounded size succeeds for every n. One failed search would refute it. Purely universal statements like this are welcome and worth pointing out.

7. **Simple objects, surprising behavior.** *(Guidance; a preference, not a requirement.)* Each finite object is easy to build. The hard question is about periods, growth, separation or stabilization.
   - *Why:* this separates the difficulty of the question from the difficulty of the objects.
   - *Example:* each Laver table can be computed directly. Only the growth of its periods is hard.

8. **Symmetry inside the laws.** *(Direction; a preference.)* It is better if the laws themselves express the symmetry that gives the power.
   - *Why:* then no outside condition has to impose it.
   - *Example:* left distributivity says that each row respects the operation.

9. **No foreign ingredients.** *(An AI system's generalization, not a rule he set. The direction for Replay Windows alone was to do without the game and to reconsider the computability condition.)* A computability condition or a game inside the statement is a warning sign. Try to replace it by ordinary structure.
   - *Why:* such a part may be carrying the strength by itself, and it makes the statement harder to take in.
   - *Example:* successive versions of Replay Windows dropped a computability condition and then the game, ending as Conflicting Trees. The equivalence of Conflicting Trees with Replay Windows over Peano arithmetic is checked by a second reader ([report](../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md)).

## Where the strength comes from

10. **Strength from the cardinal's own ability.** *(Direction.)* Name the relationship that the cardinal makes possible. Show where it lives in the finite object. Say why it could carry the strength. A function that merely happens to be defined from the cardinal does not count.
    - *Why:* this is what makes the principle tell us something about that cardinal.
    - *Example:* the large cardinal behind Laver tables gives maps of the universe that can be applied to one another. The table keeps exactly that.

11. **Not tied to one mechanism.** *(Direction.)* Operations acting on operations, as in Laver tables, are one pattern. Others count equally.
    - *Why:* different large cardinals may show themselves in different ways.
    - *Example:* Conflicting Trees uses colorings and conflict between trees, and has no operation of that kind.

12. **Good reason to think ZFC cannot prove it.** *(Guidance.)* A proof from a large cardinal is only an upper bound. Unprovability in Peano arithmetic says nothing about ZFC.
    - *Why:* many statements first proved from strong axioms turn out to need much less.
    - *Example:* a finite principle about answering several game histories at once came from Woodin cardinals. ZFC was then found to prove it, by a draft argument, and it was retired as a candidate.

13. **A substantial lower bound.** *(Direction.)* The principle should give back something about an interesting large cardinal theory: its consistency, part of its soundness, or reflection. *Reflection* here means that statements of a certain simple form proved by the theory are true.
    - *Why:* this is the evidence that the strength is really needed.
    - *Example:* F implies such a reflection statement for ZF, over Peano arithmetic. This one is **Lean-checked**: theorem `f_implies_zf_reflection` in `lean/cardinals/Cardinals/Triples/InnerLower.lean`.

14. **Strictly below the Laver period statement.** *(Guidance, in line with his direction.)* A new candidate that implies the benchmark is set aside as a target. One that turns out equivalent to it adds length and no new strength. A proof that the benchmark implies the candidate leaves open whether the candidate is strictly weaker.
    - *Why:* the strength of the benchmark is already described. The aim is to represent other strengths.
    - *Example:* the benchmark implies delayed deletion, by an argument checked by a second reader ([report](../reviews/2026-12-31-claude-dd-laver-upper-pa-lower-summary.md)). Whether the converse holds is **open**.
    - *Limit:* this is a target for new candidates only. A proof that a known principle implies the benchmark is a result worth having, and one is being looked for in the case of delayed deletion.

## Its place among known results

15. **New.** *(Direction.)* Not an exact rediscovery, not a published open question, and not a principle whose strength is already known. Say what is new and name the nearest precedent.
    - *Why:* effort should go where nothing is known.
    - *Cautions:* similar bounds do not show that two principles are the same. A search that finds nothing does not prove priority.
    - *Example:* Conflicting Trees is set beside Taranovsky's finite games for determinacy. Those use an estimator, and Conflicting Trees does not.

16. **Different from Friedman's results on subtle cardinals.** *(Direction.)* Harvey Friedman [found finite statements](https://annals.math.princeton.edu/articles/13028) tied to the hierarchy of subtle cardinals. That region is a comparison, not a target.
    - *Why:* it is already well represented.
    - *Example:* a pair of principles called Exact and Cover was designed for larger cardinals, but a draft argument placed its main family in the subtle range. The result is kept, which is project practice. It no longer counts as a new calibration.

17. **Covers a part of the hierarchy not yet represented.** *(Direction.)* A find is worth most when its large cardinal had no finite principle before, here or in published work.
    - *Why:* the long-term picture is a range of finite questions of different strengths.
    - *Example:* a comparison of 31 December put the Woodin and Vopěnka regions first for this reason.

## Scope since 1 January 2027

This section says which statements may enter the collection at all. Criteria 1 to 17 then say how good they are. The words "may be included" mean exactly that: nobody has to include such a statement.

**The classes.** A statement is sorted by its unbounded quantifiers over numbers or finite objects. What follows them must be a check that a computer can finish.

- **Π⁰₁**: "for every x, the check succeeds". **Π⁰₂**: "for every x there is a y". These two stay the normal case.
- **Π⁰₃**: "for every x there is a y such that for every z". **Π⁰₄** adds one more "there is".
- **Σ¹₁**: "there is an infinite set of numbers such that", followed by a condition about numbers only. This is the one class here that speaks of an infinite object.

**Higher classes.** *(Direction; the wording and the examples are the writer's.)* A statement of class Π⁰₃, Π⁰₄ or Σ¹₁ may be included when it is a particularly good one. Examples of good reasons, alone or together:

- it has a strength that nothing else in the collection has;
- apart from its quantifiers it is simpler than the Π⁰₂ or Π⁰₁ statements it would stand beside.

*Example:* the infinite form of [Deletion](../principles/deletion.md) is Σ¹₁. It replaces "some index survives any given number of rounds" by "every index survives the first round".

**Finite pieces of models.** *(Direction.)* A statement may also be included when it openly builds finite pieces of a countable model of some theory. The condition is a mark that tells every reader that the statement ranks lower in interest, for want of simplicity. The mark must be a sign made for this purpose. An inelegant statement does not count as marked.

- In the texts, the mark is the phrase **model-fragment construction** in the column "kind" of [complexity and kind](complexity-and-kind.md), and the same phrase on the principle's own page.
- On the site, the mark has to be a visible sign of its own.

**What did not change.** *(The writer's reading.)* Criterion 4 still describes a fault in a candidate that is meant to be simple. A model fragment does not become a good principle by being marked. Statements above Σ¹₁, such as "every game of this infinite kind has a winning strategy", are still outside the scope.

**What to record.** For every new principle: its class as written, a lower class if one is proved (with the base theory and the source), and its kind. [Complexity and kind](complexity-and-kind.md) has the list so far. [Candidates under the wider scope](../results/program/wider-scope-candidates.md) lists older ideas that the change may let in.

## In short

The shortest version of the test uses criteria 1, 13 and 15: a question that is easy to state, a proof that it gives back a lot of strength, and no earlier publication of it. *(Direction.)* It sums up the list and does not replace it.

## How the guidance changed

**Stage one, 26 December 2026.** The aim was to find a new, simple finite question of the right strength. Five criteria were required reading: no model construction in the finite problem, simplicity, novelty, a real reason to doubt a ZFC proof, and a strength strictly below the Laver period statement. They were to be checked again whenever a rule was added, before a long proof, and when handing work over. A line that failed one of them was to be redirected.

**Stage two, from 28 December 2026.** The main work became proving things about F and RW. The criteria became optional reading for people designing new principles. They are no longer a reason to drop a proof. If ZFC turns out to prove F or RW, or if one of them turns out to imply the Laver period statement, that counts as a valuable result. The criteria stayed in use as the test for new candidates when the search went on.

**Stage three, from 1 January 2027.** The scope became wider, as the section [Scope](#scope-since-1-january-2027) says. Before that day no candidate was ruled out for the number of its quantifiers, but its objects had to be finite, so an infinite object was outside the scope. Statements that build pieces of models were recorded, and shown at most as the least elegant kind. Both kinds may now be included on the conditions given there. The criteria for a good find stayed the same.

Two points of detail on the first two stages:

- **Models.** The first stage already allowed proofs that rebuild models. The second stage encourages this more plainly. In both of these stages they are kept out of the finite statement.
- **Quantifiers.** Until 30 December the guidance leaned toward statements of the form "for every k there is a w", with purely universal ones also welcome. Since then there is no limit, as criterion 6 says.
