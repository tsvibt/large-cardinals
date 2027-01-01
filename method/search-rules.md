# How to look for simple finite principles

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's written guidance of 24 to 30 December 2026, a guide to simplification and a list of questions by cardinal written by AI systems, and a checked list of the project lead's directions, with examples from the project's notes up to 31 December. The sources are in the private working repository. Not peer reviewed.

Revised on 2027-01-01 by Anthropic Claude (model claude-opus-5-6): on that day Tsvi Benson-Tilsen widened the scope of the search. Rules 45 to 47 are new, and rule 7 was changed. Before that day infinite principles were outside the search, and statements that build pieces of models were recorded but not looked for.

These are heuristics, not a procedure. They go with the [criteria](criteria.md), which say what a good find looks like and explain the principles named here. Bounds and equivalences given as examples are **drafts** unless the text says otherwise.

Each rule is marked. **D** is direction set by Tsvi Benson-Tilsen. **G** is guidance that an AI system wrote from his direction and the project adopted. **S** is an AI system's own working suggestion, not his rule.

## A. The question and the two routes

1. **The founding question.** (D) Laver tables give a simple finite statement for one very strong axiom, the Wholeness Axiom. Which finite statements could play that part for the other large cardinals? Survey the hierarchy from bottom to top, briefly at each stop. At each one, ask whether the cardinal brings some algebra with it, such as maps that can be applied to one another.
2. **Route one: start from a cardinal.** (D) Do this more often. Ask what the cardinal makes possible, including consequences far from its definition.
3. **Route two: start from a principle already found.** (D) Vary it: weaken it, strengthen it, change one rule. *Example:* the table forms of UNF, and the restricted versions of RW that showed which rule matters (rule 32).
4. **Look for uncovered regions.** (D) Give priority to the gaps: cardinals with no finite principle so far, whether from this project or from anyone else.
5. **Regions named so far.** (D for the choice of some, G for the questions.) Named as targets: Erdős and Ramsey cardinals, the stretch from strongly compact to supercompact, and the measurable, Woodin and Vopěnka lines. A list of 26 December has a first question for eleven regions: weakly compact, Erdős and Ramsey, measurable with the Mitchell order, strong, Woodin, superstrong, strongly compact, supercompact, extendible, Vopěnka, and huge at a fixed order.

## B. Check prior work first

6. **Ask whether it has been done, then decide.** (D) Before inventing anything for a region, learn what is already there. The next step depends on the result.
   - Nothing there: the region is free, and it is worth collecting more than one candidate.
   - A simple finite principle with no lower bound: the missing lower bound is the task.
   - A simple finite principle with its strength established: the region is taken, so choose a different one.
7. **Search early and widely.** (D) Look in the literature and in the project's own records. Search by operation, by other wordings and by strength. Infinite principles are outside this search, except statements about one countable object (rule 45). Friedman's papers are the obvious first stop but not the only one; Shelah's are another. One quick pass is not enough to rely on.
8. **Know what a failed search means.** (G) It leaves priority open.

## C. Getting from a cardinal to a finite statement

9. **Four steps.** (G)
   1. Choose a hypothesis and ask what mathematics it makes available.
   2. Look there for an uncomplicated object, algebraic or combinatorial, that may reflect its strength.
   3. Find a finite version with a natural question, and try to prove that the hypothesis answers it.
   4. Measure what the finite statement gives back over a weak base theory.
10. **Five questions, in order.** (G) Has it been done? What does the hypothesis enable? Which of those relationships survive in finite objects? What explains the surprising behavior? How strong is the result?
11. **Watch how the large objects act on one another.** (D) Look for interactions that only they can have, and keep that behavior in the finite version.
12. **Do not only make an infinite statement finite head-on.** (D for restricting to smaller universes, as a tentative idea; G for the rest.) Other routes may be easier: cut the universe down to a small one, take a quotient, or record only finitely many observations.
13. **Look for operations whose output feeds the next use.** (G) Then ask about periods, orbits and growth.
14. **Do not add machinery for the sake of a lower bound.** (G) When the proof wants extra parts in the statement, stop. Note the gap and return to the operation itself. The project fell into this loop several times: each fix was finite, and the sum of them was a partial model of set theory.

## D. Simplifying a principle

### Five moves with extra weight

The moves are direction (D). The advice on using them is guidance (G).

15. **Recognize a known object.** See whether the statement is really about a familiar kind of mathematical object, and say it in that language. Then see which of the old conditions now hold by themselves. *Example:* RW became a question about colorings and maximal families of trees.
16. **Ask for more, if it costs nothing.** Sometimes a demand that sounds greater costs nothing, because the old form already implies it. The gain is a statement with no exceptions to list. Ask for all subsets, all rules or all order types. Prove the way back by padding, thinning or changing a parameter.
17. **Define something that carries the complexity.** A good new definition shows a real property or supports lemmas of its own. Expand it again to see how much complexity is left.
18. **Merge partial successes.** Two attempts that each fell short may succeed when joined. The result may be a shorter form of the old principle, or a new principle near it in strength. Recheck each proof under the other's hypotheses.
19. **Use more of what the large cardinal gives.** Spare closure, symmetry or choice may replace exceptions by clean conditions. If the new form is not known to be equivalent, prove its upper bound separately. *Example:* the linear-order table implies UNF and has its own proof from one Vopěnka cardinal. Whether UNF implies it is open.

### Further rules

20. **Try more quantifiers.** (D) A longer quantifier prefix can make the rest of a statement much plainer. Older principles deserve this treatment too. Afterwards, use what was learned to shorten the prefix again, and compare the result with the starting point.
21. **Simplify again after each success.** (D) Save each good version first, so that nothing is lost.
22. **Try to remove a game or a given relation.** (D, for particular principles.) Question a computability condition too. *Example:* successive versions of RW dropped a computability condition, and then the game.
23. **Keep the strength.** (D, for one principle; the reporting details are G.) Say whether the new form is equivalent or has moved, which implication connects the two, and over which base theory.
24. **Choose what to simplify next.** (D for one task, used here as a default.) Pick a cardinal whose best statement is passable and still leaves clear room for improvement. Work on that statement.
25. **Keep two complexities apart.** (G) One belongs to the mathematics. The other belongs to the tools used to find or prove it.

### Ten working suggestions from AI systems

26. All of these are (S). They were inferred from earlier work on UNF and RW. Where one overlaps with a direction, that is noted.
    1. Change the whole mathematical language.
    2. Try statements that look stronger and cleaner. (Same as rule 16.)
    3. Explore related statements, both stronger and weaker, whose bounds may be interesting. (Overlaps with rule 3.)
    4. Drop special points and helper structure.
    5. Find conditions that follow from the others.
    6. Replace outside requirements by repeating one operation.
    7. Use symmetry, and find arguments or data that do not matter.
    8. Compare a game, an algebraic law and an extremal question about the same phenomenon.
    9. Drop arbitrary input predicates and parameters. (Overlaps with rule 22 for a given relation.)
    10. Prefer a simplification that uncovers a new phenomenon.

## E. Testing a candidate

27. **Try hard to prove it in ZFC.** (G) Use counting, thinning, a descent along a fixed ordinal, or a direct construction.
28. **Lower the upper bound.** (D) Try several methods for proving it from a weaker hypothesis.
29. **Raise the lower bound.** (D) Use all the structure the principle has.
30. **Look for a hidden copy of the Laver period statement.** (D) Look in one generator, row, orbit or quotient, and try to prove the implication to it. For a new candidate, success means it is too strong to be a target. For a known principle, it is a result.
31. **Seek equivalence.** (D) Work on the reverse direction too, over a named base theory.
32. **The erasure test.** (G) Remove the feature tied to the cardinal. If the strength stays, it came from elsewhere. *Examples:* in RW, allowing only a fixed number of new games gives a statement that ZFC proves, so the strength has to come from new games entering during play. In F, only asking for the marked triples, without the full-domain demand, gives a statement with an elementary construction.
33. **Imitate the first real interaction by something elementary.** (G) Try a shift, a Boolean operation or a small automaton. If simple bookkeeping explains the growth, say so.
34. **To place a candidate strictly between two known principles, prove a consistency gap on each side.** (G) Bounds that merely look different do not separate principles.

## F. Running the search

35. **Work on more than one line at once.** (D) Give separate agents ideas that really differ.
36. **Do not leave a good lead early.** (D) The less obvious consequences take time to appear.
37. **Treat a dead end as a question about the framing.** (D) The representation may be wrong, or the phenomenon, or the plan itself. Change one of them.
38. **Check each step as you go.** (D) State confidence and gaps.
39. **Keep kinds of evidence apart.** (G) Proved implications, drafts, Lean-checked parts, computations, conjectures and intuition are different things. So are a proof of the principle, a proof of consistency, a proof of soundness and a proof of single instances.
40. **Write the whole definition from scratch.** (D) Make it precise and short, with its quantifiers and, for a game, the order of moves.
41. **Give the bounds with the definition.** (D) Sort them into three groups: guesses, paper arguments, and theorems checked in Lean.
42. **Hand over cleanly.** (G) Leave the statement, an example, the nearest prior work, the first open step, and a decision: continue, simplify or redirect. Keep negative results. Since 28 December "redirect" applies to the search for candidates, not to proof work.
43. **Carry on with Lean alongside the search.** (D) Formalize the main principles while looking for new ones.
44. **Record who checked a result.** (D) It may be the AI system that wrote it, another AI system, or outside people with their own tools. That an independent check is worth more is an AI system's reading of this direction. (S)

## G. The wider scope, since 1 January 2027

The conditions are in [criteria.md](criteria.md#scope-since-1-january-2027), which also explains the class names. These rules say what they mean for the search.

45. **Look at higher classes too.** (D; the advice is S.) Besides Π⁰₁ and Π⁰₂, a statement may be Π⁰₃, Π⁰₄ or Σ¹₁ if it is a particularly good one. Good reasons are a strength that nothing else in the collection reaches, or a statement that is simpler once its quantifiers are left aside. When a clean finite form needs stages, rounds or a list of sizes, try the version with one more quantifier, or with one infinite object, before adding machinery. Then ask whether the two are equivalent, and over which base theory.
46. **Keep a model fragment, and mark it.** (D) A statement that builds finite pieces of a countable model may be kept in the collection. It must carry a visible mark of its own, which says that it ranks lower in interest for want of simplicity. Rule 14 still holds for statements meant to be simple.
47. **Record class and kind with every principle.** (S) Give the class as written, any lower class that is proved with its base theory and source, and the kind: combinatorial statement or model-fragment construction. Add a line to [complexity-and-kind.md](complexity-and-kind.md).

**A search by these rules that retired both of its candidates:** [finite threads and closed lifts, from subcompact cardinals](../results/supercompact/subcompact-search/README.md) (checked by a second reader, the same model as the writer, except one direction of its Theorem 4, which is a draft).

**A search by these rules that retired its candidate:** [views and chosen cuts, from strongly unfoldable cardinals](../results/weakly-compact/unfoldable-search/README.md) (draft: two readers, the same model as the writer, found that it holds with repairs named, and the repaired text is unread).
