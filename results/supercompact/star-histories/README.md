> **Provenance.** Imported 2026-12-31. Source: branch cardinals/star-histories, commit 5d222c142e0f, path jobs/2026-12-26-star-histories/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped, two headings reworded. Not peer reviewed.

# Star histories and decreasing tuple patterns

Research summary · 26 December 2026 · [Project criteria](../../../method/criteria.md) · [Proof](free-patterns-general.md) · [Checks](CHECKS.md)

**Strict Star has a uniform finite construction.** The proof works for arbitrary word length and arbitrary ties among the lower letters. It also covers a family of rules where the two lower maxima agree. The general Star question remains open here.

The argument is a mathematical draft that uses finite induction formalizable in Peano arithmetic (PA). It proves existence of the boards directly. It has not been independently audited or formalized. The computations test particular claims identified in [CHECKS.md](CHECKS.md).

## The question

Visit a finite board of words of length $l$ in increasing order of their largest letter, called the date. At one date put the constant first, then use lexicographic order. A word joins the first acceptable center of earlier date still free for that date. If it cannot join, it becomes a center. A word that joined can never host. Acceptability depends only on the joint order of two words, including ties.

The board must contain every word on $n$ marked letters. For any selection of marks, take its words, add their centers, then look up the leaf of each included center at each date now represented, whenever it exists. The resulting histories of equally many marks must agree under increasing renaming, preserving marks and matches. Letters used below the first difference between the selections must agree literally and be fixed. Can we always choose such a finite board?

Write $x[h]$ for a word with date $h$ inserted into the blanks of row $x$. Let $p(x)$ be the largest remaining letter, or $-\infty$ for a constant. For a possible match $x[h]\to u[q]$ the [earlier reductions](background/star-histories-construction.md#2-two-general-reductions) leave the following cases.

| Allowed comparisons | Current result |
|---|---|
| $p(u)<p(x)<q<h$ | [Finite construction for every rule](free-patterns-general.md#6-consequence-for-strict-star) |
| $p(u)\le p(x)<q<h$ | [Sufficient condition (7)](free-patterns-general.md#7-a-step-into-the-equality-cases), including all rules where each type applying at equal lower maximum also accepts itself |
| $p(u)\le p(x)\le q<h$ | Open in general. [All two-letter rules](background/star-histories-construction.md#3-a-finite-construction-with-arbitrary-competition-among-row-types) are covered. |

## Why the strict case works

Both dates are above all the lower letters. We can first choose an answer row for every marked row, then put a copy of each changed answer at a private date. The hard part is keeping the answers free of arrows to one another.

This gives a separate finite theorem. Take $m$ labels of arities at most $D$ on increasing tuples. Allow any arrows defined by joint order type that strictly lower the maximum. Every marked tuple can stay fixed or follow one arrow so that the answers are free and satisfy the same renaming and pinning conditions. An alphabet of **at most $n+(n+1)mD$ letters** suffices.

For example, give unary labels the cycle $A\to B\to C\to A$, allowing any smaller target letter. Put $u<v$ below all marks. Send each marked $C$ to $A(u)$, each marked $A$ to $B(v)$, and fix the marked $B$ vertices. The only conceivable arrow between answers would start at $A(u)$, whose letter is too small.

The construction in [§§2–5](free-patterns-general.md#2-two-comparisons-on-answer-patterns) uses one pattern per input label. A right-to-left comparison controls two copies of the same pattern. A second comparison counts copied marks and fresh groups after the last copied mark. It orders the decisions across labels. If an earlier answer could point to a later one, the source label would already have been removed at a strictly earlier step. In the reverse direction, simultaneous removal at the target step handles equality. The slot order in §3 makes these conclusions hold for all labels at once.

## Open next steps

1. **Audit the proof.** Check [§4.4](free-patterns-general.md#44-the-two-bounds-on-c) when every source tie is used, including the case of no ties. Then check the simultaneous removal and shared templates in [§5](free-patterns-general.md#5-choosing-the-answers). The end of §4 gives a counterexample to a stronger equality claim.
2. **Try removing (7) with $p(x)<q$ still strict.** If two same-level rows accept only each other, the proposed private host can coincide with the earlier winner needed to protect it. The two-letter construction lets a row host before obtaining its own place. Can that work with arbitrary lower coordinates while keeping every low letter pinned?
3. **Treat $p(x)=q$ separately.** An applicant can take a place at a marked date before its own private date. The strict construction gives no control over that competition.

**Decision under the project criteria.** Redirect away from strict Star and the solved equality family as independence targets. The full question still has the [earlier upper bound](background/star-histories.md#5-strength-and-the-distinction-from-supercompactness) using finite orders of subtlety. No lower bound against ZFC follows. Adding repeated requests on all new letters would change the finite question and bring it closer to the Friedman principles discussed in [§8](free-patterns-general.md#8-checks-and-research-decision).

## Earlier work

The [original matching project](../finite-operations/README.md) motivated the question of reconciling choices on overlapping samples. This branch records the subsequent Star investigation. The following drafts preserve the earlier arguments and their historical open questions. The status above supersedes those recommendations.

* [Star histories](background/star-histories.md) gives the finite statement, the $6l$-mark extension argument, size lower bounds and the consistency upper bound.
* [Constructing star histories](background/star-histories-construction.md) gives the two reductions, the two-letter construction and the equivalence of strict Star with the free-set question.
* [Free sets for decreasing tuple patterns](background/free-patterns.md) gives the one-label bound, the thinning argument and the previous two-label search. Its conjecture about that algorithm's pass count is separate from the existence theorem proved here.
