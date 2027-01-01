> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped, a sentence about private files restated. Not peer reviewed.

# Strong cardinals · What survives copying?

26 December 2026 · [Project criteria](../../../method/criteria.md) · [Original research question](../../program/questions-by-cardinal/README.md#strong)

**Redirect this investigation.** We have finite mathematics worth keeping, but no accepted example of a new, simple finite principle of intermediate large-cardinal strength. Start with the example below. The most ambitious consistency claim in this directory belongs to a rejected approach.

## The one bit worth remembering

Consider histories written as words on 1 and 2. Read a word from left to right, keeping a stack. Pop all strictly smaller letters before appending the next letter. Record whether the stack ever equals 21. For example, 211 and 212 both visit 21, though neither ends there. On this alphabet one can track the bit by remembering whether the first 2 has occurred and whether it was immediately followed by 1. A finite automaton's transition maps also suffice for concatenation.

Now allow one history to copy another. The operation comes from the action of an embedding on the **code** of another extender where that code is available. The [full finite word rule](extender-completions.md) is elementary. Its restriction to these inputs already forces a surprise. Write $x_n=1^n2$. For $1\le n<m$ the copy inserts a 2 after the first $n$ ones of the right input.

| Product | Result | Visits 21? |
| --- | --- | --- |
| $x_n*x_n$ | $1^n22$ | No |
| $x_n*x_m$ | $1^n2\,1^{m-n}2$ | Yes |

If $x_n$ and $x_m$ had the same state, the two products would have the same pair of input states and would have to give the same bit. **Every $x_n$ needs a different state.** This survives arbitrary choices for the undefined products. No distributive law is needed.

This proof also illustrates a trap. The separation is elementary. Unboundedly many required states by itself supplies no evidence of independence. The promising distinction is that copying and concatenation require radically different information about *the same histories*. Sections 7–9 of [the completion note](extender-completions.md) classify which single observations survive, and how the answer changes when copies require a total extender.

## Four ways a candidate left the program

| Experiment | What happened | Lesson |
| --- | --- | --- |
| Complete the partial copying operation at all depths | [One generator](extender-copying.md) already recovers LT in the draft argument. At depth three the mixed case has explicit finite completions. | Test the smallest subalgebra before adding structure. The strong-cardinal proof of the partial operation does not prove arbitrary-depth completion. |
| Preserve first replies while moving the observation positions | [The original F](F-and-Friedman.md) has proposed outer bounds matching Friedman's Proposition B. The lower reduction survives deletion of the extra return interactions. | This leaves equivalence open. The lower bound is evidence about the recursive search, with little evidence for a contribution from strongness. |
| Let copying generate its own descent | [The cell game](extender-cells.md) has a ZFC construction by ordered words. The same construction addresses the earlier splitting question. | Both games can exhibit serious ordinal complexity while missing the target. Check whether one can reserve the needed space in advance. |
| Give the entire restriction system a row | [Square copies](square-copies.md) has a proposed high lower bound, yet even the background copy supports a proposed interpretation of ZFC. | The marked finite tables are approximations to a model. Stop here, even as a route to a simpler statement of the same construction. |

## What to keep from square copies

For a row $f$ supported on a square $B_t=[0,t)^2$, the operator $D_t$ copies $f$ and clips its graph back to that square. Compare giving every $D_t$ an individual name with storing the entire map $t\mapsto D_t$ as a single row $d$ that itself can be copied. In the second case one parameter collects the answers for every subset and every seed simultaneously. That distinction is the part worth transplanting.

The draft denotes the versions by $Q_{\rm loc}$ and $Q$ respectively. These letters are local to this investigation. For $\mathrm{Str}(\alpha)$ meaning strength through $V_{\kappa+\alpha}$ as specified in the note, the **unreviewed** arguments propose, over ZFC,

$$
\mathrm{Str}(\omega+1) \Rightarrow Q
  \Rightarrow \mathrm{Con}(\mathsf{ZFC}+\mathrm{Str}(\omega)),
\qquad
\mathrm{Str}(\omega) \Rightarrow Q_{\rm loc}.
$$

If the arguments hold, the full version implies consistency of ZFC plus the local version. The fixed-point identity $s(d)[a][d]=d$ is derivable in the limit. The proposed distinction concerns collecting the operators. It gives no independent strength result for that identity. Any audit should check the internal existence of the extender and simultaneous countable completeness when the reconstructed universe has nonstandard natural numbers.

The program decision does not depend on that audit. The witness is built from successively deeper local equations and closure requirements. The background operations supply bounded abstraction, and the needed masks, code spaces and interpreted sets appear before the distinctive row enters the lower proof. Merely deleting logic vocabulary cannot repair this.

## Reading order and superseded questions

These are research drafts, including the proofs described as results in earlier notes. Later qualifications here take precedence over earlier suggestions. No claim of priority or formal verification is intended.

1. [Two moves and tournaments](strong-cardinals-and-tournaments.md) and [adaptive tournament records](tournament-records.md). A clean finite question survived the failure of several direct analogues. In game A a newly added opponent becomes another test. Two initial opponents require 11 players in the reported exhaustive check. The three-opponent case remained open in this work.
2. [Word traces](strong-word-traces.md), [copying codes](extender-copying.md) and [finite completions](extender-completions.md). The last note answers the preceding depth-three existence question positively. The [36-element table](completion-36.csv) and [51-element table with coherent restrictions](completion-51.csv) both have width two. Width is the optimal parameter claimed here. No minimality claim is made for their sizes.
3. [Moving a disagreement](moving-extender-observations.md), [crossing returns](crossing-extender-returns.md) and [Friedman comparison](F-and-Friedman.md). Even the crossing version has a proposed upper argument giving its consistency from a measurable cardinal. The last note sharpens the bound for the original F.
4. [Splitting rows](splitting-rows.md), [copying cells](extender-cells.md) and [ordinal analysis](extender-cell-ranks.md). In the first game the next **row address** descends, in the second the next **input** descends. Section 3 of the second note supersedes the first note's open ZFC question. The more precise ordinal calibration of the cell game remains a draft.
5. [Square copies](square-copies.md) records the model-fragment example for comparison. Its sections 5 and 9 explain the cost of the background algebra.

## A question to take forward

Can a finite algebra of histories generate its own moving observation positions, so that copying a family of restrictions has a detectable effect that copying each member separately misses? Require an independent description of the finite objects and exhibit the first example separating the two actions. Test whether a finite automaton, the ordered-word construction, or the one-generator Laver subalgebra settles the question. Avoid installing a universal language for naming all subsets to force the separation. There is no current independence claim for this question.

## Reproducing the finite checks

With Python 3.12 and assertions enabled, run the following in this directory. Only the standard library is used.

```sh
set -e
for check in check*.py; do
    python3 "$check"
done
tmpdir=$(mktemp -d)
python3 check-extender-completions.py --csv "$tmpdir"
cmp completion-36.csv "$tmpdir/completion-36.csv"
cmp completion-51.csv "$tmpdir/completion-51.csv"
```

All 11 scripts passed on Python 3.12.16. The two regenerated CSV files matched byte for byte. In particular the completion checker verifies all distributivity triples of both finite examples. The square-copy script checks one marked round and two deliberately corrupted examples. These computations do not verify the infinite constructions, consistency reductions or ordinal calibrations.

Links between the notes in this directory are relative. Background references to companion investigations point to their copies elsewhere in this repository. All definitions used by the checkers are local.
