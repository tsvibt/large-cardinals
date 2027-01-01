# Report: Delayed deletion, gaps in powers and the cost of Silver parameters

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/upper-bound-attempts/DD-factor-gaps.md` at commit c18ea3377fb6. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), report a of two; the other report was not read
other vendor: yes
claim: The proposed repair of the Silver-indiscernible construction for Delayed Deletion fails from three passes on, even if the whole finite orbit is named as a parameter. If further Silver indiscernibles may be named, and the maps preserve regular cardinals of L, at least B(k)-1-k extra ones between orbit points are needed, and this grows faster than every polynomial in k.
verdict: holds as written

## The claim in the reader's words

Take a family of increasing maps on an interval of ordinals, with a marker as top point. For each pair of maps and each finite list of inputs, the family has an answer that is correct on that list. The starter h is the restriction of an elementary map H from L to L that comes from an increasing map of the Silver indiscernibles. Its orbit u_0, ..., u_k is visible and consists of Silver indiscernibles.

Let y = u_1. Let X be the set of u_0, y, the marker and all visible values a(y) of maps a that first move y. Let M be the set of visible points of X that some retained map moves to another visible point. An earlier note shows that finiteness of M, with a rank that drops for answers, is enough to extract a finite board. The repair was to make M finite by naming more parameters in its definition.

The theorem assumes 0-sharp and says two things.

1. Suppose M is finite and definable over L from the whole orbit, ordinals below u_2 and finitely many Silver indiscernibles above u_k. Then k is at most 2. The other maps may be arbitrary increasing ordinal maps.
2. Suppose further Silver indiscernibles may be named and retained maps send regular cardinals of L to regular cardinals of L when the value is visible. Then a definition of a finite M needs at least B(k)-1-k distinct extra ones, strictly between orbit points. Here B(0)=1 and B(n)=B(n-1)+B(floor((n-1)/2)).

So what is refuted is a way to meet a sufficient condition. The theorem does not say that no board can come from Silver indiscernibles by other means. The note's own "Scope" paragraph says this, and the principle page says "in the form that was proposed".

## Checked

Read in full: `DD-factor-gaps.md`, all sections. Every step of sections 1 to 4, which carry the claim, was redone by hand.

- **Section 1, closure.** The five tests that show that retained maps preserve X were redone, including the case a(y)=y and the case of a map that moves the bottom point. Answers stay retained. The passage to products works on both sides, with d(ab)=min(d(a),d(b)). Products add no active point.
- **Section 2, factor lemma.** Items 1 and 2 follow by the stated tests. In item 3 the point e(p) lies strictly below h^r(p) because the value is visible. The second answer v shows that e(p) is active and is again a first move of a left factor. The choice of one point q for all finite lists is sound: the sets of possible values are nonempty, lie in the finite set M and shrink as the list grows. The order of quantifiers is right: one q, then all x below p. The lists range over the original order and not over X, which is needed.
- **Section 3, tree.** Visibility is kept at both children. The exponent 2r on the right comes from left padding. The leaf count satisfies the recursion, because floor((d-r)/(2r)) = floor((floor(d/r)-1)/2). Inequality (5), distinctness, and activity by the last left turn all follow. The sum telescopes to B(k)-1. The growth argument for B is correct.
- **Section 4, support.** The two shifts agree on all allowed parameters and disagree at x. The use for a member of a finite definable set, by its index, is correct.
- **Section 4, moving upper parameters.** An increasing index map that fixes the indices below the given one and has the required images exists, since the range of the index map of H^r is unbounded. The value below the indiscernible is fixed.
- **Section 4, cofinality at regular cardinals.** The supremum is taken in L for one fixed formula, over fewer than J(p) tuples, so it is below J(p) and definable from parameters in the range of J. By elementarity it is J(x) for some x below p. For a regular p that is not Silver, the bound J(p) < I' follows from support, and beta=I+1 is below p. So a split can occur only at a Silver point.
- **Section 4, separation.** The cases w=J(U) and w<J(U) both hold, also when J is the identity (d=r), where the hypotheses force w=U.
- **Section 4, the two conclusions.** For part 1 and k at least 3, separation puts the greatest indiscernible below q strictly between u_2 and u_3, and support says it must be named. Regularity of the auxiliary maps is not used there. For part 2, node points are regular by induction, splitting nodes are Silver, and the greatest indiscernibles of the leaves are all different. All leaves but the last in each interval contribute one extra parameter. Intervals with j at most 2 contribute none, so ordinals below u_2 do no harm. The variants for J_y, including the bound B(k-1)-k, are correct.
- **Fit with the construction.** Section 6 of `DD-fixed-hugeness.md` uses the index shift by omega, with u_i = I_(omega i) and marker u_(k+1). It meets the hypotheses on the starter and on the marker. Its maps between ranks of L meet the regularity condition.
- **Sections 5 and 6**, which the claim does not need: the criterion, the four-challenge contradiction at width 12 and above, and inequality (9) were also followed by hand. No fault was found.

Small computations with the reader's own script, not the one in the appendix:

- All ten rows of the table, and the telescoping sum for k below 200, are right.
- The factor lemma and the tree of section 3 were tested on the complete boards of critical-point masks of the Laver tables with 8, 32, 128 and 256 elements. They held in all 161 cases of the lemma and all 139 trees. The longest orbit there has 3 passes, so this tests few splits.
- The criterion (6) agrees with direct search at widths 1 to 7.
- The four challenges of section 5, with arbitrary answers, have a solution at width 11 and none at width 12. With shortest answers there are 3 chains at width 11 and none at widths 12 to 14, as the note says.

## Not checked

- `DD-terminal-intervals.md`: section 1, the statement and proof of Theorem 1, and section 5 were read to see what the repair was for. The refutation uses only the closure facts of its section 1, which were redone. Theorem 1 was not audited.
- `DD-fixed-hugeness.md`: only the passages of section 6 on the starter, the labels and the lowering of targets were read.
- The standard facts about Silver indiscernibles under 0-sharp (closed class, generation of L, induced elementary maps, regularity in L) are used as known. The cited section of Martin's book was not opened. The cited answer by Goldberg could not be fetched. The note gives its own proof of the case it needs, and that proof was checked.
- The script in the appendix was not run.

## Findings

No error. No gap. Three minor points.

1. Place: section 4, the theorem, list of allowed parameters.
   Problem: minor. M depends on the marker s, but s is not in the list unless it is a Silver indiscernible above u_k or definable from the allowed parameters. In the construction at issue it is such an indiscernible, so nothing fails.
   Repair: say that the marker counts as a parameter and must be of one of these kinds.
2. Place: section 4, "Applying these facts", last sentence of the first paragraph ("For the shift through consecutive indiscernibles ...").
   Problem: minor. The sentence needs k at least 3, which is not repeated there. With k=2 there is no point u_3.
   Repair: add "for k at least 3".
3. Place: the opening "Status" paragraph, last sentence.
   Problem: minor. The growth statement is given without the assumption that the maps preserve regular cardinals of L. The theorem and section 7 state it.
   Repair: add the assumption.

## What the result depends on

- The standard theory of Silver indiscernibles under 0-sharp, in ZFC.
- For its meaning as a failed repair, and not for its truth: Theorem 1 of [DD-terminal-intervals.md](../results/delayed-deletion/upper-bound-attempts/DD-terminal-intervals.md), draft, and the construction in section 6 of [DD-fixed-hugeness.md](../results/delayed-deletion/upper-bound-attempts/DD-fixed-hugeness.md), draft.

## Confidence

About 95 percent that the theorem of section 4 is true as stated and that the written proof establishes it. What would change this: a family that meets the hypotheses, with k at least 3 and M finite and definable from the orbit alone; or a fault in the cofinality step at a regular cardinal that is not Silver, on which the count in part 2 rests. Part 1 does not use that case and is the safer half.

The reader changed no status line. That is left to the job that combines the two reports.
