# Report: A counterexample to the delayed-deletion enlargement conjecture

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/laver-reversal-attempts/dd-enlargement-counterexample.md` and §1 of `dd-trimming.md` in the same folder, at commit 82e4558c5b5e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes
claim: see the next section
verdict: holds with repairs named

One repair is needed: a wrong number in the orbit of the width-16 starter. The refutation does not use it.

## The claim as I understood it

A mask of width $s$ is a strictly increasing list $a$ of positions below $s$. Missing entries are read as the end marker $s$. $d(a)$ is the first position that $a$ moves. An answer to $(a,b)$ is a mask $c$ with $ca=ab$ (right factor first) and $d(c)=a(d(b))$. A board is complete if every ordered pair in it has an answer in it.

A labeling at level $m$ is a relation between the row numbers $1,\ldots,2^m$ of the classical Laver table and masks of the board. Row 1 is related to the starter $h$. Any two labeled masks have some answer labeled by the table product. Only the identity may carry the label $2^m$. A mask may have several labels or none, and a label may have several masks.

The enlargement conjecture is stated in `dd-versus-laver-tables.md`, §3. It says that every complete board containing a starter lies in a complete board of the same width, some part of which has such a labeling with the same starter.

The claim is that this is false:

- at width 16, for $h=(1,2,4,8)$ and a complete board of 469 masks that contains $x=(8,9,10,12,14,15)$;
- at width 12, for $h=(1,2,4,11)$ and a complete board of 220 masks that contains $x=(4,5,6,8,10,11)$.

What is proved is stronger. No complete board of that width that contains both $h$ and $x$ has a labeling, at any level. The claim does not say that DD fails to imply LT.

## What I read

- In full: `dd-enlargement-counterexample.md`, `verify-dd16.py`, `dd16-independent.cpp`, `check-dd12.py`, and the page `principles/dd.md`.
- In `dd-trimming.md`: the definitions and §1 line by line. They carry the width-12 claim.
- In `dd-versus-laver-tables.md`: §§1 to 3, for the conjecture and the meaning of a labeling.
- In Hu, *Classical Laver tables and the Wholeness Axiom* (the cited preprint): §3.1, pages 7 and 8. I looked this up.

## Checked

**The gap obstruction (§1).** It follows from $ca=ab$ alone. At width 16, $b(2)=4$ and $b(3)=5$ force $c(10)=14$ and $c(12)=15$, which leaves no value for $c(11)$. At width 12 they force $c(6)=10$ and $c(8)=11$, which leaves no value for $c(7)$. All the values are visible, so the end marker offers no escape.

**The facts about Laver tables.** The valuation law, the critical point, strict increase before saturation and projection are all in Hu §3.1 in the form used. They are stated for each finite level, without the assumption that periods are unbounded. I also rederived the law: $v(i*j)\ge t$ holds exactly when the period of row $i$ at level $t$ divides $j$, and that period is a power of two. My own tables confirm the valuation law and the strict raising at every level from 1 to 11.

**Rigidity of labels (§2).** I went through each step.

- All labels occur, because $i*1=i+1$ cyclically.
- If $v(i)\le v(j)$ and $d(a)>d(b)$, the first deletion stays at $d(b)$ while the valuation rises to $m$. This contradicts the rule for the last label. The rule is used for some answer, as the definition gives, and not for every answer.
- So $\phi$ is well defined, equation (1) holds, and $\phi$ is strictly increasing until it reaches $s$.

**All levels at once.** The level $m$ is not assumed to be 9. The visible values of $h$ give $m>1$, $m>2$, $m>4$, $m>8$ in turn. The valuations used are below 9, so projection keeps them at every higher level. A lower level would put the end marker where $h$ has a visible value.

**Width 12.** The values of $h$ give $\phi(q)=q$ for $q\le4$ and $\phi(8)=11$. Masks labeled 16, 48 and 112 send the pair $4<\phi(5)$ to the next three consecutive pairs. A strictly increasing map does not shrink visible gaps. So four gaps with sum 7 are each at least $\phi(5)-4$, and $\phi(5)=5$. Row 12 then gives the forbidden mask. The text rightly does not claim that all gaps are nondecreasing.

**The unlabeled mask $x$.** The argument needs an answer to $(x,b)$ somewhere in the enlarged board. Completeness of that board gives it. It does not need $x$ to have a label.

**The remark on wider boards.** Appending positions on the right, with $h$ and $x$ kept as prefixes, leaves every value used unchanged. The remark holds.

## Verified independently

I wrote a separate script that treats masks as functions with an end marker. It shares no code with the files under review.

- The printed rectangles give $80+288+80+14+7=469$ distinct masks, with codes 278 and 55040 among them. All 219,961 ordered pairs have an answer inside the set.
- All 11 rows of the table of challenges are legal, and each uses only masks already obtained.
- At width 12 I generated the board by scanning all 4,096 masks for the smallest legal answer, with the two stated exceptions. Both exceptions are legal. The sizes are 1, 2, 4, 11, 30, 65, 122, 160, 216, 220. All 48,400 pairs have answers, and every position from 0 to 12 occurs as a first deletion.
- I listed all candidate maps $\phi$ with $\phi(0)=0$ that fit the values of $h$. Width 16 leaves one map on indices 0 to 8, the identity. Width 12 leaves 20, with $\phi(5)$ from 5 to 8. The gap tests for rows 16, 48 and 112 leave 6, all with $\phi(5)=5$. So those rows are needed.
- The replacement example in §4 is right. The zero-extended level-nine actions with the full identity form a complete board of 141 masks at width 16, with the same starter.

I also ran the files under review. `verify-dd16.py`, `check-dd12.py`, the C++ program and the snippet printed in §3 all pass. The C++ output equals the printed set of 469 masks.

## Not checked

- `dd-trimming.md` §§2 to 5: the length lemma, the positive theorem for trimmed boards, the bound 263, and the legitimacy of trimming. The program `check-dd-trimming.py` was neither read nor run. The counterexamples do not depend on any of these. This report says nothing about them.
- The survey of widths up to nine in `dd-versus-laver-tables.md`.
- Hu's proof of the basic lemma on Laver tables (existence, projection, periods). I took it as standard.
- Whether width 12 is the least width at which the conjecture fails. The files do not claim it.

## Findings

1. Place: `dd-enlargement-counterexample.md`, §1, the sentence after the display of $h$ and $x$.
   Grade: **error** (harmless).
   Problem: the orbit of 0 is given as $0,1,2,8,16$. But $h(2)=4$, and $h(4)=16$ because $h$ has only four entries. The orbit is $0,1,2,4,16$. The conclusion, three surviving passes, is still right. No later step uses the orbit; §2 uses the correct values $h(0),\ldots,h(3)=1,2,4,8$.
   Repair: replace 8 by 4 in that list.

2. Place: `dd-enlargement-counterexample.md`, §2, "There is a nondecreasing $\phi$ with $\phi(0)=0$, $\phi(m)=s$"; the same in `dd-trimming.md`, §1.
   Grade: **minor**.
   Problem: for $m=0$ the two conditions conflict, so the level must be positive. At level 0 the row numbers 1 and $N$ coincide, and the starter would have to be the identity.
   Repair: add "level 0 is impossible, since $h$ is not the identity".

3. Place: `dd-trimming.md`, §1, the paragraph on the verifier.
   Grade: **minor**.
   Problem: the width-12 board is neither printed nor checked by a second program, unlike the width-16 board. A reader must run the one generator to see it.
   Repair: print the 220 masks. The independent run above already supplies the second check.

Total: 1 error, 0 gaps, 2 minors.

## What the result depends on

- The definition of a labeling and the conjecture in `dd-versus-laver-tables.md` (draft). Only the statements are used. The rigidity argument is proved again in the files read here.
- Elementary facts about finite Laver tables (Hu §3.1, a preprint).
- Finite computations, repeated here by separate code at both widths.

No other result of this repository is used. The sentence on `principles/dd.md` about this refutation matches what is proved, including that DD ⇒ LT stays open.

## Confidence

About 99% that the enlargement conjecture, as stated, is false at widths 16 and 12 by this argument. The proof is short, and the finite part is easy to repeat. Two things would change my mind: a different intended meaning of "labeling" or "enlargement" (for example, one that lets masks be discarded, which the text itself excludes), or an error in the standard facts on Laver tables.
