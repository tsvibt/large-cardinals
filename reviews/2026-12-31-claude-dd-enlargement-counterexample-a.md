# Report: A counterexample to the delayed-deletion enlargement conjecture (widths 16 and 12)

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/laver-reversal-attempts/dd-enlargement-counterexample.md` and §1 of `results/delayed-deletion/laver-reversal-attempts/dd-trimming.md`, at commit 82e4558c5b5e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: there is a complete delayed-deletion board of width 16, and one of width 12, such that no complete board containing it has a subboard with Laver labels for the same starter
verdict: holds with repairs named

The one repair is to a false side remark that no step uses. The argument for the claim is correct at both widths.

## The claim as I understood it

A mask of width s is a set of kept positions. I read it as the map a that sends i to the position of the i-th kept item, with value s where there is none. Write d(a) for the first position that a moves. A board is complete if for all masks a, b on it some mask c on it satisfies c∘a = a∘b and d(c) = a(d(b)).

A Laver labeling at level m is a relation between the rows 1, ..., 2^m of the classical Laver table and masks. Row 1 is related to the starter h. Related pairs (i,a), (j,b) have some answer c related to i*j. Only the identity mask may be related to row 2^m. Masks may be left without a label, and one mask or one row may have several partners.

The enlargement conjecture says: for every complete board and every starter h on it, some complete board of the same width contains the given one and has a labeled subboard with the same h. The claim is that this fails at width 16 for h = (1,2,4,8), and at width 12 for h = (1,2,4,11). "No labeling" means at no level m. The claim does not say that DD fails to imply LT.

## What I read

- In full: the note on width 16, `verify-dd16.py`, `dd16-independent.cpp`, `check-dd12.py`, and the principle page `principles/dd.md`.
- `dd-trimming.md`: I checked the definitions and §1. I read §§2 to 5 but did not check them.
- `dd-versus-laver-tables.md`: §§1 to 3, for the exact wording of the conjecture and of the labeling.

## Checked

**Gap obstruction, both widths.** At width 16, x = (8,9,10,12,14,15). An answer c to (x,b) with b(2)=4, b(3)=5 has c(10)=14 and c(12)=15. Since c is strictly increasing where visible, c(11) has no value. At width 12, x = (4,5,6,8,10,11) gives c(6)=10 and c(8)=11, and c(7) has no value. So no complete board contains both x and such a b.

**Table laws.** The note cites Hu's preprint for three facts: v(i*j) = J_i(v(j)), J_i fixes q < v(i), and J_i raises v(i) ≤ q < m. I derived them from two standard facts, reduction modulo 2^k and the periodicity of rows:

- 2^k divides i*j exactly when the period of row i at level k divides j. That depends only on v(j).
- If k ≤ v(i), row i at level k is the identity row, with period 2^k. This gives the fixed part.
- If k > v(i), row i at level k increases strictly through values above i within one period. So the period is less than 2^k. With k = q+1 this gives the strict rise.

**First deletions define φ.** If v(i) ≤ v(j) and d(a) > d(b), then answering repeatedly with a on the left keeps the first deletion at d(b) < s, while the valuation rises to m. That contradicts the condition on the last row. This is correct. Each repetition uses an answer inside the relation, as it must. Every row has a label because i*1 = i+1. Equation (1), a(φ(q)) = φ(J_i(q)), follows from the first-deletion rule alone. Strict increase of φ below the end marker follows as written.

**Forced values, width 16.** From h(0)=1, h(1)=2, h(2)=4, h(3)=8 the argument gets φ(1)=1, φ(2)=2, φ(4)=4, then φ(3)=3, then φ(8)=8. At too low a level each step would give the end marker, which excludes m ≤ 8. Nine strictly increasing values from 0 to 8 are then the identity. Row 12 gives b(2)=4 and b(3)=5 for every mask b with that label. Levels above 9 change nothing, because the entries used are nonzero modulo 512. The remark about appending positions on the right also holds.

**Forced values, width 12.** Here φ(8)=11. Rows 16, 48 and 112 send the pair (4,5) to (5,6), (6,7), (7,8). Masks are strictly increasing, so each gap φ(q+1)−φ(q) for q = 5, 6, 7 is at least φ(5)−4. The four gaps add up to 7, so φ(5)=5. Row 12 finishes as before.

**Quantifiers.** The argument fixes any complete board containing x, any relation R and any level m. It uses x only as a mask of the large board, so it does not matter that x may have no label. No unbounded period is assumed.

**The exceptions are legal.** I checked by hand that x answers ((0,8),(1)) at width 16. I also checked both exceptional answers at width 12.

## Verified independently

I ran the three programs named above. All passed, with 469 masks (219,961 pairs) and 220 masks (48,400 pairs). I then wrote a separate script that treats masks as total maps. It took a few seconds and found:

- The program printed in §3 of the note passes, and its 469 masks are the same set that the C++ program prints.
- The 469-mask board is complete by a second test of the two equations.
- All eleven rows of the table of challenges in §3 are legal.
- At width 12, a generation that searches all 4,096 masks for each answer (shortest first, then smallest entries), with the two exceptions, also gives 220 masks. The result is complete, contains x, and has every position as a first deletion.
- The three table laws hold for all pairs at every level from 0 to 10.
- I listed every φ that satisfies equation (1) for h at levels 1 to 10. At levels 1 to 8 there is none, for either width. At levels 9 and 10 every φ that lets all rows act by increasing maps gives b(2)=4 and b(3)=5. At width 12 equation (1) for h alone leaves 20 candidates, and 4 remain after the other rows are used. So the extra step with rows 16, 48 and 112 is needed.
- The remark in §4 is right: the level-nine masks extended by zeros to width 16, with the full identity for row 512, form a labeled board with the same starter.

## Not checked

- §§2 to 5 of `dd-trimming.md`: the positive theorem for trimmed answers, and the bounds for four passes. The claim does not use them. I did not run `check-dd-trimming.py`.
- The survey in `dd-versus-laver-tables.md` that supports the conjecture through width nine. The claim does not use it either.
- I tried to look up Hu, §3.1, but the text could not be extracted. I did not compare the citation with the paper. Reduction modulo 2^k and the periodicity of rows are taken as standard. The laws derived from them are proved above.

## Findings

1. Place: `dd-enlargement-counterexample.md`, §1, the sentence on the orbit of the starter.
   Grade: error (the statement is false; nothing depends on it).
   Problem: it says that the orbit of h from 0 is 0, 1, 2, 8, 16. But h(2)=4 and h(4)=16, so the orbit is 0, 1, 2, 4, 16. The conclusion, that h survives three passes, is right.
   Repair: replace 8 by 4.
2. Place: `dd-enlargement-counterexample.md`, §2, "There is a nondecreasing φ with φ(0)=0, φ(m)=s"; the same in `dd-trimming.md`, §1.
   Grade: minor.
   Problem: level m = 0 is not mentioned. There the two values would conflict.
   Repair: say that at m = 0 the starter would carry the last row's label, which only the identity may have, so m ≥ 1.
3. Place: `dd-trimming.md`, §1, the 220-mask board.
   Grade: minor.
   Problem: the board is given only through a program that generates it. Unlike width 16, there is no printed list and no second program in the repository.
   Repair: print the 220 mask codes with a short check. My own generation agrees on the count, on completeness and on the presence of x.

Count: 1 error, 0 gaps, 2 minor points.

## What the result depends on

On no other result in this repository. It uses standard facts about classical Laver tables and two finite computations. The conjecture it refutes is stated in `dd-versus-laver-tables.md` (draft), §3.

## Verdict and confidence

**holds with repairs named.** The only repair that corrects a false statement is finding 1.

Confidence that the claim is true at both widths: about 99 percent. It would change if the intended conjecture allowed something excluded here: dropping masks of the given board, changing the starter, or inserting new positions between old ones. The note itself leaves open the version where masks may be dropped.
