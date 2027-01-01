# Report: No finite set of first moved numbers has strength (reader c, the repaired text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/unf/one-infinite-family/four-first-moved.md](../../results/unf/one-infinite-family/four-first-moved.md) at commit e381aed (SHA-256 beginning 10a3ce72c926). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6), for the first text and for the corrections after two reports, in separate jobs
reader: Anthropic Claude (claude-opus-5-6), a separate job that wrote no part of the note and no earlier report. It opened the earlier reports only after it had its own verdict
other vendor: no. The writer and all three readers are the same model, so they can share blind spots
claim: (Theorem 1) RCA₀ proves, as one sentence about all K ≥ 1, that a primitive recursive family with the row law answers all requests (a,b) with a < K, a ≤ b, b ≥ 1, and all (b,b) with b ≥ 1. (Corollary) RCA₀ proves that for every n one finite table with the row law answers all (a,b) with a ≤ b and 1 ≤ b ≤ n. (Theorem 2) There is an infinite primitive recursive set A of upper density 1 for which RCA₀ proves ID_A, with a primitive recursive family.
verdict: holds as written

## Verdict for each part

The parts with a star were rewritten after reports a and b.

| part | verdict |
|---|---|
| Section 3, codes, frames, morphisms, the square (1) | holds as written |
| Section 4, Lemma 1 | holds as written |
| Section 4, "Finitely many of each rank" * | holds as written |
| Section 5, conditions on the steps, and "T_n depends only on the steps before σ_n" * | holds as written |
| Section 5, order of the recursion, and (Init), (Ext), (Fun), (Len) * | holds as written |
| Section 6, Lemma 2; Lemma 3 with the remark that k and ξ are computed * | hold as written |
| Section 7, Lemma 4, the row law | holds as written |
| Section 8, Theorem 1, Corollary, Theorem 2 | hold as written |
| Section 8, "Base theory and size" * | holds as written |
| Section 9 | follows from the quoted results, under the assumptions the note states |
| Section 10 * | reproduced |

## Checked

**Finitely many of each rank.** Every nonempty code has at least one entry δ_j, because a < K_k. So |(k;δ)| > w_k > k is right. The size is also larger than each |δ_j|. It follows that a code of size at most r has k < r and fewer than r entries, all of smaller size. So the list for r comes from the list for r − 1. The frames follow in the same way, also when K_n = 0, where the rank is w_n.

**The order of the recursion.** I listed every call that the definitions make, and compared the numbers 2r (table) and 2r + 1 (map).

| value | what it uses | why the number drops |
|---|---|---|
| table, step C | T_n⟨Φ⟩ or T_k⟨Φ,δ⟩ | Lemma 1, parts 1 and 2 |
| table, step I | T_n⟨Φ⟩ and a map with target Φ | part 1 |
| table, step M | T_n⟨Φ·n⟩, two maps with target Φ·n, one map with target Φ | parts 3 and 1 |
| map, step C | maps with target Φ′, (Φ′,δ′) or (Φ′,δ′_a) | parts 1 and 2 |
| map, step I | a map with target Φ′, for n | part 1 |
| map, step M | maps with targets Φ′·n and Φ·n | part 3, and part 4 for the second |
| last point of any map | the tables of its two ends, of rank at most r | 2r < 2r + 1, with part 4 |

A table uses only maps of smaller rank r′, and 2r′ + 1 < 2r. So nothing goes round in a circle. A chain of calls that begins at 2r + 1 has at most 2r + 2 members, as the note says.

**What is proved at each rank.** The maps at rank r need the facts only at smaller ranks: (Init) for T_k⟨Φ′,δ′⟩ in step C, and (2) for φ·n in step M. Within one rank, (Fun) uses (Ext) for the same target once, in the case f = o. (Ext) comes first, so this is allowed. In the case f = ι_k(g), f′ = k(g′), the map for g′ at stage k extends the map for g′_a at stage n + 1, since n + 1 ≤ k and K_{n+1} = a + 1. That is what the composite needs.

**The list of steps.** Fix N. The family of all T_n⟨Φ⟩ with n ≤ N and step numbers below N in Φ is closed under every call. A step C calls T_k with k < N. Only the step M from n to n + 1 puts a new number into a code. That number is n, and n + 1 ≤ N. So T_N uses σ_0,…,σ_{N−1} only, although the recursion for a frame for n may visit tables T_k with k > n.

**The two inductions in RCA₀.** For one finite list, "the facts hold up to rank r" says something primitive recursive about finitely many frames and morphisms, with a primitive recursive bound. RCA₀ proves this by induction on r, with the list as a parameter. For the infinite list, "the first n steps satisfy the conditions" is decidable, since t_n and the constants are computed. The induction on n uses the facts for the list of length n. It does not use them for the infinite list, so the order is right. K is an argument, and a tower of height K exists for every K because RCA₀ proves that primitive recursive functions are total.

**The rest of the note.** I computed Lemma 1 again. Part 3 needs X_j ≥ 1, which holds. I went through equations (1) to (4), Lemma 2 (also with a nonempty code at place a), and all cases of Lemma 4. Row x′ lies below y, so it is the same row in T_k⟨Θ·k⟩ and in T_{k+1}⟨Θ⟩. In Theorem 1 each earlier b adds at least the row for (b,b), so b < t_n. In Theorem 2 every number in [t,t′) is a constant.

**Attempts to break it.** I looked for these and found none:

- a call that raises the number 2r or 2r + 1;
- a frame with codes that name later steps, for which (Init) or (Ext) fails;
- a hidden use of the conditions for a step that comes after the ones already proved;
- an unbounded search in the statement of Lemma 3;
- a request (a,b) whose answer has a member in [a,b]. The first moved value is t_n, and t_n > b.

## Computations

- The script beside the note ran again in 16 seconds. I added up its counts, and they are those of section 10.
- I wrote a separate program from sections 3 to 5. It is not kept here.
  - It made 218 random lists of steps with up to four constants at the start and more added later, and random frames with codes that may name any step of the list. It tested (Ext) on 81,400 maps, (Fun) on 450,909 pairs of maps (82,106 of them with a component ι at the top), and the square as an equation between maps 45,411 times. It tested the row law and (Init) on 13,593 tables, repetitions included. Groups of frames whose calls were nested too deeply were given up. There was no failure.
  - For lists that begin with two constants it recorded every call. Where the ranks could be written out as exact integers, it compared the numbers 2r and 2r + 1. They dropped in each of 19,157 calls. In 356,735 further calls the ranks were too large to write out, and nothing was compared.
  - It gave the last rows 5, 8, 10, 14, 17 for four constants and 3, 5, 6, 9, 11, 12, 16, 19 for three. Both agree with section 10, which gives lengths in the first case, one more than the last row. The longest auxiliary table in the run with four constants has 324 rows, as the note says.
- A copy of the note's script with limits 12,000 and 3,000 stops at the request (2,3) because of the depth, as section 10 says.

These are tests of examples.

## The gaps named by reports a and b

| finding | closed by | closed? |
|---|---|---|
| a1, b4: decidable statements, finitely many frames | end of section 4, the remark after Lemma 3, second paragraph of "Base theory and size" | yes |
| a2, b2: a map calls a table of the same rank | tables before maps, numbers 2r and 2r + 1 | yes |
| a3, b3: dependence on later steps, two inductions | "Conditions on the steps", third paragraph of "Base theory and size" | yes |
| b1: false conclusion about the length of the tables | section 10, second paragraph of the results | yes, and the new numbers are right |

## Not checked

- The lower bound for Deletion and the theory T that section 9 quotes, and the theorems of the source note. Theorems 1 and 2 do not use them.
- Whether the result is known. I did not search the literature. The note cites no published theorem.
- Anything in Lean.

## Findings

No error and no gap. Two remarks on wording.

1. Place: section 8, "Base theory and size", "So these functions are defined for every list."
   Problem: this means every list in which each step M(a,b) has a < K_n. That is asked in section 3 and not repeated here. Without it there are no codes of kind a for that step.
   Repair: say so.
2. Place: section 8, Theorem 2, "Then take all steps I(b) … and all steps M(a,b)".
   Problem: the order of these steps is not fixed, and the list should be one primitive recursive list.
   Repair: say that any fixed order will do. All of these steps satisfy their conditions in every order, because b < t′.

## What the result depends on

Theorems 1 and 2 and the corollary use only the definitions in section 1 of [the source note](../../results/unf/one-infinite-family/README.md). Section 9 uses Theorem 2 of that note (checked by a second reader, the same model as the writer) and the [lower bound for Deletion](../../results/supercompact/increasing-lists-lower-bound/README.md) (checked by a second reader, assuming earlier drafts).
