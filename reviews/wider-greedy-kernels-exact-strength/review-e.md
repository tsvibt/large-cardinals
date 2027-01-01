# Report: Greedy kernels on a countable order, and the exact strength of Greedy Words (reader e, an attempt to break one part: GW_m and the countable order)

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/vopenka/greedy-kernels/README.md](../../results/vopenka/greedy-kernels/README.md) at commit f3f83c37e7f5. Not peer reviewed. This is an adversarial reading, in limited time, of one named part: the equivalence that Corollary 3 takes from [quantifiers.md](../../results/vopenka/greedy-words-swaps/quantifiers.md).

writer: OpenAI Codex (GPT model, version not stated) for the proof read here; Anthropic Claude (claude-opus-5-6) for the note that uses it
reader: Claude (claude-opus-5-6), a fresh run that wrote no part of either note
other vendor: yes for the proof read here, which Codex wrote. No for the note that uses it: writer and reader are the same model
claim: (the part of Corollary 3 that is taken from quantifiers.md) For each fixed m ≥ 1, ZFC proves that GW_m holds if and only if GK_m holds
verdict: holds as written

I could not break it. I wrote out the pattern list for the direction from GW_m to the order, ran it on small alphabets, and checked the ultraproduct, the compactness step, the order of choices in both directions, the reach of the rows, the size bound and the number of intervals.

The verdict covers only this equivalence, for fixed m. I had seen the summary and report d before I started, because they name the part to be read.

## Checked

### From GW_m to the order: the pattern list

A pair (s,t) says: letter s of the later word equals letter t of the earlier word. A word has the registers, in this order,

z, tags T0 < … < Tk, phase, w-block, gate, comparison, flag, data, u, v,

and the appended letter is the product uv. T0 is the least letter. The other tags can be taken from the first interval, which has infinitely many letters in the limit.

Every pattern contains three groups of pairs.

- **Tags:** (Ti,Ti) for all i.
- **Guard:** (phase,Tp), (gate,Tg), (flag,Tf). With the tag pairs this says that the later word has phase Tp, gate Tg and flag Tf.
- **Target:** one pair (source register, target register) for each target register that is not free. A constant Ti is written by the pair (Ti, target register). Registers not mentioned in the table get T0.

"Kept" is NOR: a word is kept when none of its possible earlier targets is kept. A terminal is a word whose control values occur in no guard, so it is always kept.

| step | what the patterns prescribe | why the target is earlier | the word is kept when |
|---|---|---|---|
| gate | lower gate; copy w-block and data | gate drops | no target is kept |
| x = y | terminal at a lower gate; x and y both go into one data slot | gate drops | x ≠ y |
| xy = e | terminal at a lower gate; u gets x, v gets y, and e is matched to position d+1 | gate drops | not xy = e |
| x < y | the state has comparison y; the terminal has the same phase, block and gate, comparison x, higher flag | exactly when x < y | not x < y |
| no y with S(x,y) | lower gate, y free in one data slot | gate drops | no y has S(x,y) |
| call to an earlier relation | lower phase, top gate, all else reset | phase drops | negation of the called bit |
| root C(w) of a kernel | B(w,v): same phase and block, lower gate, v free in the data | gate drops | no v has B(w,v) kept |
| bracket N(w,v) | C(v): same phase, block gets v, top gate | exactly when v comes before w | not (v before w and C(v) kept) |
| query Q(z,x) | z goes to data, register z gets T0, lower phase | z drops or stays, then phase drops | negation of the next bit |

B(w,v) is built with gates from R(w,v), which is a call to a lower phase, and from the negation of N(w,v). So C(w) is kept exactly when no earlier v has R(w,v) and C(v) kept. This is the kernel equation, and no induction along the order is used.

I tried these ways to break the list.

- *The case v = w in the bracket.* The block is equal and the gate rises, so the target is later. Right.
- *Short words padded in the block.* Both sides are padded with T0, so the order is the order of the unpadded words.
- *An outside letter z equal to the least letter.* The tags are copied and the phase drops, so the target is still earlier.
- *Extra matches.* All tags are copied and every register that is not free is prescribed. A well-formed word therefore has only the intended targets. Malformed words are never reached from a well-formed one.
- *The product test when z carries an outside letter.* The product uses only u and v, at the end of the word. There is no conflict, also for short relations.
- *Least elements.* Only the free register varies among the targets, so the first kept match gives the least value. That match is a word over the next stage.
- *Preservation.* In a query, the phase, gate and flag are tags and the unused registers are T0. All are below a late critical point and stay fixed. So the query bit is preserved with z moved or with z frozen. All later steps are only about being kept and need no preservation.

**A mechanical check.** I wrote these patterns as plain sets of position pairs for one example and ran the greedy rule on them. The script only computed the words it needed, and a free register ran over the whole alphabet. The example is the kernel on pairs of the graph R((a,b),(c,e)) = "ac = e or e < b", then "no y has K(x,y)", then queries with an outside first letter, and an equality test. It has word length 21 and 16 patterns. On 12 random partial product tables with 8 or 9 letters there were 2660 tests. There was no disagreement in the kept bits or in the first blockers of the roots. The alphabets are finite and the tables do not obey the copying law. So this tests the pattern list only, not the jumps. The script is not in the repository.

### From GW_m to the order: the limit

- *Fixed before the limit.* A finite set of requests gives one word length d and one pattern list. GW_m is then used for this d and list and for every n. This is the order of quantifiers in GW_m.
- *The union of the stages with standard index.* Products of two letters of stage i, and the first blocker of each word over stage i, lie in stage i+1. So for a word over the union, "no earlier kept match in the dictionary" and "no earlier kept match in the union" are the same. Extra words of the dictionary do no harm.
- *The reach of a row.* For standard i < j the row tests all letters of stage n−1 up to b_j. Here n is nonstandard, so this covers every letter of the union up to b_j. The images lie in the union, because they are products.
- *The order of choices for good.* Given a bound b and finitely many outside letters, take i with these letters in stage i−1 and with b_i ≥ b and b_i above the tags. Put c = b_i. Only then is t given. Take j > i with b_j ≥ t, and restrict the row to letters up to t. It sends c past b_j, so past t. This works for t = c too. The outside letters may lie in any interval, as GK_m needs for its constants.
- *Images stay in the segment.* Rows are increasing and the image of b_j is in the interval, so all images are below its upper end.

### Compactness

The language has <, H, one symbol for each finite expression built from <, = and H by Boolean operations, substitution, projection and kernels, and constants for the m−1 cuts. The axioms are the order axioms, the defining clause of each expression, least elements in nonempty sections, and the clauses for good. All are first order. The statement "for all b there is c such that for all t there is a name a" quantifies over points only.

A finite part mentions finitely many expressions. Add the expressions they are built from. The list above then gives a model of this part. The stages of an ultraproduct may be uncountable, but a countable model of the whole theory exists by compactness and Löwenheim–Skolem. It is infinite because a good segment has no last point.

The text asks for a "finite number of frozen parameters". GW_m freezes one letter at a time, but one c serves for all letters of the earlier stage. That is the reading the proof uses. A tuple of parameters is turned into one letter by the pairing relation, so a test with several constants is also covered.

I checked the pairing relation too. At a first failure the relation would have to append the next pair, so there is no failure. If a pair were missing, all indices in use would lie below a critical point c above that pair. Then the least unused index would receive the missing pair. This uses jumps for the whole order only, and no constants. A kernel of a graph with constants is a section of the kernel of the disjoint union over all values of the constants. So adding all sections keeps the family greedily closed.

### From the order to GW_m

- *The product.* At b = p(r,p(a,t)) the row refers only to rows with smaller name, since the inputs up to t and their values are below b. The codes p(r,q) are unbounded for fixed q. A jump that preserves the product triples therefore gets a name above all its inputs and values, and passes the copying test.
- *The stages.* In each stage insert the interval minima or the earlier stage, its products, first blockers and the row names due. After that choose in each interval a critical point above everything inserted there. This is possible because critical points are arbitrarily high in L_{<h}, so they can be taken above the lower end of the interval. The row for (b_i,b_j) is chosen when b_j exists, and its name enters stage j+1 ≤ n. For j = n−1 the images of stage n−1 enter stage n before its maxima are chosen. All of requirements 1 to 3 follow, with b_j < ab_i ≤ ab_j and ab_j in the same interval.
- *Many tests at once.* The kernel with each of finitely many frozen first letters, and the product relation, are put into one test with the first few points of L as tags. These points lie in every good segment, because such a segment has no last point.
- *The finite dictionary.* Take all words over the last stage and their first blockers. A blocker is itself kept in L, so no kept word of the dictionary blocks it. Every other rejected word still has its original first blocker. Keeping all products that serve as appended letters makes every comparison the same as before. The copying law concerns triples and passes to the smaller alphabet.

### The number of intervals

Cuts h_2 < … < h_m give the intervals L_{<h_2}, [h_2,h_3), …, [h_m, end): m intervals from L and m−1 proper segments. No interval is empty, since a good segment is nonempty and the cuts differ. In the other direction the first letters of intervals 2 to m are the cuts. They are in stage 0, so they are in the union, and they are different. For m = 1 there is no cut. The count is exact in both directions, with no interval lost.

### The bound

The equivalence needs no size bound: GW_m gives a witness for every n, of any finite size. The Π⁰₁ form does need one. It is the recursion for s_i in [section 3 of the source](../../results/unf/copying-jumps/Vopenka-greedy-words.md#3-claims-and-size-bound). I checked it term by term. Stage 0 has at most 2m letters. Stage i+1 adds at most m maxima, s_i² products, d·s_i^d letters of blockers and mi row names. There are at most mn² jumps, so mn²s_i covers the images. The m maxima of each stage are kept, so the thinned stages have the same b_i. The final count s_n + 2(d+1)s_n^d covers the blockers and the appended letters.

## Not checked

- Everything else in the claim: Theorem 1, Corollary 2, and Lemmas 4, 5 and 6 of the note.
- The version for all m together, and the second part of quantifiers.md, "A graph with a relation algebra".
- The other forms of GW_m (swaps, half the products, sparse swaps), and the bounds of GW_m by Vopěnka cardinals in sections 4 to 9 of the source.
- The equivalence over theories weaker than ZFC.
- Ultraproducts, compactness and Löwenheim–Skolem are taken as standard.
- The mechanical check ran one example. It did not test a jump, a row or an infinite order.
- There is no step that I suspect and could not settle.

## Findings

No error, no gap and no needed repair. Two optional remarks on wording:

1. Place: quantifiers.md, "Recovering finite GW", the words "Begin with the interval minima. At each stage …".
   Problem: a reader could take stage 0 to be the minima alone. Requirement 3 with i = 0 needs the maxima of stage 0 to be critical points. The words "at each stage" do include stage 0.
   Repair: not needed. One could write "stage 0 consists of the minima and one critical point in each interval".
2. Place: quantifiers.md, "From GW to the closures", the words "finite number of frozen parameters".
   Problem: it can be read as several letters frozen in one word. What is meant, and what GW_m gives, is one letter at a time, with one critical point for finitely many such letters.
   Repair: not needed. Half a sentence would do.

## What the result depends on

- This part: standard theorems of logic only. Nothing else in this repository is assumed.
- Status of the equivalence for fixed m: checked by a second reader ([summary](../2026-12-31-claude-gw-equivalent-forms-summary.md)). This report does not change it.
