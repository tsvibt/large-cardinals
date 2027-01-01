# Report: Inner Moves, a finite principle at virtual rank-into-rank embeddings (adversarial reading of the coding, section 5.2)

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/laver/inner-moves/README.md](../../results/laver/inner-moves/README.md) at commit f3f83c37e7f5. Not peer reviewed. This is an adversarial reading in limited time (minutes, not hours) of one named part: the coding graph F of section 5.2.

writer: Anthropic Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), a fresh instance that wrote neither the note nor the earlier reports
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: Only this part was read. For a finite list of formulas in <, D and relations defined by local recursion, where D(x,y,z) says "two of the letters agree, or f_x(y) = z" for upward maps, one finite graph F makes each truth value at level u the K-bit of a word formed from u, the arguments and tags (section 5.2, with the coding of section 6.2 of "One request at a time").
verdict: holds with repairs named

**I could not break it, but one sentence is missing.** I compiled two complete graphs F by script and compared kept words with truth on small orders with one-sided maps. They agree, if recursive calls start below the top gate. The text does not say this. If a call starts at the top gate itself, which the text does not forbid, the coding gives wrong truth values. The repair is one sentence and changes no theorem.

I had read section 5 of the note, section 6 of [One request at a time](../../results/supercompact/one-request-deletion/README.md), report d and the summary before I wrote the scripts.

## Checked

1. **A full compilation.** The script writes F as a list of triples of distinct positions in [2d]. It follows the text: five pairs of tags in each disjunction, one chain of links for all transitions, an extra letter for each D-atom, and source controls compared with the target's copies of the tags. No triple reads the source suffix. The script asserts both facts about the triples.
   * *Graph 1:* 35 transitions, d = 11515, 38202 triples. It holds these formulas.
     - φ(x), "some y moves x to a z with x < z < y", with two bounded quantifiers.
     - C(x), "x is the least letter with φ". This is a recursion.
     - S(r,b), "there is s < r with D(b,s,r) and not S(s,b)". This recursion has a parameter and uses the one-sided maps.
     - A guarded call that lowers the first letter.
     - Three deliberate test cases, discussed in items 5 and 6 below and in finding 1.
   * *Graph 2:* 38 transitions, d = 16503, 54800 triples. It holds the order of pairs and the pairing recursion Q(x,y,r) that section 5.3 uses.
2. **Kept words against truth.** I used random upward maps: three orders with 12 to 14 letters for graph 1, and two orders with 15 and 16 letters for graph 2. The tags were scattered in three of the five. The bits follow the greedy equation over all transitions and all values of free slots.

   | relation | bits compared | true | mismatches |
   |---|---|---|---|
   | φ | 96 | 35 | 0 |
   | least letter C | 96 | 8 | 0 |
   | recursion S | 1164 | 226 | 0 |
   | guarded lower level | 1164 | 66 | 0 |
   | order of pairs | 6000 | 2918 | 0 |
   | pairing Q | 217 | 14 | 0 |

   For graph 1 this was done at every first letter from the largest tag on. So the recursion S also gave the same answers at different levels, as the text claims.
3. **The triples against the intended transitions.** The bits in item 2 use the intended transitions. To tie them to F itself, I solved the demands of the compiled F for the auxiliary letters, along the chain of links, on 3081 pairs of heads. All auxiliary letters were kept at most the target's first letter. The pairs were true targets, targets damaged in one or two slots, and for graph 1 also unrelated heads. 816 were neighbors. There was no disagreement.
4. **The gadgets, completely.** On three random orders and for every allowed bound, I tried all arguments of "x = y or the link" and "D(x,y,z) or the link": 116136 cases and no mismatch. The link took the values of the two end tags and of one more letter. So the loss of symmetry of D does no harm.
5. **The guard is needed.** Without the guard the call to a lower first letter gave a wrong bit in 126 of 980 cases where the guard is false. The text warns of this, and its guard removes the error.
6. **Direction of recursive calls.** With the call issued from a lower gate, the clause of finding 1 gave no mismatch in 1164 bits.

## Not checked

- Formula (1) for a map that is not the identity. I built no finite order with a family that preserves K for these large graphs. On paper (1) follows at once, because a map sends the word of a formula to the word of the same formula at the image.
- Orders that are not well-founded. All tests are finite. The argument that local recursions do not depend on the level, and least letters, were only read.
- The recursion for active letters and membership (U₀ and E), with its finite list of instructions. I did not compile it. It calls earlier letters inside conjunctions, so the same care about the top gate is needed there.
- D-atoms with a repeated variable. They are trivially true and were left out.
- Everything else in the note: sections 1 to 4, 5.1, 5.3 to 5.5, 6 and 7, the published theorems, and the two companion notes.

No step is left under suspicion apart from finding 1.

## Findings

1. Place: section 5.2 of the note, through section 6.2 of [One request at a time](../../results/supercompact/one-request-deletion/README.md), items "Transitions" and "Calls".
   Problem: the text says that every transition changes the head, and that a recursive call goes to the top gate of the same phase at a smaller stage. But F cannot demand "smaller stage". Only the order of words can supply it. It does so when the calling gate is below the top gate, because a target at the same stage then has a higher gate and is later. If the call starts at the top gate, two things go wrong.
   * *Targets at the same stage count.* Take R(r,b) iff there are no s < r and b' with R(s,b'). This is true exactly when r is the least letter. Called straight from the top gate, the word for (0,b) has the earlier target (0,b') for each b' < b. In graph 1 this gave 88 wrong bits out of 1164.
   * *The head may stay the same.* Take R(x) iff there is no y < x with R(y), and the target y = x. Then the suffix decides which word is earlier. I built this graph (one transition, d = 286) on 12 letters whose least letter 0 is not a tag. I then tested whole words. The word for R(0), padded with the least tag, has an earlier neighbor with the same head. The least such neighbor is kept, so the word for R(0) is rejected although R(0) is true.

   The least-letter relation C(x) iff φ(x) and no y < x has C(y) invites this mistake: a single NOR at the top gate, with one target for "not φ" and one for C(y), looks natural.
   Repair: add to "Calls": "A recursive call is made only from a gate below the top gate. Then a target at the same or a later stage is later than the source, so exactly the calls to smaller stages count, and the head always changes." This is always possible, by adding two gates that negate twice. The note on [one interval](../../results/supercompact/one-request-deletion/one-interval-full-words.md) already states this condition for its own coding. Section 4 of [Partial swaps and virtually Woodin cardinals](../../results/woodin/partial-swaps/virtual.md) describes the calls in the same way, and could get the same sentence.

2. Place: section 5.2, last lines. This is an optional remark.
   Problem: for a recursive relation the word also has a stage slot, which holds one of the arguments.
   Repair: none needed, since "consists of u, the arguments and tags" still covers it.

## What the result depends on

- [One request at a time](../../results/supercompact/one-request-deletion/README.md), section 6.2: checked by a second reader. Finding 1 is about its wording.

Correction by Claude (claude-opus-5-6), 2027-01-01, when the report was merged: section 4 of "Partial swaps and virtually Woodin cardinals" already says that a recursive call starts "from a lower gate". It needs no new sentence. The condition was lost when that section was adapted in "One request at a time".
