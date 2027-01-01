# Report: Common-Source Copies from a regressive ω-Erdős property

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/supercompact/exact-and-cover/source-exact.md`, `source-cover.md` and `common-source.md` at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: ZFC with an inaccessible cardinal that has the regressive ω-Erdős property proves both the Exact and the Cover version of Common-Source Copies, and this hypothesis lies below one measurable cardinal in consistency strength. Over PA, each version implies the matching original return-map principle.
verdict: holds as written

Errors: 0. Gaps: 0. Minor remarks: 6.

## The claim as I understood it

A board is a finite chain of points, with letters at the points and a finite family of words of length r. A letter is plain, or it carries a partial increasing map that never raises a point. Each word gets a score by recursion on height. The score is the least first-letter height nominated by a list of t lower words that passes a test. If no list passes, it is the height of the word.

For all positive r, t, n and every test, some board has marked sets C < H < Q of sizes n, 2n, n with these copies: C onto each n-element subset of H, and h_n, ..., h_{2n-1} onto Q. A copy moves points and letters below its source top, obeys the graph law (undefined inputs included) and preserves the scores of all words through the source top. A return map sits as a letter at each target mark. In Exact it is the inverse of the copy. In Cover it is an increasing map defined on the range of the copy, with values below the first target mark.

The hypothesis is an inaccessible Λ such that, for each club D in Λ and each coloring of nonempty finite subsets of D by ordinals below the first point, some increasing ω-sequence in D has colors that depend only on size. The base theory is ZFC. The existence of a board is arithmetic, so a board found through a countable model and its generic extension counts.

## Checked

I read `source-exact.md` and `source-cover.md` in full, both proofs of the cover included, and the statement and PA reduction in `common-source.md`. I read section 1 of `Return-maps.md` for the original principles. Each step below was followed line by line.

**Indiscernibles (Cover, section 1).** The colors are regressive, because the club consists of limit points closed under the coding. A nonzero color gives one parameter tuple on which three truth values differ pairwise, which is impossible. Comparison with a later tuple gives agreement for any two tuples and all smaller parameters. The collapse W of the hull is a countable transitive model of ZFC. A shift of the sequence is elementary from W to W and fixes all ordinals below the first moved point. The shifts for all required copies exist. Here h_n is the point of index 2n-1, and the continuation after Q is free.

**Cover (sections 2 and 3).** In W the board through b has size at most τ = 2^|b|, and τ < k because k is a strong limit above b. The tree of finite partial copies has a branch outside, so it has one in the collapse extension. Each source point has at most τ possible images. Their union Z misses [a,k), since the named map is increasing and sends a to k. R is increasing, lowers points, and has values below k because k is a cardinal of W. R and its prefixes are in W, so they are letters of the fixed board. The proof without forcing also works: finite pieces of the shift survive every deletion stage, and the reachable positions number at most τ.

**Cover extraction (section 4).** The word family is finite and closed, and every nondefault score keeps an attaining list. New points through max C do not appear in step 3, nor new points through h_{2n-1} in step 4, because moved values lie above the source top. The offset b+1 is what ensures this for return values. I checked the graph law for incoming copies, for outgoing copies with the extra deletion, and for fixed letters.

**Exact, the board (section 2).** The board at height p depends only on coordinates of index at most p. Permuting copy indices preserves the family of extensions by finitely many coordinates, hence the scores. The set D_b of forcing decisions has size at most 2^|b| and is defined uniformly, so a shift sends it to D_d.

**Exact, the virtual maps (section 3).** |H_θ| is at most 2^(2^|b|), which is below k. One collapse coordinate makes the source countable, and the tree argument gives an elementary map there. Its inverse, cut at a target mark q, lies in the extension by one coordinate of index below q. So it is a letter at q. The ground code of an incoming inverse has at most τ_c triples, since a condition decides at most one image for each source point.

**Exact, transfer (section 4).** This is the central step, and I looked for circular choices. The condition s is finite and may depend on j and G. Still j(s) is a finite set of ground objects, so it is in W. D_b moves to D_d, so j(s) forces the moved scores and evaluations. Its part of index below a is unchanged and already in G. The rest has index at least k and is met at fresh copies by density. The permutation acts on names only, so letters already chosen do not change. For an incoming inverse moved by the outgoing map, the code has fewer than h_n triples, and its conditions and its values are below h_n. So its image is exactly the pointwise image of the graph. This covers all the places where a failure of exactness could enter.

**Exact, extraction (section 5).** Word heights are known before any copied map is interpreted, so the list of demanded inputs is fixed in advance and finite. Propagation goes both ways along a finite forest of injections. Hence a retained input that is not demanded is undefined at both ends of an edge. The designated inverses and their moved images form whole components. The finite inverses have exactly the right domain.

**Strength.** A normal measure gives homogeneous sets for countably many arities, meeting any club. The normal ultrapower contains each witness sequence, so the measurable κ keeps the property there. Reflection gives λ < κ with the property, and V_κ is a model of ZFC that sees it. So ZFC with a measurable proves the consistency of the hypothesis.

**Reduction over PA.** With n at least max(k+1, r), the outgoing copy supplies all data of the original principle. For an adjacent step between two words with s distinct values, the range h_n, ..., h_{2n} has n+1 points and at most s+1 are used. So n-s fillers exist. Both words are then copies of one word over C. A score below min C is fixed. Otherwise both scores are at least min(a, least letter). A shared endpoint cannot be of both kinds, so each type is regular. All of this is finite and goes through in PA.

**Small cases, with a script of my own.**

- The printed example with n = r = t = 1 satisfies the map rules, the outgoing graph law and the exact inverse rule.
- For n up to 5 and r up to 4, every type of word is connected by adjacent steps, and every step has its fillers in matching positions (1664 steps).
- In 400 random trials with n = 2, I ran the demand propagation and thinning of Exact, section 5. Copied maps agreed with the source at demanded inputs only, and were arbitrary elsewhere. All graph laws, all tested values and all exact inverses came out right (270084 graph-law checks). This tests the finite bookkeeping, not the forcing part.

## Not checked

- The older upper bound in `common-source.md` ("Paper upper bound", from a normal measure on supercompact cardinals) and its citation of Lubarsky and Perlmutter. The present claim does not use it.
- The lower bounds, Friedman's theorem, `source-reflection.md` and `Strength.md`. In `Weaker-bounds.md` I read only the end of section 3 and sections 4 and 5.
- Gitman and Welch, cited for comparison. I did not look it up. The proof uses the property as written out, so nothing rests on the citation.
- Standard facts used from memory: the forcing and truth lemmas over countable transitive models, absoluteness of well-foundedness, homogeneity for regressive colorings under a normal measure, and closure of its ultrapower under ω-sequences.
- I relied on no other file of the repository unread.

## Findings

All six are minor. They ask for a clearer sentence and do not affect the verdict.

1. Place: `source-cover.md`, section 1, "infinite strong limit cardinals".
   Problem: ω is an infinite strong limit too. The text does not say that the marks are uncountable, although the case is harmless.
   Repair: start the club above ω. Indiscernibility also excludes ω, since later points differ from it.
2. Place: `source-exact.md`, section 3, last paragraph, "choose a name below a condition forcing it is the required inverse".
   Problem: the condition must lie in the chosen generic, and the triples must use only conditions below it.
   Repair: say so. Such a condition exists by the truth lemma.
3. Place: `source-exact.md`, section 4, second consequence.
   Problem: it says the image of the set of triples is the set of pointwise images. It does not say that second entries are fixed because they are at most c, which is below h_n. This is needed to identify the result with the pointwise image of the graph.
   Repair: add the clause.
4. Place: `source-exact.md`, section 5, "There is one final deletion".
   Problem: the deletion removes nothing. An outgoing image of an incoming inverse has the same output w as its source pair, since w is at most c and is fixed. If w is not retained, the restriction has already dropped the pair. In my trials the deletion was never used.
   Repair: drop the paragraph, or call it a precaution.
5. Place: `common-source.md`, opening and closing paragraphs.
   Problem: they say that the upper proof needs more than one supercompact and ask whether one is enough. The later notes supersede this.
   Repair: a dated pointer to `source-exact.md`.
6. Place: `principles/cs.md`, the row on one measurable, "strictly stronger in consistency strength".
   Problem: strictness needs the consistency of the weaker theory. The page states that assumption only further down.
   Repair: add "assuming consistency".

## What the result depends on

- `source-exact.md` uses section 1 of `source-cover.md` (draft until now, read here) and the definitions in `common-source.md`.
- The reduction uses the statement in section 1 of `Return-maps.md`. It uses no theorem from that note.
- No other result of the repository is used.

## Confidence

About 95 percent that the argument is correct as written, and a little higher that the statement is true. The PA reduction and the Cover proof are the surest parts. What would change my mind is a fault in the transfer step of Exact, section 4. Examples are a score decision that is not invariant under the finite permutations, or a code for an incoming inverse that the outgoing map moves in more than its first entries. I looked for both and found neither.

This report changes no status. The brief for this reading left that to a later step.
