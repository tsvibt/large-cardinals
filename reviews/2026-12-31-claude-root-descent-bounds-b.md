# Report: Square-root descent in Laver tables, upper bound from LT and growth of witnesses

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/laver/root-descent/large-cardinals-and-root-descent.md` at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), referee b
other vendor: yes
claim: For every fixed h, LT proves D_h (arbitrarily long square-root descents from a start x with Q^h(x) nonzero). A descent of k moves needs a level n above a tower of twos of height k when h = 1, and, for k at least 3, above the Ackermann diagonal value F_ω(k+1) when h = 2.
verdict: holds as written

Count: 0 errors, 0 gaps, 4 minor points.

## The claim as I understood it

The table A_n lives on 0, ..., 2^n - 1, with 0 in the part of 2^n. Put Q(x) = x\*x, and let p(r) be the period of row r. A move goes from (A_n, x), with x nonzero, to (A_m, r mod 2^m), where r\*r = x in A_n and 2^m = p(r).

D_h says: for every k there are n and x in A_n such that Q^h(x) is nonzero and some sequence of k moves starts at x. The number h is fixed first. It is not claimed that every start with Q^h(x) nonzero allows many moves. That would be false: in A_5 no start with Q²(x) nonzero allows two.

- **Upper bound.** If the periods of row 1 are unbounded as n grows, then D_h holds for each h.
- **Growth, h = 1.** With b_0 = 1 and b_{i+1} = 2^{b_i}, k moves from Q(x) nonzero force n > b_k.
- **Growth, h = 2.** k moves from Q²(x) nonzero force n > g(k+2), with g from Dougherty's paper. For k at least 3 this exceeds F_ω(k+1). Two moves force n at least 257.

The growth bounds speak of the level n, not of the table size 2^n.

## What I read

- The write-up. I read §3 and §4 line by line. I read §1, §2 and §5 only to see whether the claim uses them. It does not.
- `principles/root-descent.md`, the first part of `principles/lt.md`, and the program `root-descent.cpp` with its provenance note. I did not run that program.
- Dougherty, *Critical points in an algebra of elementary embeddings*, arXiv math/9205202v1: the definition of F_n, all of section 2 from Lemma 2 through Corollary 8, and the estimate of g after it.

## Checked

**1. A move is well defined, and survival is preserved (§3).** If r\*r = x is nonzero, then r is nonzero, so p(r) < 2^n, and r mod p(r) is nonzero. The map y ↦ r\*y from A_m to A_n is injective, respects \*, and sends 0 to 0. It sends r mod p(r) to x. So Q^h of the new state is nonzero exactly when Q^h(x) is. The remark that r\*s is another root of x is right as well: r\*s > r, because the entries of a row increase up to the first zero.

**2. Upper bound (§3).** Write c(a) for the 2-adic valuation, with c(0) = n, and J_a(t) = c(a\*2^t). Then c(Q^i(1)) = J_1^i(0). If t is the i-th position, already below n, LT gives a higher level where the period of row 1 exceeds 2^t. There J_1(t) is below the ceiling. Positions below the ceiling do not change at higher levels. So for each k and h there is a level where 1, Q(1), ..., Q^{k+h}(1) are all nonzero. Start at Q^k(1) and take Q^{k-1}(1) as root. The next state is the projection of Q^{k-1}(1), which is the element Q^{k-1}(1) of the smaller table. It is nonzero by step 1. The process repeats and its last root is 1. That gives exactly k moves, and Q^h of the start is Q^{k+h}(1), which is nonzero.

**3. The facts about J_a (§4).** The write-up cites Hu, §3. I proved them instead from the standard doubling fact: when the level rises by one, a period stays or doubles. Let 2^{o_s} be the period of row a in A_s. Then a\*b is 0 in A_s exactly when 2^{o_s} divides b, that is, when o_s ≤ c(b). Hence c(a\*b) is the largest s ≤ n with o_s ≤ c(b).

- This depends only on c(b), which is the first displayed identity.
- As o_{s+1} ≤ o_s + 1, the map J_a increases strictly until it reaches n.
- For s ≤ c(a), a is 0 in A_s, so o_s = s. For s = c(a) < n, a is 2^s in A_{s+1}, whose row has period 2^s. So J_a fixes the positions below c(a) and moves c(a) up.
- The second identity follows from c(a\*(b\*2^t)) = c((a\*b)\*(a\*2^t)).
- The formula c(Q^i(a)) = J_a^i(c(a)) follows by the stated induction, using the case b = a of the second identity.

**4. Overlapping segments (§4).** Let r be a root chosen at state x. The next state r' is the projection of r, so its first h squares are the projections of x, Q(x), ..., Q^{h-1}(x). All are nonzero in the smaller table, so their valuations are unchanged. The new list is therefore c(r) followed by the first h entries of the old list. Row r runs through c(r) and the whole old list, h+2 positions in all. After k moves there are k+h+1 positions and k segments, with the indices stated. Lifting a row to A_n as the same integer keeps every position that lies below the ceiling of its own table.

**5. The case h = 1 (§4).** There are positions z_0 < ... < z_{k+1} < n, and a row for each consecutive triple. The last triple is a chain of length 1 based at z_{k-1}, with last position z_{k+1}. Each use of Dougherty's Lemma 3, with the preceding triple as its embedding z, moves the base one place down, replaces the length l by 2^l, and keeps the last position. After k-1 uses the length is b_{k-1} and the base is z_0. Lemma 2 then gives at least 2^{b_{k-1}} = b_k positions in the interval from z_0 up to z_{k+1}. Positions are integers, so n > z_{k+1} ≥ b_k. For k = 1 and k = 2 this says n ≥ 3 and n ≥ 5. Both are exactly the least levels in the computed table.

**6. The case h = 2 (§4).** There are positions z_0, ..., z_{k+2} and a row for each of the quadruples i = 0, ..., k-1. This is the hypothesis of Corollary 8 with m = k+2, where the index runs to m-3 = k-1. The corollary gives at least g(k+2) positions below z_{k+2}, hence n > z_{k+2} ≥ g(k+2). I recomputed g(3) = 4 and g(4) = 256. I followed Dougherty's proof that g(m) > F_ω(m-1) for m at least 5, which is k at least 3. With m = k+2 the diagonal value is F_ω(k+1), as claimed. One move then needs n ≥ 5, which again agrees with the table.

**7. Transfer from embeddings to finite rows (§4).** This is the step where a citation could fail, because Dougherty works with embeddings, which never reach a ceiling. I went through Lemmas 2 to 6 and Proposition 7. They use only these facts: an embedding preserves order strictly on critical points, it fixes those below its own critical point, and the critical sequence of b(a) is the image under b of that of a. They use application only, never composition. In each duplication step a row b_n is applied to points at or below a position β_n, and it sends β_n to β_{n+1}, which is at or below the original last position. By strict increase up to that value no copied point reaches the ceiling. So every step has the finite analogue that the write-up states.

**8. The easy case D_0 and the example (§3).** The proof that row 2^{n-2} of A_n has square and period 2^{n-1} is correct. So is the maximum n-1. The example in A_5 is correct: row 2, the squares of 2, 3 and 12, and the state 1 in A_2.

**9. Small computation with my own script (about a second, Python).**

- The identities of step 3 hold for all elements through level 13. The identities in two elements a and b were tested on all pairs through level 8 and on random pairs above that.
- The segment statement of step 4 holds for every descent from every start through level 10, for h = 0 to 3.
- The duplication b\*z of step 5 was tested on many pairs of triples through level 11.
- The maximal numbers of moves agree with the write-up's table through level 17.

## Not checked

- Hu's preprint was not opened. The argument needs only its §3 facts, which step 3 proves from the doubling fact. That fact I took as standard. The sentence that Hu's trace proof also supplies the orbit from E(k+h+1) is a side remark outside the claim.
- Levels 18 to 20 of the table.
- §1, §2 and §5, including the equivalence of LT with reflection for schemes of large cardinal axioms, and every priority statement. This verdict does not cover them.
- Dougherty's section 3 and later sections, which the claim does not use.

## Findings

1. Place: §3, paragraph "Upper bound for every fixed h"; also the status table of the principle page.
   Problem: minor. No base theory is named for "LT proves D_h". For all k at once, the argument is an induction on i for "some level has Q^i(1) nonzero", which is a Σ_1 statement.
   Repair: say "over IΣ_1", or "over PA" as elsewhere in the project. Nothing in the proof changes.
2. Place: §3, the displayed question; also the opening sentence of the principle page.
   Problem: minor. The quantifiers are not written out. "Arbitrarily many moves starting with ..." could be read as a claim about every admissible start, which is false, or about one start, which is impossible because tables shrink.
   Repair: write "for every k there are n and x in A_n with Q^h(x) nonzero and a descent of k moves from x". The proof and the table already use this reading.
3. Place: §4, first sentence and the paragraph on finite transfer.
   Problem: minor. The text names Lemmas 2 to 6 and Corollary 8, but the corollary is proved through Proposition 7, so the transfer must cover that too. It does, since Proposition 7 only combines the lemmas.
   Repair: name Proposition 7.
4. Place: §4, item h = 2.
   Problem: minor, and only a loss of strength. The restriction to k at least 3 is not needed for the comparison with F_ω(k+1). For k = 2, g(4) = 256 exceeds F_ω(3) = 61, as Dougherty remarks.
   Repair: optional; say "k at least 2".

## What the result depends on

- The standard facts on Laver tables: existence, projection, and doubling of periods.
- Dougherty's Lemmas 2 to 6, Proposition 7 and Corollary 8 (published). I read the proofs.
- No other result in this repository. LT is the hypothesis of the upper bound and is not used in the growth bounds.

## Confidence

About 97 percent that the three statements are true and that the argument proves them. I would change the verdict on a duplication step in Lemmas 3 to 6 where a copied point reaches the ceiling, on an admissible two-move descent for h = 2 at a level below 257, or on a descent for h = 1 with three moves at a level of 16 or less. I found none, and step 7 explains why the first cannot happen.

This report changes no status, no proof and no principle page.
