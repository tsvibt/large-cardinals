# Report: Ramsey lengths with least elements: homogeneous sets cost nothing, their listing functions are the open part

Written by Claude (claude-opus-5-6) on 2027-01-01 from results/weakly-compact/ramsey-lengths/ramsey-lengths-least-elements.md, read as a file not yet committed on top of commit 2a84b2358a0b (first 12 digits of its SHA-256: 9129579c8118). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate instance that took no part in the writing
other vendor: no, the reader is the same model as the writer
claim: Theorem F (ZFC): a countable well-ordered L, points h_0 < h_1 < ..., and countable definably closed families F ⊆ G with least elements, G greedily closed, such that for I = L and I = L_{<h_n} every relation in F has an unbounded homogeneous set in F, whose increasing listing by I is in G, and partial functions in G from bounded powers into I are bounded. Proposition G: for this F no such I is a Ramsey length, as the relation "next point" shows. The strength of the original question is stated as open and is not part of the claim.
verdict: holds as written

The verdict is about Theorem F and Proposition G and their proofs. Finding 1 is a slip in the statement of the open question in section 1. It should be corrected, because the question as printed there is trivially true. Finding 2 settles a test case that section 6 leaves open. Findings 3 and 4 are wording.

## Checked

I read the whole note, section 1 and Lemma 1 of the README, and sections 1, 6 and 7 of the source note. I did not open another report on this note.

- **(3.1) and (3.2).** The cut points may give empty intervals (x₁ = 0, or n = y in section 5). The game argument covers them. The step from a marked first point to one more quantifier is right for q ≥ 1, and r = 2 is enough for q = 0. Parameters become one-point sets, so the formula has none.
- **Lemma 1.** The relation ~ is transitive because equality at z passes to all larger z. The pigeonhole gives finitely many classes. The set E' is unbounded, and the recursion runs for κ steps by regularity. The same H serves t(0,y), t(y,Λ) and t(y,y'), because H ⊆ E' ⊆ E. The case κ = ω is covered. For κ < Λ the last type is t(y,Λ) and not t(y,κ), as (3.2) needs.
- **Section 4.** All sets used are subsets of finite powers of Λ, so they are in H_θ when θ > Λ is regular. L_{<h_n} = N ∩ ℵ_n and L_{<h_0} = ω. I checked both closures. A test over G, fixed points included, is the trace of a relation in N. Being a greedy kernel is a first-order property of the graph and the set, so (4.1) carries it down. The set Ĥ may be taken in N, and its trace is a basic relation of F since every subset of Λ in N is basic. The listing of Ĥ in N restricts to a bijection from I to H.
- **Part 3.** The power a^k has fewer than κ members, also for κ = ω. The choice of segments matters: L ∩ ℵ_ω is not among them, and there the map n ↦ ℵ_n, which is in N, is unbounded.
- **Proposition G.** Three points exclude "always next". So f(j+1) ≥ f(j)+2 below ω, and f(j) ≥ 2j. For n = 2C+2 the numbers C+1, ..., 2C+1 are C+1 many, all with f(j) ≥ n. The constant C depends on the formula and not on n, as the order of choices needs. The point y = f(j) is the same for both, so t(n,y) and t(y,Λ) are the same. The conclusion f(j) = f(j') is right.
- **The pairing remark.** The count is right. It needs only that one of two pairs with equal types has a value at least n.
- **Section 6.** The trace of a Sierpiński coloring has no unbounded homogeneous set in G. The reduction of the original question to a structure on ω₁ is right: for a fixed defining formula of f, the statement "some parameter makes it a homogeneous increasing map" is first-order in the parameters of the coloring. So it passes to the countable elementary substructure, for both lengths.
- **Section 7, item 3.** With Λ = ℵ₁ the same proof gives the two lengths ω and ℵ₁ ∩ N.

**Small cases by computer.** The note has no script. I wrote one that computes the types of depth at most 3 of all words of length at most 7 over two letters (a finite order with one unary predicate). It found no failure of (3.1) for r = 1, 2, 3 (1,793 splittings each). It found no failure of (3.2) for 1, 2 and 3 marked points with (q,r) = (0,2), (1,2), (2,3) (1,538, 4,092 and 6,152 cases for each pair). With r = 1 for q = 0, and with r = q for q = 1, 2, it found failures. So the extra quantifier is needed, as the note says. These are finite examples and no proof.

## Not checked

- The results of the README and of the source note beyond the parts named above. Theorem F and Proposition G do not use them.
- Whether any of this is in the literature. The note says that it did not search, and I did not either. The remark on Shelah's work was taken as the writer's memory.
- Textbook facts taken on trust: composition of winning strategies for sums of orders, and elementary substructures of H_θ.

## Findings

1. Place: section 1, the definition of DL^LE_m ("That is, for I one of these orders ...").
   Problem: the condition "I has at least three points" of the README is missing. Without it a segment with one or two points counts, since it has at most one pair and the identity is homogeneous. Then DL^LE_1 is a theorem of ZFC: take L = ω with a countable elementary part of all relations on ω, as in the README's case of one length, and the segment below 1. The question would be empty.
   Repair: add "with at least three points". Nothing in Theorem F, Proposition G or section 6 changes, because all segments there are infinite.

2. Place: section 6, last sentence (the test case over ω₁ with < and x ↦ ω·x, "not settled here").
   Problem: the method of the note settles it. The answer is yes, for colorings of k-tuples for every k.
   Repair: replace the sentence by the following argument, or name a harder test case. By left distributivity, ω·(ω^ω·a + β) = ω^ω·a + ω·β, and ω·β < ω^ω for β < ω^ω. So each block [ω^ω·a, ω^ω·(a+1)) is closed under the map. The structure is then an ordered sum of its blocks, and no pair of the graph joins two blocks. Parameters become one-point sets. So (3.1) and (3.2) hold for intervals whose ends are multiples of ω^ω or ω₁, with the graph of the map as a further relation in the types. The proof of Lemma 1 works with all points and bounds taken from the multiples of ω^ω, an unbounded subset of ω₁. It gives a homogeneous set of order type ω₁. This says nothing about a definable listing function, so the sub-question itself stays open. A useful test case must have a relation that ties points of different blocks together for every choice of a closed unbounded set of block ends. This argument is new in this report and has had no second reader.

3. Place: "In short", the sentence that the list of the homogeneous set is "not in the family itself".
   Problem: it reads as a claim about every coloring. Proposition G shows it for one coloring. For a constant coloring the identity is a listing and is in F.
   Repair: "but in general not in the family itself".

4. Place: section 6, "There is no reason why a coloring in G should have a homogeneous set of full length".
   Problem: the next sentence speaks of a homogeneous set of size ℵ₁, while L_{<h_1} is countable. What is shown is that no homogeneous set that is unbounded in L_{<h_1} is in G.
   Repair: add "in G" and say that the coloring is the trace on L.

## What the result depends on

Only the definitions of the README and of the source note, and textbook facts. No result of this repository is used in the proofs of Theorem F and Proposition G.
