# Report: Deletion (D) and the infinite jump system (JI), upper bound from one Vopěnka cardinal

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/unf/increasing-lists/upper.md`, `results/unf/increasing-lists/README.md` and `results/program/quantifier-tradeoffs/Jumps.md` at commit a35e749c09d6. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: ZFC with one Vopěnka cardinal proves D, by way of one infinite family of increasing lists, and proves JI. D implies UNF over PA, and JI implies UNF.
verdict: holds with repairs named

Errors: 1 (in `Jumps.md`, with a correct repair already in `upper.md`). Gaps: 0. Minor remarks: 5.

By part: the chain from a Vopěnka cardinal to the infinite family, to D, to UNF holds as written in `upper.md` and `README.md`. The argument for JI holds only when the "Short domains" paragraph of `Jumps.md` is replaced by the section "The short-domain cutoff" of `upper.md`.

## The claim as I understood it

**The infinite family.** For every natural number y there is a set S_y of numbers below y. Row y lists S_y in order, then y, then the least number missing from S_y forever. The rows satisfy y(xz) = (yx)(yz) for x, z < |S_y|. For each k > 0 and each a ≤ k, some S_y of size k meets [0,k] in exactly [0,a). So every positive index survives one round of deletion, hence every round.

**D.** For each n, some finite table of this kind has an index that survives n rounds.

**JI.** There is a countable system of labeled jumps on the natural numbers, closed under the copying products with their laws. Every pair a < b is the first moved point and the last input of some jump. The graph joining each input to its value has infinitely many components.

**UNF.** For each n there is a finite jump system with unique final roots, at least n roots, and a jump for each a < b at each root b that ends below the next root.

The first two implications are theorems of ZFC with a Vopěnka cardinal δ. The step from D to UNF is claimed in PA. The step from JI to UNF is claimed with no named weak base theory. I checked it in ZFC, where the atlas states it.

## Checked

**The predicates in `upper.md`.** The sets E_i, D_i, Q_i are given by formulas in the predicate T, fixed before T is built, so there is no circle. Depth i service mentions E_j only for j ≤ i. V_δ is a set, so the countable infinitary formulas have ordinary satisfaction. A critical point that is extendible for the combined predicate, and lies in all the clubs, belongs to every E_i by induction on i. That gives stationarity of E_ρ. The agreement set for a countable fragment contains a club because each formula has finitely many free variables and δ is regular.

**The recursion for T.** At B in E_i ∩ D_i the tests of depths up to i agree with the true ones, also with the omitted test at Y = B. A winner of smaller depth j would be a first genuine answer at B with parameters below B. This contradicts B ∈ Q_j, which holds because E_i ⊆ E_{j+1}. A request of depth i has fewer than δ predecessors of depth i. Each wins at most once at correct stages, and candidates exist at unboundedly many such stages. So the request is answered. Requests deeper than i may be tested wrongly there, but they come later in the priority order. Starvation is ruled out as claimed. Slots in E_ρ are empty for the same reason.

**Finite closure.** I redid the argument with c_f ≤ A_f, since `upper.md` allows c_f = A_f. Each slide to the outside is a legal product, because the domain being copied is fixed by the sliding map p and so lies below its critical point. The least domain t exists for ordinal points.

**The repaired cutoff.** I checked all three cases, and the order of the induction.

- A high label moves its last input, so it ends above M. Therefore a label ending at or below M is an old label under high maps that fix it, hence old.
- Case 2: if f is high and f(A_g) ≤ M, then A_g < c_f. So f acts after g on the whole prefix. The result is high, or f is added to the outside of the string.
- Case 3: the outer maps fix A_{f_0}, which is above B_g, so they fix g. Distributivity moves them all outside the product of f_0 and g, and every product used is eligible. If the final domain is at most M, every intermediate value is at most M because the maps never lower a point. Each high map then fixes it.
- The point cutoff follows, since an input above M has a value above M.

The argument uses only the jump laws and generators whose moved values all exceed M. So it applies without change to `Jumps.md`, where the critical image is chosen above the old maximum.

**Extension of a realization.** Table equality gives T(f(B_g)) = f(g). The bounded requirements on g are statements about sets in V_{A_f}, so f carries them to f(g). Occupied slots and selected graphs match for proper inputs by the table equation and for last inputs by definition. For β < α, points of E_α lie in E_{β+1}, which is what availability asks.

**Reading the rows.** I checked the row law in every case: empty outer row; active outer row with empty inner row; active inner row with z up to its last input, and beyond it. Missing least number, size and trace come out as stated, including c = A. Old rows are unchanged, because no new point and no new label appears at or below M.

**Tree rank.** The tree is countable and does not depend on ρ. If it had no infinite branch, its root would have countable rank, yet rank at least ρ for every countable ρ. Both files use this correctly. No infinite descending sequence of depths is assumed.

**JI, the remaining parts.** The countable coloring with all cells positive follows from the splitting of positive sets at the least Vopěnka cardinal. Graphs preserve the color and the sets E_ξ on a domain that contains the last input, so every edge preserves color. A fresh color for the new largest point exists, since each cell meets each E_β unboundedly. A branch uses every natural number, because each step adds a point.

**The infinite family gives D.** Finitely many witnesses are used, and every entry of row y is at most y, so the restriction to a prefix keeps the law.

**D gives UNF.** I derived the two equations for c_h and d_h, the closure of good rows, all jump laws, the depth equation H(yx) = H(x), and the increase by one at the last input. For r rounds the chain has r+1 terms, and its even-depth terms have different values of ⌊H/2⌋. Witnesses for k_i end at or below k_{i+1}, which is below the next mark. All objects are finite, so PA suffices.

**JI gives UNF.** A new mark in an unused component above a given bound exists, since only finitely many components meet a finite set. Products never raise the largest endpoint. Every kept point reduces to a mark, so the marks are exactly the roots, and the bounds on endpoints hold.

**The pruning lemma** in `squares.md` and the bound N ≥ 10 for two rounds were also checked by hand.

**Small cases, with my own script.** It enumerates every table on indices 0 through 6 that satisfies the row law. It finds 2,647 tables on indices 0 through 5, which agrees with the source, and 33,194 on indices 0 through 6. All satisfy the equations for c_h, d_h and H. In 10,641 of the larger ones, every moved value lies beyond the domain. For these, and for the 19-index example coded in `check_lists.py`, I took each cut M, the old rows, and the high rows above M with domain at most M. The closure always consisted of high rows and rows with the representation claimed in the cutoff. I also ran `check_lists.py`, and it passes. These samples are small. They support the lemma without proving it.

## Not checked

- Hamkins, Theorem 8 of arXiv 1606.03778. I saw a machine extract of the text, not the original pages. It gives, for inaccessible δ, the equivalence with a stationary set of (<δ,A)-extendible cardinals for every A ⊆ V_δ, with j(κ) > λ. I took the proof on trust, and also the convention θ < δ.
- Parts of the files outside this claim: the equivalence of the magma form with UNF in `squares.md`, and the files `injectivity.md` and `total.md`.
- `priority.md` and section 4 of `Normal-forms.md` were read as background. I relied on section 4 only for the filter facts and the coloring, which I checked. I opened the first lines of one report on UNF, which concerns a different claim. I read no report on the present claim.

## Findings

1. Place: `Jumps.md`, "Two closure facts", paragraph "Short domains", the sentence beginning "If A_h ≤ M, then f(A_g) = A_g".
   Problem: **error**, the step is false. A moved image f(A_g) does exceed A_f, but A_f may be well below M, so this does not contradict A_h ≤ M. The 19-index example of `check_lists.py`, and some tables on seven indices, have products with A_h ≤ M and A_h ≠ A_g. In those small cases f, g and h are old labels, for which the sentence is not needed. Nothing in the paragraph excludes the same with a new label f, made from a high map p acting on an old map that moves A_g to another old point.
   Repair: use "The short-domain cutoff" in `upper.md`. It is correct and covers this case. The conclusion of the paragraph stands. `Jumps.md` itself does not mention the problem, so it needs a dated note there that points to the repair.

2. Place: `Jumps.md`, "Upper argument", first paragraph, "containing the clubs".
   Problem: minor. Neither this file nor section 4 of `Normal-forms.md`, which states only tails, proves it.
   Repair: one line. If κ is extendible for a club D, take λ above a member of D beyond κ. Then D is unbounded in κ by elementarity, so κ ∈ D. Only unboundedness is used for JI.

3. Place: `upper.md`, "The predicates", definition of D_i.
   Problem: minor. The definition uses T ∩ V_B, and the recursion uses T|B. At a limit B such as Y+ω they can differ, because the entry at Y need not belong to V_B.
   Repair: say that they agree at inaccessible B, the only heights where the agreement is used.

4. Place: `upper.md`, "The predicates", the sentence that every E_i is stationary.
   Problem: minor. The induction is left to the reader. Intersecting a stationary E_i with another stationary set would not be enough.
   Repair: state that a critical point extendible for the whole combined predicate, and lying in all the clubs, is in every E_i, because extendibility passes to fewer predicates.

5. Place: `upper.md`, "Finite closure", and the reference statement in `squares.md`.
   Problem: minor. `upper.md` needs jumps with c_f = A_f, for the trace with a = b. `Jumps.md` requires c_f < A_f. The lemmas hold in both settings, but this is not said.
   Repair: one sentence saying that only c_f ≤ A_f and f(c_f) > A_f are used.

6. Place: `Jumps.md`, "Why it implies finite UNF".
   Problem: minor. No base theory is named. JI speaks about a set of numbers, so PA alone is not the setting.
   Repair: name one, for example ZFC as in the atlas.

## What the result depends on

- Hamkins, Theorem 8, a published theorem, used within its hypotheses as described above.
- The pruning lemma in `results/unf/increasing-lists/squares.md`: draft. I checked that lemma here.
- The filter and coloring facts in `results/unf/copying-jumps/Normal-forms.md`, section 4: checked by a second reader, assuming the same theorem of Hamkins.

## Confidence

About 95% that both upper bounds and both implications to UNF are right, given Hamkins' theorem. Two things would change my mind: a request of depth i that is starved at stages in E_i ∩ D_i, or a closed finite system with generators high above M that has a new point at or below M. I looked for both and found neither.
