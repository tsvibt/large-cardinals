# Report: Full-domain triples from an almost 2-huge cardinal

Written by Claude (claude-opus-5-6) on 2026-12-31 from [F-almost-2-huge-upper.md](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md) ("the note") and sections U1 and U2 of [F-upper-bound-audit.md](../results/f/full-domain-triples/reports/F-upper-bound-audit.md) ("the audit") at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: ZFC with one almost 2-huge cardinal proves F. ZFC with the rank-embedding assumption B also proves F.
verdict: holds as written

Count: 0 errors, 0 gaps, 4 minors.

## The claim as I understood it

F says: for every k there is a finite left-distributive table with identity e, in which three applications of a row define a total preorder. It has k marked levels below the top. Every increasing marked triple a < b < c is visited in turn by some row. For a further mark d > c, such a row can be chosen to send every level below c, marked or not, to a level below d.

- **First claim.** Let j from V to M have critical point κ, with λ = j(κ), ν = j(λ), and M closed under sequences of every length below ν. Then ZFC proves F. In first-order form the hypothesis is the tower of measures in §6.1 of the note.
- **Second claim.** It is enough to have inaccessibles κ < λ < α < ν < β and an elementary u from V_α to V_β with κ → λ → ν, with the values of u on λ bounded below α, such that V_β satisfies E(κ,λ,ν). E says that there are elementary maps with the same two images, on inaccessible source heights cofinal in ν, all agreeing on V_λ.

This is the F of the [principle page](../principles/f.md). I compared the two statements clause by clause.

## Checked

Every step of §§2 to 7 of the note, and U1 and U2 of the audit, by hand.

1. **§2.1 and §2.2, supply of maps.** Inaccessibility of ν, the inclusion of V_ν in M, and measurability of λ in V and of ν in M follow from closure below ν. For inaccessible α < ν the graph of j on V_α has size below ν, so it lies in M. Item 2 is one assertion, true in V for all inaccessible γ between κ and λ. Its image under j therefore covers **every** inaccessible ρ between λ and ν in M, as the note says.
2. **§2.3, induction on the number of marks.** The four rows of the table cover all pairs below ν. I checked each bound. In the row (p,κ,ν) the second map k has critical point λ. It fixes p and κ and sends λ to ν. It is applied only to a witness set of rank below ρ < ν, and its target height is below j(ν). Old triples ending at λ carry the bound ν, which is the next mark after the step. The statement proved in M is the j-image of the next induction statement, for one fixed formula with n as a variable. So this is an ordinary induction in ZFC.
3. **§3 and U1, the tree algebras.** I rederived transitivity of restriction, legality of padded trees, the homomorphism property of restriction and padding, left distributivity, equation (5), legality of the cuts, and local finiteness. The recursion (width first, then tree rank) is not circular. Local finiteness counts only right inputs coming from the generators. It does not assume that the generated algebra is finite.
4. **§3 item 4 and U2, size at an inaccessible.** A proper root of inaccessible width Δ has a bounded mask and fewer than Δ children, so it is already a tree of smaller width. Hence each single label lies in V_Δ and an embedding with critical point Δ fixes it. This is used at v = a in (8) and is correct there.
5. **§4, legality of the new row at every prefix.** I checked each admission test at every width t up to u(r), including t ≤ a, a < t ≤ b (the mask is an initial segment, the rule is raw padding), t = b, t = c and the full width. Equation (8) compares whole child rules, not only masks. At width c the surviving length is exactly b, so the prefix depends only on h. This gives the same raw tree for every member of the family.
6. **§5, order of choices.** (9) needs only that restriction is a homomorphism and that the restriction of every generator to c is known in advance. Rows with a later third mark have the fixed prefix. Rows with an earlier third mark are already chosen. Rows ending at c restrict to their fixed prefix whichever extension is taken. So D_c is known before r is chosen, and nested products with later generators are covered. Since r < c, the chosen row still saturates at c, which gives the three-step preorder. Triples ending at the last mark λ are covered by the extra bound ν.
7. **§6, tower and comparisons.** I derived well-foundedness, the seed, both image conditions and closure below ν from the tower axioms, and the tower from an embedding. The closure-point argument for 2-huge and the translation over PA are correct.
8. **§7, assumption B.** The induction in 7.1 does not need ν as a parameter in the source, and the map for (p,κ,ν) exists at ρ = α because α is inaccessible between λ and ν. Old triples ending at λ meet the new bound ν because their heights are below α. In 7.2, continuity (15) holds for the tower embedding, and the bound τ is taken inside M for a set chosen there. In 7.3 the derived measure has the form H(1) requires.

**Independent small checks.** A script of my own built the tree algebras from the definitions in §3 for widths 0 to 4. They have 1, 2, 4, 8 and 16 labels. It confirmed on all of them: left distributivity (all triples), (5), restriction as a homomorphism, composition of restrictions, and padding. For all 155 pairs of distinct labels x that saturate within three steps of their first move, it generated the algebra and confirmed the preorder claim of §5, equation (9) at every smaller width, and the description of D_c. I also recomputed the size-32 Laver example: rows 17, 13, 3, 2 have the stated trajectories for marks 0, 1, 2, 4, and row 17 sends levels below 2 to levels at most 2. These checks do not test the infinite construction of §4.

**Cited definitions looked up.** [Tsaprounis, p. 2](https://myria.math.aegean.gr/~ktsap/ultrahuge_cardinals.pdf#page=2): almost n-huge means closure under sequences of length below the n-th image, as used here. [Hu, v1, Definition 14.1](https://hexagonmath.org/pdf/2612.03816v1#page=39): H(1) and H(2) are as the note and the audit use them.

## Not checked

- U3 and U4 of the audit (the route through four marks), its comparison with LT, and its appendix. I read them. The claim does not use them.
- [DD-generated-filters.md](../results/delayed-deletion/upper-bound-attempts/DD-generated-filters.md): I read the text, and checked §§1 to 3 only as far as U1 and U2 restate them. I did not check its later sections or run its scripts. The claim does not use them.
- The lower-bound drafts named in §7.4. The note says they are not used, and I found no use of them.
- Cox and Zeman, cited in §6 for comparison. I did not open it. I checked the tower calculation directly.
- The earlier referee report on this note. I knew that it exists and that the principle page calls it supportive. I did not open it.
- No Lean proof of this claim was looked for.

## Findings

All four are minor. None changes a step of the proof.

1. Place: the proposed theorem (1), with §6.1, last paragraph.
   Problem: minor. "There is an almost 2-huge cardinal" quantifies over a proper class, so the left side of (1) is not yet a first-order theory where it is stated. Only the last sentence of §6.1 says that the tower is the axiom. §2.2 already uses "the definable ultrapower supplied by the set formulation".
   Repair: say at (1) that the axiom is the existence of the tower of §6.1.
2. Place: §6.1, the sentence "the seed equals j''ρ by fineness and normality".
   Problem: minor. In the direct limit an element of the seed at stage ρ may be represented at a later stage η. Normality at ρ alone does not cover it.
   Repair: apply normality of the measure at η to a function selecting an element of x ∩ ρ. This works as it stands.
3. Place: §§4 and 5, notation.
   Problem: minor. The letter d is a mark, a bound and the first-move function, in one display in (6). In (10) it is again a mark.
   Repair: rename the function or the mark.
4. Place: §7.2, after (16).
   Problem: minor. The text calls B weaker and proves only that V_ν satisfies B. It does not say that B then holds in V.
   Repair: add one sentence. The witnesses to B are ranks and maps in V_ν, and all tests are absolute, so an almost 2-huge cardinal implies B outright. The second claim therefore gives the first one again.

## What the result depends on

- The tree construction in U1 and the size estimate in U2 of the audit. Header status: draft. I checked the parts used here, as listed above.
- [DD-generated-filters.md](../results/delayed-deletion/upper-bound-attempts/DD-generated-filters.md), the origin of that construction. Header status: draft. U1 and U2 prove what is needed without it.

## Confidence

High, about 95 percent that the proof of both claims is correct. The most delicate places are (8) together with the initial-segment test, and the row (p,κ,ν) of the table in §2.3. My view would change if a legality test for trees were shown to fail for the root in §4 at some width, or if restriction failed to be a homomorphism at some infinite width. Both would have to escape the hand proof.

No status line was changed by this reader. That step is left to a later job.
