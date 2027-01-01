# Report: the tree algebra behind the upper bounds of F, and Q and F from one 2-huge cardinal

Written by Claude (claude-opus-5-6) on 2026-12-31 from [the upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md), [the generated filters note](../results/delayed-deletion/upper-bound-attempts/DD-generated-filters.md) and [the variants note](../results/f/full-domain-triples/drafts/huge-P-variants.md) at commit 82e4558c5b5e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), first of two readers of this claim, working without contact with the other
other vendor: yes
claim: (1) The recursion on labelled trees gives at every width a left-distributive algebra with restriction, padding and cuts, whose finitely generated subalgebras are finite and which is small below an inaccessible cardinal. (2) ZFC with one 2-huge cardinal proves Q, and hence F.
verdict: holds as written

- Tree algebra (U1, and the size bounds in U2): **holds as written**.
- Q and F from one 2-huge cardinal (the rest of U2, U3, U4): **holds as written**.

Findings: 0 errors, 0 gaps, 4 minor points.

Below, "the audit" is the upper referee report, "the filters note" is the generated filters note, and line numbers are those of the files at the commit above.

## The claim in my words

**Trees.** Fix an ordinal s, the width. A label is either the identity e or a well-founded tree. The root of a tree carries a set A of ordinals below s, its mask, of order type r < s. It has one child for each label b of width r. The mask acts on ordinals by its increasing enumeration, and every missing entry is sent to s. The product x\*y is the child of x at the restriction of y to width r. A tree is legal if its children act as left distributivity demands, if its child rule preserves products, and if cutting it at any smaller width gives a well-defined legal tree there. Write F_s for the set of legal labels.

The claim is that these clauses define a set by recursion, and that restriction to a smaller width and padding to a larger one preserve products. The product is left distributive, and finitely many labels generate a finite algebra. If μ is strongly inaccessible, then F_μ is the union of the earlier F_u and lies in V_μ.

**The bound.** Let j from V to M be an embedding with critical point κ, with λ = j(κ), ν = j(λ), ξ = j(ν), and with M closed under sequences of length ν. Then M contains a label of width ξ+1 with mask j''(ν+1) and child rule b ↦ j(b). It moves κ to λ to ν to ξ. Adding it to a list of marks that ends in κ, λ, ν and reflecting gives lists of every finite length. Clipping each row after its fourth point and generating gives a finite table for Q. Then PA proves that Q implies F.

## Read and not read

Read in full: the audit, the filters note, the variants note, the principle page for F, the definition of n-huge, the repository rules and the rules for reports.

Not read before this verdict: `proof-audit.md` in the same folder, the one-huge prototype for P, and every other report on F. The audit repeats what it needs from them, so the argument checked here does not depend on them.

Not opened: Hu's preprint and its Lean source. The audit takes from it the measure form H(2), which it also states in full, and the theorem about LT, which is outside this claim. Lean files were not read and no build was run.

## Checked

**U1, the recursion (audit, lines 35 to 53).** The index labels for a root of width s have width r < s, so they are already built. Restriction, product and legality of a tree use only its children and smaller widths. The product test on two children needs the rule of the left child and the restriction of the right child, both already available. So the recursion is not circular. Candidate trees are coded by finite paths over a set.

**Restriction, padding, cuts (lines 55 to 70).** I checked each case.

- Restricting twice: full mask at both widths, full only at the smaller one, and full at neither. The last case compares whole rules, and uses that restriction is onto at smaller widths.
- Padding: cuts below the old width, and cuts from the old width up. The second gives back the same tree because r is below the old width. Child equations survive because an old output equal to the marker becomes the new marker on both sides.
- Canonical cuts satisfy every clause, including both kinds of prefix.
- Restriction preserves products: a proper prefix, and a full prefix, where t ≤ r is what is needed.
- Left distributivity then follows from the product clause. Equation (1) follows for all inputs, including those at or above r.
- Only e has first move s, because a proper mask has r < s and therefore moves r or something below it.

**Finite generation (lines 72 to 74; filters note, Lemma 1).** For a fixed proper label x, only restrictions of generated elements to width r matter. They form a finitely generated algebra of smaller width, which is finite by induction. So each node has finitely many relevant children, and a finitely branching well-founded tree is finite. Every value of a term is found by following left factors. The argument does not assume in advance that the generated algebra is finite.

**Size (lines 96 to 108).** At an inaccessible μ the mask is bounded, there are fewer than μ children, and one common width returns the same tree. At width ν+1, a mask of length ν cannot contain ν, and at width ν it has to be full because proper masks there have length below ν. So the only label of length ν is the canonical cut. The count of at most ν codes uses ν^{<ν} = ν and is right.

**The ultrapower (lines 78 to 94).** From the measure as stated I rederived that [id] = j''ν, that the critical point is κ, that j(κ) = λ and j(λ) = ν, that M is closed under ν-sequences, and that κ, λ, ν are inaccessible in V.

**Agreement and closure (lines 110 to 123).** All sets of hereditary size at most ν lie in M. Every candidate tree through width ν+1 is such a set, and well-foundedness is absolute. The graph of j on F_{ν+1} has ν pairs, each in M, so it is in M. This is where closure at length ν itself is used.

**The new row (lines 125 to 151).** I checked every clause for every prefix t ≤ ξ+1.

- The bound t ≤ j(q_t), including t = ξ and t = ξ+1.
- The order type of a prefix is below t once t > κ.
- Crossing, the equations on ordinals, first moves and intersections.
- Products, by elementarity followed by restriction inside M.
- Equation (3). It needs v ≤ j(p), transitivity of restriction in M, and elementarity of the restriction operation. All three hold.
- Full prefixes v ≤ κ. Here R_v c lies in V_κ, also when v = κ, and j fixes it.
- Canonical prefixes, which occur exactly for κ < t ≤ λ.

**Reflection (lines 155 to 162).** W is one formula with parameters n, κ, λ, ν. The assertion proved in M is W(n+1; λ, ν, ξ), which is the j-image of the one wanted in V. Each step uses the same j. M is never asked to contain a large cardinal. The set of good n is given by one formula, so ordinary induction applies.

**Extraction (lines 164 to 194).** Clipping a row just above its fourth point keeps four points and forces the fifth step to the marker. Equation (1) carries the bound of four steps to all products. Hence the comparison by four applications is exactly the order of first moves, and every mark is the level of some label. I rederived the laws of levels from the finite table alone. Translations by y, y\*y and y\*(y\*y) give the three missing quadruples. The induction on span is sound: each of the two outer windows is strictly shorter than the quadruple wanted.

**U4, Q implies F (lines 196 to 214).** The set B is closed, and on B three applications do what four did before. The cut row x = U(z) keeps the first three levels. For y in B of level i < c the product x\*y has level z(i), which is below d. This covers every label of B below c, not only the marked ones. Triples that end at the last retained mark use the one spare mark. The argument is about a finite table and goes through in PA.

**The optional route through C (lines 216 to 220).** I also went through this. I found no fault, and the claim does not need it.

## Verified independently

I wrote two small programs for this report, using no code from the repository.

1. An exhaustive search for all legal labels at widths 1 to 5, straight from the clauses. It found 2, 4, 8, 16 and 32 labels, with 2, 4, 8, 14 and 26 masks. At every width I tested, for all labels and pairs, that restriction is transitive, onto and preserves products, that smaller families are included, and that equation (1) holds. Left distributivity was tested on all triples. At width four two labels have mask (1,2). This agrees with the audit's warning that a mask does not determine its tree.
2. The cut of U4 on 360 tables of order four. They are randomly generated subalgebras, repeats possible, of the classical Laver tables with 8 to 256 elements. Closure of B, the comparison on B, the three surviving levels and the interval rule held in every case (51,581 inequalities). The example value 19 at line 212 is right.

The second program also looked for two overlapping quadruples on five marks. None of its tables had any, so the five-point step has been checked by hand only. The programs say nothing about infinite widths or about j.

## Not checked

- The audit's own certificate (lines 240 to 282) and the repository's check scripts were not run. My first search covers the same widths by a separate program.
- The comparison with LT (lines 222 to 230), the growth argument in §5 of the variants note, and §§4 to 7 of the filters note as results in their own right. I read them. They are not used for this claim.
- Łoś's theorem and the usual facts about ultrapowers by a countably complete ultrafilter are taken as standard. I did not look them up.

## Findings

1. Place: audit, lines 80 to 84, against the words "one 2-huge cardinal".
   Problem: minor. The audit starts from the measure H(2). The repository defines 2-huge by an embedding. The step from the embedding to the measure is not written.
   Repair: one sentence. Put X in U when j''ν belongs to j(X), for X a family of subsets of ν. Closure puts j''ν in M, its order type is ν = j(λ), and j''ν ∩ j(λ) = j''λ has order type λ = j(κ). Alternatively, note that from line 96 on only the embedding is used.
2. Place: variants note, §6, lines 231 to 239.
   Problem: minor. Taken alone this is a sketch. "Closure and the well-founded codes give the same computation in M" and "closure put both objects in M" hide the count of candidate trees and the graph of j on F_{ν+1}. The case v = κ of a full prefix is not named either.
   Repair: point to lines 110 to 149 of the audit, which do all of this.
3. Place: filters note, §2, line 56, "a new root uses previously constructed children".
   Problem: minor. It does not say in which order restriction, product and legality are defined at one width, and the distributive test uses all three.
   Repair: point to line 53 of the audit, which gives the order.
4. Place: header of the variants note, and the row for this bound on the principle page.
   Problem: minor, about status only. The header says "checked by a second reader", while the page calls the same bound a draft.
   Repair: give the bound one status in both places.

## What the result depends on

- The tree algebra rests on ZFC alone. The bound rests on the tree algebra and one 2-huge cardinal. No other draft in the repository is used.
- The bound from an almost 2-huge cardinal, listed on the principle page, assumes the tree construction. This report supports that assumption. It does not review that bound.

## Confidence

About 97 percent for the tree algebra and about 96 percent for the bound. What would change it: a clause of legality that fails for the new row at some prefix, most likely at t = κ, λ, ξ or ξ+1, or a place where the product test at one width needs a label not yet built. I looked for both and found neither. This is the reading of one AI system. I changed no status.
