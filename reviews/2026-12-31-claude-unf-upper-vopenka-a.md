# Report: Copying jumps with unique normal forms, section 4 (upper bound from one Vopěnka cardinal)

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/unf/copying-jumps/Normal-forms.md` at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: ZFC with one Vopěnka cardinal proves UNF: for every positive n there is a finite system of copying jumps in which every point has a unique root, there are at least n roots, and the supply condition holds between consecutive roots.
verdict: holds as written

Errors: 0. Gaps: 0. Minor remarks: 5.

## The claim as I understood it

A jump is a labeled increasing map from an initial part of a finite chain, ending at A, onto values ending at B. Its first moved point c goes above A. Whenever the endpoint of g is below the domain endpoint of f, there is a product f\*g. It moves the three data points of g by f and satisfies h(f(x)) = f(g(x)). For fixed f the product is injective in g. It equals g when g ends below c. It is left distributive. UNF asks, for each n, for a finite set of such jumps closed under exactly these products, with three properties:

1. Undoing jumps from any point ends at one root only.
2. There are at least n roots.
3. For consecutive roots b < d, every chain point a < b is the first moved point of a jump with domain endpoint b and endpoint below d.

The base theory is ZFC and the hypothesis is one Vopěnka cardinal δ. Passing to the least one costs nothing. The proof is carried out for each n inside ZFC, so the universal statement is proved, not only each instance.

## Checked

I read all of section 4 (lines 81 to 121), section 1, and the equivalence in section 2. Line numbers refer to `Normal-forms.md`.

**Cited theorem (line 87).** I looked up Hamkins, arXiv 1606.03778, Theorem 8. It says for inaccessible δ: δ is Vopěnka if and only if for every A ⊆ V_δ there is a stationary set of (<δ,A)-extendible cardinals. The definition there includes λ < j(κ), which the proof needs. The hypotheses are met.

**The filter (line 89).** Code fewer than δ predicates by ordinal tags and name a bound γ. If κ ≤ γ, then j(κ) ≤ j(γ) = γ, while j(κ) is above the source height λ > γ. This is a contradiction, so κ > γ and all tags are fixed. One embedding then preserves every coded predicate. So the filter is δ-complete and contains the tails. It is proper because each E(A) is nonempty. Restricting from a larger source height keeps j(κ) above the requested height.

**Nonmeasurability and the colors (lines 91 to 93).** The ultrapower M contains V_{δ+1} and is closed under δ-sequences, so δ is Vopěnka in M, below j(δ). Elementarity makes j(δ) the least such in M. Contradiction. If a positive set had no splitting into two positive sets, the filter restricted to it would be a nonprincipal δ-complete ultrafilter. So n positive cells exist. A positive cell meets every filter set above every bound.

**The sets E_i (line 97).** Each is in the filter. They decrease: later ones test more predicates, and the critical point of an extendibility embedding of source height at least κ+2 is measurable, hence inaccessible.

**Index count (lines 99 to 105).** At the mark of index i the old points must lie in E_{n-i+1}, because that is the set of points extendible for C, E_0, ..., E_{n-i}. At i = 1 this is E_n, where all marks are chosen. Evaluation by a map preserving E_{n-i} keeps points in E_{n-i}. Older maps preserve more predicates, and a product preserves those common to both factors. The count is right to the last intermediate mark, i = n-2.

**Algebra of the products (line 107).** If B_g < A_f, then g and the structures and predicate restrictions on V_{B_g+ω} are elements of V_{A_f}, since A_f is inaccessible. So f(g) is a rank embedding with the right critical point and endpoints, and it preserves the retained predicates. The square, injectivity and left distributivity follow from elementarity. In the last law all four products are legal, because A_g < B_g < A_f. If B_g < c_f, then g has rank below c_f and is fixed.

**Roots (lines 109 to 111).** The three data points of a product are values of f at the data points of g, so each is an old point or has an undo step to an old point. Colors are constant on undo steps. Marks have different colors. So each component has exactly one mark. A mark with an undo step would reduce to a strictly smaller mark of its own color, which does not exist. Roots are therefore exactly the n marks.

**Finiteness (lines 115 to 119).** I checked A_f < B_h < B_f for a genuine child, the absence of infinite branches, and the choice of t. I then wrote out the slide step by step. Nearest the root, the copier p has A_p ≥ t, and the later domains on the spine are below t. So each of those domains is fixed by p and lies below c_p, and each later right argument is fixed. (p\*g)\*r = (p\*g)\*(p\*r) = p\*(g\*r) is legal at every step. The small endpoint then gives a shorter term for the same label. The case with no high copier goes by induction on term size. Closure under copiers of domain below t is finite by the minimality of t. Nothing is circular.

**Cutoff (line 121).** I checked both parts: labels ending below t are old, and values below t at a label with A_f < t are given by an old label with the same domain. In the second part the endpoint of the label can be above t. The slide still works, since it uses only A_f < t for the last step. Induction on the construction then shows that no new point below t appears, which gives condition 3. Below the first mark there are no chain points, so the first interval is vacuous.

**Small cases.** With a script of my own I rebuilt both examples of section 3. They have 9 labels with no eligible triple, and 12 labels with 7 eligible triples. All product laws, unique roots and the supply condition hold. Both parts of the cutoff statement hold at each of their working marks. I also took n = 1 and n = 2 by hand: there is no jump, and all conditions are vacuous or clear.

## Not checked

- Sections 3 (the lower bound 13 for the last root) and 5, and every lower bound. They are not part of this claim.
- Standard facts taken from memory: closure of a measure ultrapower under δ-sequences, and measurability of critical points.
- Hamkins' proof of Theorem 8 was read for the class version (Theorem 6), which his text says carries over. I did not write out the version for cardinals.
- I also read `Comparisons.md` and section 11 of `Vopenka-greedy-words.md`. Section 11 gives the same closure argument in more words. Nothing in section 4 needs a result that appears only there. I ran none of the repository's scripts.

## Findings

All five are minor. They ask for a clearer sentence and do not affect the verdict.

1. Place: line 105, "Require it to preserve C, E_0, ..., E_{n-i}".
   Problem: minor. The text leaves it to the reader that older maps preserve more predicates and that a product preserves only the common ones.
   Repair: one sentence saying so.
2. Place: line 117, "slide p out to the root".
   Problem: minor. The identity used at each step is not displayed, and neither is the reason that the next domain is below c_p (it is below t, and p sends every moved point of its domain above A_p ≥ t).
   Repair: display (p\*g)\*r = p\*(g\*r) and state that reason once.
3. Place: line 121, "Use the same slide".
   Problem: minor. Here the endpoint of the label need not be below t, unlike in line 117. Only the domain is small, which is enough.
   Repair: say that the slide uses only the small domains on the spine.
4. Place: line 121, last sentence.
   Problem: minor. The conclusion is an induction over selected points that is only named.
   Repair: say that a new point f(x) < t has x < t, that x is old by induction, and that f either fixes x or agrees at x with an old map.
5. Place: line 99.
   Problem: minor. The cases n = 1 and n = 2 are not mentioned, and for n = 1 the first and last mark coincide.
   Repair: say that these cases are trivial.

## Confidence

About 95 percent that the theorem and this proof are correct. What would change it: a label in the closure whose derivation escapes the slide argument of lines 117 and 121, or a failure of the cited Theorem 8 for cardinals. I looked for the first and found none. I have no reason to suspect the second.

## What the result depends on

No other result in this repository. It depends on Hamkins, Theorem 8, and standard facts about measurable cardinals.

The reader's job did not permit a change of status. The `Status:` and `Report:` lines are left to the job that commits this report.
