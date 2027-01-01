# Report: One request at a time (one-request Deletion, and Local Partial Swaps at remarkable cardinals)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [the note](../../results/supercompact/one-request-deletion/README.md). The note was not yet committed. The text read has SHA-256 beginning `03f245a310b6`, the script `b0ac9d2e0d7b`, in a working copy at commit 32234a0a8ff2. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate job that took no part in the work
other vendor: no; both writer and reader are Claude
claim: (1) One-Request Deletion holds for every n by a finite construction with primitive recursive bounds. (2) ZFC proves that Local Partial Swaps (R), with or without its size bound, is equivalent to the consistency of ZFC with at least r remarkable cardinals, one axiom for each standard r; for fixed n, ZFC with n-2 remarkable cardinals proves R for that n. (3) Over ZFC, Partial Swaps implies R; if ZFC + R is consistent, it does not prove Partial Swaps; ZFC with 0♯ proves R.
verdict: holds with repairs named

Theorems 1 to 4, Propositions A to C and the lemmas hold by my reading, with the inputs listed at the end. The two repairs concern the worked example and one sentence of the summary. No proof has to change. I did not look at another report on this note.

## What was read

- The note, every line, and [check.py](../../results/supercompact/one-request-deletion/check.py), every line.
- [Partial swaps](../../results/woodin/partial-swaps/virtual.md), [How many destinations?](../../results/woodin/partial-swaps/destinations.md), and the pages on [Deletion](../../principles/deletion.md), [Partial Swaps](../../principles/partial-swaps.md) and [virtually Woodin cardinals](../../definitions/virtually-woodin.md), for statements and definitions.
- Web versions of the two cited papers, through a tool that extracts passages. They confirm Wilson's Definition 1.1, his remark that remarkable cardinals are Σ₂-reflecting (which includes inaccessible), and Lemma 2.1 and Theorem 3.4 of Dimopoulos, Gitman and Nielsen. I did not read their proofs.

## Checked

**Definitions.** The definition of remarkable is Wilson's and agrees with the row in the [index of definitions](../../definitions/README.md). R is Partial Swaps with one interval, words with first letter largest, and increasing matchings. The remaining clauses agree, including the ranges of i, j and l.

**Theorem 1.** I derived both cases of the claim again. The induction is on old letters only, since new letters are put above k. The new letter's own row law follows from the law for x and the law for p, as written. Each request adds at most one letter per old letter plus one, which gives the primitive recursive bound.

**Size bound.** I counted the sampling step of section 5: at most $q_l+1+2l+(1+\binom l2)q_l^2+d\,q_l^d$ letters. This is within $q_{l+1}$. The maximum of each stage is the new record.

**Propositions A and B.** Both hold. In A the restriction to the sample keeps every tested pair, because its two letters give a partner one stage later. In B two more letters c, e are needed per pair of records. The size bound of R still covers them.

**Lemmas 1 and 2.** I checked that $V_\mu$ and $V_{\bar\mu}$ compute cardinals and the failure of $E$ correctly, that $j(\kappa)$ is above everything needed, and that the target $\eta'=\eta$ is below $j(\kappa)$. Remark (ii) is right: the submodel contains $\lambda+1$, so the collapse keeps $j(\kappa)$ above $\lambda$.

**Theorem 2.** Checked: the index of a set that involves γ is at least γ, so the labels carry what they should; the name of a family moves exactly its labels; $\mathcal C_{ij}$ has a name below $b_{j+1}$; one condition serves a whole finite part, which is what preservation needs; restriction to the sample changes nothing that is tested.

**The coding in 6.2.** This is the step the note calls riskiest. I checked it on paper and by a program of my own.

- On paper: the bit of a head does not depend on the suffix, by a direct argument with no induction along the order, so an ill-founded order does no harm. Every auxiliary letter can be chosen among tags and target letters.
- By program: I compiled one real graph. It has the recursion $C(x)\leftrightarrow\phi(x)\wedge\neg\exists y<x\,C(y)$ with $\phi(x)$ = "x swaps y with some letter below x", and a second phase that calls C with a lowered first letter. On 12 random systems of matchings on 14 letters, with ten tags, the computed bit was the truth value for every first letter at or above the tags and all arguments. Bits at two different first letters agreed whenever the arguments were at most the smaller one. For about 3,800 pairs of heads, correct ones and damaged ones, I searched the suffix letters, all bounded by the target's first letter. A suffix existed exactly when a listed transition was allowed. This is a test of one formula on small systems, done on heads and not on full words. It is not a proof.

**Section 6.3.** Facts 1 to 6 hold. I checked that each use of a least letter is for a bounded formula, that each recursion has clauses bounded by its arguments, and that maps covering $b_i$ or y exist by one request from a starting member. The passage to one structure is sound: the list of instructions and the graph are chosen for each finite fragment, and the defining clauses of activity are not among the axioms.

**Section 6.4.** All axioms of ZFC hold as argued. Replacement and Power Set use formula (1) at $u=\beta_i$ with x and the parameters fixed, and then uniqueness or fact 6. Separation for $N_i$ needs fact 5 at $i+1$, which is available for all i.

**Section 6.5.** The family is a set of N, since labels and values lie below $a<\beta_{m+2}$. Members of the forcing may send $\beta_m$ to different places. This is harmless: the relations on the target side are absolute, so they have one meaning. Every requested ordinal gives a dense set. The map h is elementary, has critical point κ, and sends κ above μ. The count $m=r+1$ is right.

**Section 7.** Theorem 4 and Proposition C hold. The argument with the second incompleteness theorem uses only that R is $\Pi^0_1$ and that ZFC with one virtually Woodin cardinal proves R.

**The script.** I read it and ran it again. The output is the one stated in section 10 (92 kept words, 75 and 534 letters), in about 0.1 seconds.

## Not checked

- The proofs in the cited papers, and the two results of this repository that section 7 uses (Partial Swaps gives the consistency of one virtually Woodin cardinal; ZFC with 0♯ proves Partial Swaps). I read them only as statements.
- The remark in section 3 that one map for all requests would give 0♯. The note says that no source was opened and that it is not used.
- The claims on earlier literature in section 9.

## Findings

1. Place: section 2, "Example".
   Problem: the example is not a witness of R as defined. The size bound, stated just above it, asks for $|X_0|\le q_0=1$, but the example has $X_0=\{0,1\}$. It is a witness of $R^-$ only. The script does not test the size bound.
   Repair: put $X_0=\{1\}$ and change nothing else. The record $b_0$ is still 1. I ran the script's own test on this version: it is accepted, with the same 92 kept words. Here $q_0,\ldots,q_3$ are 1, 29, 16017 and 4874357517, and the sizes are 1, 3, 6, 14 and 15. Alternatively, say that the example is for $R^-$. It would help to add the bound to the script.
2. Place: Summary, last paragraph ("The new ingredient is locality. It lowers the strength from virtually Woodin to remarkable").
   Problem: this is not shown. R differs from Partial Swaps in two ways: the words are local, and there is one interval. The virtually Woodin calibration is for arbitrarily many intervals. For one interval with full words, the source gives only Con(ZFC) from below and one virtually Woodin cardinal from above. So nothing in the note separates the effect of locality from the effect of having one interval.
   Repair: say that R, with one interval and local words, has the strength of remarkable cardinals while the full Partial Swaps has that of virtually Woodin cardinals, and that the strength of one interval with full words is not determined here. The criteria table (row 15, 17) speaks of "the role of locality" and needs the same care.

Points of wording, which affect no claim:

3. Place: section 6.2, "The auxiliary letters must be at most the first letter of the target".
   Problem: the witness $(q,p,z)$ uses z, which need not be a tag or a target letter for two arbitrary equalities.
   Repair: say that the second equality is always a link of the chain, so z and w are tags. My program used this form.
4. Place: section 6.2, "Calls".
   Problem: a call that lowers the first letter to $u'$ has a target only if all its other letters are at most $u'$. Otherwise the target is not a word, and the call reads as "false".
   Repair: say that such a call is guarded by "arguments at most $u'$" and that unused slots are filled with a tag. The use under "Local recursions" satisfies this.
5. Place: end of section 6.3, "we may cut the structure to the letters below some $\beta_k$".
   Problem: this can be read as cutting at one fixed k.
   Repair: "keep exactly the letters that lie below at least one $\beta_k$".

## What the result depends on

- [Partial swaps and virtually Woodin cardinals](../../results/woodin/partial-swaps/virtual.md), sections 3 to 6: checked by a second reader, assuming published results of Dimopoulos, Gitman and Nielsen. Used in Proposition C only.
- [How many destinations?](../../results/woodin/partial-swaps/destinations.md), the bound by 0♯: checked by a second reader, assuming Silver's theorem and the same published results. Used in the corollary of section 5 only.
- Published: absoluteness of embeddings of countable structures (Dimopoulos, Gitman and Nielsen, *The virtual large cardinal hierarchy*, 2021, arXiv 2109.06079, Lemma 2.1), and the inaccessibility of remarkable cardinals (Trevor M. Wilson, *Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle*, 2018, arXiv 1807.02207).
