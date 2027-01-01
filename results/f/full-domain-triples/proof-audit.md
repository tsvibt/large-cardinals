> **Provenance.** Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/proof-audit.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped, 1 link to unpublished material reduced to text; working-process wording restated. Not peer reviewed.

# Adversarial audit of the two bounds for F

[Return to the program and exact statement](README.md) · [Project criteria][guide]

**27 December 2026.** The [upper report](reports/F-upper-bound-audit.md) and [lower report](reports/F-lower-bound-audit.md) cover the first pass. For the new draft, [start with iterated ineffability](#iterated-ineffability). Use U1–U4 and L1–L6 below to trace its dependencies or challenge either report.

**Goal for the first pass.** Try to falsify one precise implication. Work from the definitions before trusting a draft lemma. For each imported result write out its hypotheses and the objects that meet them. Use the section numbers below to report the first failed inference. The upper and lower audits can run independently.

| Source | Role | Most consequential possible error |
|---|---|---|
| [U. Four variants](drafts/huge-P-variants.md) | §§3–4, 6 give the proposed upper route via Q. | The new operation or the full extension may exist only outside the target. |
| [L. Two copies](drafts/F-two-copies-Mahlo.md) | §§1–6 and 7A supply the interpretation shared by the lower claims. | Qualification, rollback or transfer may fail exactly at a cutoff. |
| [S. All finite subtleties](drafts/F-all-finite-subtleties.md) | §§2–8 modify the enumeration in L and propose the stronger bound. | The finite proof may work only at fixed standard arities, or only for previously named inputs. |

Do not import the Mahlo proof in L §§7B–E as an extra premise for S. Review its Mahlo-specific steps separately if a fallback is needed. The general proof translation in L §7E still needs checking. The scripts below are regression tests.

## Common finite algebra

Reprove U §3 for both exponents 3 and 4. Starting from the preorder, derive preservation of ties, strict increase up to saturation, and the action of $L_v^r$ on levels as the cut at $\delta(v)$. Check the singleton top and all uses of equality of labels versus equality of levels. Try to break an inference by replacing a representative with another having identical visible action but different products.

For words of left translations, the lower proof needs a transported word with $(J\triangleright K)J=JK$ and preservation of the stated fixed initial segment. Exhibit one such word. Flag any use requiring application to be independent of the chosen spelling of a word.

## Upper audit

**Target.** A derivation in ZFC plus one fixed 2-huge cardinal, uniformly in the requested number of marks. Reconstruct U §6 using [the one-huge prototype][proto] and the **distributive** version of [generated filters][filters]. A proof using a higher order for each larger instance would miss this target.

### U1. Rebuild the algebra

Check [generated filters][filters] §§1–3 from the tree definitions. Prove that restricting a child preserves its future response rule, including identity prefixes and canonical cuts. Verify that padding and restriction are homomorphisms. Try two different child trees over the same visible list. A proof that identifies them by comparing only their lists loses precisely the hidden data that control later products.

For finite generation, specify the well-founded relation and the induction on smaller widths. Bound the reachable children of a proper node by the closure of the projected generators at its shorter width. If any step uses finiteness of the original closure, isolate the circularity. Check that the proof covers every term, including identity left factors.

### U2. Locate the exact use of closure

Fix a set-derived $j:V\to M$ with consecutive critical points $\kappa,\lambda,\nu,\xi$ and $M^\nu\subseteq M$. Give the set-coded hypothesis and verify the needed fragment of elementarity. Make a list of each object used inside $M$, its code size, the closure or definability argument putting it there, and the reason $M$ computes it correctly.

- At $\kappa$ and $\nu$, try to build a proper label whose visible list is bounded but whose descendant widths are unbounded. Justify the padding claim on whole trees.
- At $\nu+1$, prove the classification of length-$\nu$ lists and the legality of collapsing the canonical cut to a symbol. Count the remaining codes including all edge indices. Explain separately the bound $|F_{\nu+1}|\le\nu$ and agreement on the algebra and restrictions.
- For the new row with list $j\,''(\nu+1)$, verify that its entire child rule $b\mapsto j(b)$ belongs to $M$. For every prefix at $t$, let $q$ count the image points below $t$ in their inherited order. Establish $j(b)|t=j(b|q)|t$ **as labels**, including gap, endpoint and identity cases. Check the crossing condition for every proper prefix.

### U3. Reflect and extract

Write the induction formula with its last three parameters displayed. In $M$ retain the old list with all its witnesses, append $\xi$, and exhibit the new consecutive window **in the same algebra**. Check that elementarity returns the desired statement at the old width, with no new parameter for an external row. Repeat with the same embedding.

Clip after the fourth point of each chosen trajectory, pad back and take the generated algebra. Prove that every generated label respects the four-step bound, that comparison agrees with the first moved point, and that every required mark is realized. Verify U §3's induction from consecutive windows to arbitrary quadruples, including the cases of the first and last windows. This should give Q.

### U4 Cut directly to F

**Proposed shortcut to check.** This would let the upper audit bypass the stronger continuation conclusion C and the canonical quotient of U §4. It still needs U1–U3 or another proof of Q.

Take an order-4 Q table $A$ on at least $\max(4,k+1)$ marks and retain the first $k$. Let

$$
 B=\{t\in A:L_t^3(t)=e\}.
$$

Every $e$-preserving endomorphism preserves $B$, so $B$ contains $e$ and is closed under the product. For $t\in B$, transport gives $L_t^3L_t=L_{L_t^3(t)}L_t^3=L_t^3$, so the third-power comparison on $B$ is the inherited fourth-power comparison.

Given a trajectory $z:a\to b\to c\to d$, choose any label $v$ at $d$. Set $U=L_v^4$ and $x=U(z)$. As $U$ is an endomorphism cutting levels at $d$,

$$
 L_x^3(x)=U(L_z^3(z))=e,\qquad L_x U=U L_z .
$$

Thus $x\in B$ and the first three trajectory levels survive. For $y\in B$ at $i<c$, $U(y)$ ties with $y$ and $z(i)<z(c)=d$. Hence $L_x(y)$ has the level of $L_x U(y)=U L_z(y)$, namely $z(i)<d$. This uses no equality of the two input labels.

For a required quadruple use its own fourth mark. For any triple use a later mark, available by construction. For $k\ge3$ this realizes every retained mark in $B$ via its triples. For $k<3$ thin a three-mark example. **Attack** the inheritance of the preorder and the uses of ties above. If this shortcut fails, check the original $Q\Rightarrow C\Rightarrow F$ argument instead.

## Lower audit

**Target.** A PA proof from F of uniform soundness for the theory stated in the [program](README.md). Work backwards from a code for an alleged proof of a false halting assertion. Distinguish what holds in a finite table, in a finite realization, in the selected auxiliary structure, and in an interpreted set universe. Crossing those boundaries is the main risk.

### L1. How much of the chain survives?

Rebuild the fresh edge in L §1 using F alone. Verify all mark counts, including the spare $b<t<c$. Check $A^2(i)<d$ throughout $i<b$, especially above the last entry of the original column. Check the second images of the transported rows $R_i$ and the order of the factors in $D_i$. Produce the next edge by prepending a displaced copy. Look for an illicit assumption that images are marked or that an arbitrary old edge can be iterated.

In L §6A track the final move away from the numerical base. The required diagram has $O\to T$ and $PO\to T$. No guarantee is given that $PT$ survives. List every later use of $P$ and try to force an unlicensed third application. In these proofs $P$ denotes an action locally, distinct from the triple-only principle.

### L2. Try to break the endpoint modification first

Compare L §§2–4 and 6B line by line with [Hu §§5–8][Hu]. Use the endpoint $p_c=a_c$ throughout. In a trial where the cell grows, pick an input admitted only after growth. Check that rollback of both readings is invoked solely on old inputs, including after further action.

- For the first storage bit exhibit the actual two simultaneous readings and their low-qualified witnesses. Derive the contradiction with $L_0$ at the permitted action. Reject any argument that rolls back a universal decision over the enlarged range.
- For the second bit $D_2$, write both reversals of implication in full, including at later slots. Check the successor requirement for simultaneous readings versus simultaneous rejections.
- Apply S §2's modified admissibility check at **both** heights $H$ and $h=H-1\ge7$. The shorter columns use the original actions fixing through $B_H$. Rebuild the record enumeration under the joint constraint. Check comprehension on inputs named after the record was chosen.

If the short-column condition fails, rerun the dependency check for bottom arithmetic in L §4 too. It also uses a truncated chain.

### L3. Reconstruct the interpretation and the PA argument

1. In L §§3–4 show how finite conditions are extended, how arbitrary simultaneous height and length are preserved, and why a decision on names yields the stated satisfaction clauses. Recheck compression with all retained columns. Identify every appeal to [Hu][Hu] that presupposes a common shift, and replace it or stop there.
2. In L §§5–6D check equality by interchangeability, well-founded labels, bisimulation and the induced membership relation. Reconstruct Power Set and the collecting row inside the larger segment. For transfer in §6C use only the visible prefixes. Verify that the formula may quantify over the claimed domain with precisely the allowed parameters.
3. In L §7A justify agreement with the ambient interpretation on old subsets, well-foundedness, bisimilarity, and natural numbers. Prove $N_c\prec N_d$ with the requisite uniformity. Try a formula using $d$ as another supposedly fixed parameter. It should be disallowed.
4. Specify PA definitions for proof codes, finite search, signed tests, bounds and translations for changing formula codes. Check the induction on lines for arbitrary internal proofs, including Separation and Replacement instances and the constructible interpretation of ZFC. A metatheoretic recipe for each standard formula is insufficient. Identify the exact partial satisfaction relation used and why its construction avoids unrestricted arithmetic truth.

Report separately how far this goes for Zermelo theory, ZF and ZFC. If only individual sentences or consistency survive, state those results at their actual strength.

### L4. Can a newly supplied label be copied?

In S §3 start with a fresh qualified $x$ in cell $c$ at $T$. Follow the position-seven witness of the edge from the old anchor to the last column. Draw up a table of the times, cells and qualifications before the move and after discarding that last column. Verify the one-sided comparison with the earlier representative, the common prefix through position six, and survival of all previous pairs.

For the subsequent agreement argument set $I=Q\triangleright P$. Derive $Ic=Qd$ and $Ix\preceq Qx'$ at the common comparison time $QT_0$ with extensions written out. Try $Qd\ne d$ and a saturated last coordinate of $QT$. Both must be allowed. Show that the direction of monotonicity works for each sign. Do not silently replace a pairing by a definable map on names.

### L5. Does one realization cover every internal arity?

Audit S §§4–7 twice. First grant the pairing lemma and check the set calculation. Then grant the calculation and try to break its finite implementation.

- **One reduction.** For $m=\ell+1$, take the section $g(s)=f'(s\cup\{\kappa\})$ of the upper list. Shrink the lower reservoir using Update in S (5). Check that homogeneity pulls back, the copied reservoir still contains $\kappa$, and the arity-zero intersection is retained. Only Update must transfer. Transferring Section would require a third cutoff.
- **Five rules.** Justify selection on names and subsequent use on unnamed inputs separately. Trace Rules I–V at the common start. Show what is preserved when a witness is created, including the two active pairs, each outer command and the old parameters. Never split a signed conjunction into separate finite facts without a rule. Keep the numerical arity as data in fixed formulas.
- **One chain.** Let $n$ be the assigned value of the named arity. Recover $K(n+2)$ edges at the shorter height from the support of a bottom number in the same realization. Stress-test $n$ much larger than $H$. Give the fixed rank threshold and recompute the cost $b$ independently of $n$. Verify the induction invariant after both advancing the start and removing the last edge. With $K=b+4$ the proposed accounting is

  $$
  (b+2)+n(b+3)+(b+2)<K(n+2).
  $$

  The arithmetic inequality is easy. The work is proving that no command, agreement or new witness incurs an uncounted cost.

If only fixed arities survive, identify the largest verified fragment and any separate argument for uniformity. Do not infer reflection for a scheme just from separate external derivations.

### L6. What descends to the inner model?

In S §8 check that the relevant clubs, finite subsets, list values and numerical arities agree between the ambient structure and the constructible segment. Recover a homogeneous tuple of length $m+1$ meeting the club. Prove it is in the inner model even for internal $m$. The stationary homogeneous set itself need not descend.

Check that a **single** $\kappa$ works for all those arities, and that for every old ordinal $\alpha$ the same $\kappa$ is above $\alpha$. Relativize the whole sentence to the constructible class before reflecting from the larger segment to the smaller one. Finally run the proof translation of L3 with that extra axiom. Review the optional second run of S §8 separately.

## Iterated ineffability

The [new draft](drafts/F-iterated-ineffability.md) is denoted by I. It came after both reports. Get a separate verdict on $\mathrm{PA}+F\vdash R(T_{\omega\cdot2})$ before considering the scheme. Use the definitions of I §1, including the nonstationary ideal at index zero. The data to keep in view are the paired state, its upper reservoir containing $\kappa$, and the lower failure at $(b,n)$, representing $\omega b+n$.

| Item | Check | What would break the step? |
|---|---|---|
| I1. Constructibility, §§2–3 | Derive $M=(V_\kappa)^W$ from transitivity and elementarity. Show that restricting the lower list's ordinal-pair relation below each $\alpha<\kappa$ puts it in $M$. Transfer Local and take the upper restriction at $\kappa+1$. | Stopping at $\kappa$ loses the critical row. Including large tags in every entry may put a bounded restriction outside $M$. Requiring the full upper list in $W$ would need an additional argument. |
| I2. One successor, §§3–4 | From $A=f'(\kappa)\in W$ build $Z=\{\beta\in Y:f(\beta)=A\cap\beta\}$ in $W$. Transfer (4) on the three active pairs. Use membership agreement to get $A'\cap\kappa=A$. | Transferring the definition of $A$ itself would compare two cutoffs at once. Rule verification may mention both. Check application to unnamed inputs and the separate output signs. |
| I3. All heights, §5 | Reconstruct the admissibility test at every $7\le h\le H$ with unchanged slots, numerical domains and actions fixing through $B_H$. Test the first bit when there is a short successor and no full successor. | Reusing complementarity solely from full columns, or calling a rule whose rank exceeds the shorter prefix, would leave a gap. |
| I4. Second restart, §§4–5 | Trace $(2,0)\to(1,m)\to(1,0)\to(0,n)\to(0,0)$, expanding both finite descents. Allow $n$ to dwarf $m$ and $H$. Recompute $K(n+2)$ as an actual present bottom label at the new start. | The proof cannot reserve the second length at the beginning. Truncate the original minimizing chain **before** transport. Its transporting witness may act on the numerical chain only. Keep the current pair and commands, and discard the unused future. |
| I5. Proof codes, §6 | Verify an arbitrary supplied proof using a separate axiom for each positive numeral. Track the maximum numeral in the proof and where this fixes a height threshold. Use the lower report's uniform translation. | Externally many proofs of individual instances would leave the uniform scheme claim open. Conversely, the scheme does not give an arbitrary block count chosen after the original height. |
| I6. Strictness, §7 | Check the coding clubs, the limit step of (5), the passage to $P_\omega$ on the set of $P_\omega$ points, and absoluteness at $V_\kappa$. Reconstruct the consistency assumptions for each nonreversal. | This comparison is separate from the implication from F. Distinguish a finite tuple, a stationary homogeneous set, and a set which can answer another adaptively chosen list. |

**Separate extensions.** For I §8.1 verify the dummy codes and guarded branch for the terminal shrewdness test, including the location of the parameter intersections. For I §8.2 check that (7) is uniform in the relation code with the formula fixed, and that the induction over initial segments takes place inside $W$. A problem confined to these extensions leaves the main claim of I §§1–6 intact.

**What to save.** Supply an invariant for I4 before and after the second change of height. List the first unavailable test or action if the invariant fails. Distinguish a problem needing three or more heights from a problem already present in S. In the latter case, trace the effect on the earlier lower report, including its independent Mahlo argument.

## Audit the two comparisons last

- **Friedman.** Check [Theorem 4.18][B] for the exact version of Proposition B and the theory $S^+=\mathrm{ZFC}+\forall m>0\,\exists\delta\ (\delta\text{ is }m\text{-subtle})$, where $m$ ranges over naturals. Verify proof conversion from $S^+$ to $T_\infty$ and uniform finite checking of B. If $S^+\vdash B$ and $\mathrm{PA}+F\vdash R(S^+)$, this gives $F\to B$ over PA. A PA reversal would make $S^+$ prove its own consistency.
- **LT.** Check [Hu's Theorem A][Hu] with $T_H$ the ZFC scheme asserting existence of an $r$-huge cardinal separately for each standard positive $r$. Verify the convention for 2-huge and the base for $\mathrm{LT}\leftrightarrow R(T_H)$. If $T_H$ proves F, instantiate the proof at arbitrary $k$ and apply reflection to the witness search. A PA reversal $F\to\mathrm{LT}$ would make $T_H$ prove its own consistency.

Both nonreversals require consistency of the respective theory and the indicated formalized implications. Do not generalize the comparison with B to all Friedman principles.

## Reproduce the finite checks

From this directory, run Python 3.10 or later with assertions enabled. No third-party packages are needed.

```sh
python3 drafts/check-huge-variants.py
python3 check-direct-cut.py
python3 drafts/check-subtle-step.py
python3 drafts/check-iterated-step.py
python3 drafts/check-top.py
```

| Computation | Observed result | Limit |
|---|---|---|
| Variants | 31- and 45-label F examples, the 28-label obstruction and a 1,090-label G example | The largest case inherits distributivity from the classical table. |
| Direct cut | 1, 5, 21 and 1 choices of trajectory row and cutting label in tables of size 32, 64, 128 and 46 | Local cuts only. |
| Section and Update | 32,768 + 16,384 + 512 + 32 = 49,696 instances and three negative controls | No stationarity, pairing or interpretation is tested. |
| Iterated update | 2,131,016 instances across cutoffs 1–5, two negative controls and 100,000 budget examples | Checks entry agreement and edge arithmetic. No cutoff transfer, restart or stationarity is tested. |
| Adding a level | Sizes 2, 4, 8, 16, 31, 61 and the failed greedy lift | A control for the construction project. |

The [upper report](reports/F-upper-bound-audit.md) also includes a standalone Python certificate in its appendix for the width-four obstruction.

For the additional negative control, give the variants script `--jobs PATH` where PATH is the folder of the older constructions, here [`results/huge/overlapping-triples`](../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md). The 2,226- and 6,859-label tables each fail the five-mark F test for every choice of marks. No computation here tests the unbounded assertion.

## How to record a verdict

Record the exact draft revision, claim, base theory, imports actually checked, and verdict for each item. Distinguish **refuted**, **gap**, **checked on paper**, **computed**, **formalized** and **untested**. For a failure supply the earliest bad line, a minimal counterexample or the missing hypothesis, affected downstream claims and the strongest surviving statement. For a repair keep F fixed and ask a fresh reader to attack the repaired step. End with **continue**, **simplify** or **redirect** against the [project criteria][guide].

[guide]: ../../../method/criteria.md
[filters]: ../../delayed-deletion/upper-bound-attempts/DD-generated-filters.md
[proto]: ../../huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md

[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[B]: https://www.kurims.kyoto-u.ac.jp/EMIS/journals/Annals/148_3/friedman.pdf#page=34
