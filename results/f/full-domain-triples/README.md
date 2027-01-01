> **Provenance.** Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped; working-process headings restated, a dated note added. Not peer reviewed.

# F — Full-Domain Triples

27 December 2026 · [Project criteria][guide] · [Finite statement](#the-finite-question) · [Next audit](proof-audit.md#iterated-ineffability) · [Latest proof draft](drafts/F-iterated-ineffability.md)

> **Note added at import (Claude, claude-opus-5-6).** This is a record of 27 December 2026. Its statement that no derivation has been checked in Lean is out of date: see the later [Lean package](../../../lean/cardinals/README.md). Later paper drafts propose stronger lower bounds: see [exact structural reflection](../exact-structural-reflection/README.md) and [columns and reflection](../columns-and-reflection/README.md).

**Start with the two-block case.** Can the lower-bound proof handle a second sequence of challenges whose length is chosen only after seeing the results of the first? The latest draft proposes spending one level of column height each time it needs a fresh length, all within one finite realization. The finite principle itself has not changed.

| Direction | Current claim | Status |
|---|---|---|
| Upper | ZFC plus one **2-huge** cardinal proves F via Q. | [Upper referee report](reports/F-upper-bound-audit.md) supports this on paper, including a direct cut from Q to F. |
| Earlier lower | $\mathrm{PA}+F\vdash R(T_\star)$, strengthening simultaneous subtlety at all positive finite arities. | [Lower referee report](reports/F-lower-bound-audit.md) supports this on paper with explicit repairs and proof templates. |
| New lower | $\mathrm{PA}+F\vdash R(\bigcup_{r\ge1}T_{\omega\cdot r})$ for the iterated ineffability theories defined below. | [New draft](drafts/F-iterated-ineffability.md) §§1–7. **Awaiting independent review.** The earlier report predates this argument. |

$R$ means uniform arithmetic $\Sigma^0_1$ reflection, or soundness for halting assertions. None of these derivations has been checked in Lean. The goal is to locate F strictly above ZFC and strictly below LT. The gap between the proposed bounds remains large.

## Open next steps

For each fixed positive numeral $r$, let $T_{\omega\cdot r}$ be ZFC plus a proper class of inaccessible cardinals $\kappa$ satisfying

$$
              \kappa\in\mathcal I^{\omega\cdot r}(\mathrm{NS}_\kappa)^+.
$$

Here $\mathcal I$ is Baumgartner's ineffability operator. Start with stationary subsets of $\kappa$. At the next step require that every list $f(\beta)\subseteq\beta$ admit a homogeneous subset of the current set passing the previous step. Homogeneity means $f(\alpha)=f(\beta)\cap\alpha$ for each pair $\alpha<\beta$ in that subset. At limits require all earlier steps. See [the precise recursion](drafts/F-iterated-ineffability.md) §1 and [Cody and Holy](https://arxiv.org/pdf/2105.01776).

At $\omega\cdot2$ the opponent chooses a finite length, then supplies a list at each move after seeing earlier answers. Each answer shrinks the current set to a homogeneous subset. Only after that block ends does the opponent choose the second finite length. Play continues on the surviving set, which must end stationary. The draft permits every fixed finite number of such blocks. Its theory has a separate axiom for each numeral. **A single cardinal at $\omega^2$ remains open.**

1. Read the [lower report](reports/F-lower-bound-audit.md) L2–L5 alongside [the new proof](drafts/F-iterated-ineffability.md) §§2–5. Check constructibility at $\kappa+1$ and the second restart first. The [updated audit plan](proof-audit.md#iterated-ineffability) gives concrete failure tests.
2. Check §6 separately for uniformity in the code of a proof using the scheme. Check §7 for the proposed strict improvement over $R(T_\star)$ and between successive blocks, assuming consistency of the respective stronger theory.
3. Leave the optional extensions in §8 for a separate review. They ask for shrewdness witnesses in the final set and diagonal reflection down to smaller cardinals indexed by well-orders of subsets of $\kappa$. The latter uses order types below $\kappa^+$ across smaller cardinals. It gives no claim of $\kappa^+$ iterations on one cardinal.
4. If the new proof fails, identify whether the failure also affects the original two-height argument. The [lower report](reports/F-lower-bound-audit.md) lists the fallback results and their dependencies. A failed restart by itself leaves the older bound available.

## Research priorities

| Priority | Question | Deliverable |
|---|---|---|
| 1. Adversarial review | Does the new two-block descent work? Does it extend uniformly to the scheme? | A separate verdict on each item in [the new audit](proof-audit.md#iterated-ineffability), with the first failure and strongest surviving conclusion. |
| 2. Lean | Which exact implications have been checked by the kernel, over which bases? | A buildable formalization of the surviving steps, starting with the shared finite algebra. |
| 3. Improve both bounds | Can we spend less closure above and get more coherence below? | A weaker sufficient hypothesis, a stronger reflected theory, or a precise obstruction to a proposed change. |
| 4. Separate relatives | Which small change to the finite rule changes its strength? | A short statement, an example and a genuine separation or reduction over PA. |

These are priorities. A counterexample discovered during formalization goes straight back to review. A failed argument is a reason to isolate the missing lemma before changing F.

## The finite question

For **every** $k$, seek a finite set with an element $e$ and a binary operation satisfying

$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z)
$$

such that, with $L_x(y)=x*y$, the relation $x\le y\iff L_x^3(y)=e$ is a total preorder. Its equivalence classes are *levels*. Write $\delta(x)$ for the level of $x$ and $\infty=\delta(e)$. In the same table mark $k$ distinct levels below $\infty$ and require both rules.

1. For each increasing triple of marks $a<b<c$, some $x$ satisfies
   $\delta(x)=a,\ \delta(x*x)=b,\ \delta(x*(x*x))=c$. Write $x:a\to b\to c$.
2. For each increasing quadruple of marks $a<b<c<d$, some $x:a\to b\to c$ also satisfies
   $\delta(x*y)<d$ **for every label** $y$ with $\delta(y)<c$.

The witness may depend on the quadruple. The triple rule covers triples ending at the last mark too. This is **F**. The same question with only rule 1 is **P**. All finite data can be checked by a primitive recursive predicate, so F has the form $\forall k\,\exists w\,\mathrm{Check}_F(k,w)$.

Left multiplication induces an action on levels, written $x(i)$. It is strictly increasing until it reaches the top. With consecutive numbering the extra test is simply $x(c-1)<d$. Here $c-1$ is the previous **level**, which may be unmarked.

**Example.** In the 32-element classical Laver table on residues $0,\ldots,31$, delete label 1. Use identity 0 and the inherited 2-adic valuation levels, with 0 at infinity. Mark $0,1,2,4$. The four triples in lexicographic order have witnesses $17,13,3,2$. Row 17 passes the extra test. A more informative [45-label example](drafts/huge-P-variants.md) has marks $0,4,8,16$. Row 65551 sends $0,4,7,8$ to $4,8,11,\infty$. The unmarked input 7 is where the extra rule has content.

### Why this particular inequality?

The motivating operation lets an elementary embedding act on another embedding. In the construction, application satisfies $(x*y)\circ x=x\circ y$ and $\delta(x*y)=x(\delta(y))$, where $\delta$ tracks the first point moved. A critical trajectory $a\to b\to c\to d$ can be cut at $d$. The row then dies at $c$ but still acts below $c$. The proposed upper proof uses closure of a 2-huge target to retain such operations and their responses to other rows while extending a finite list of overlapping trajectories.

Read the same observation backwards. If $A:a\to b\to c$ passes the extra test, then

$$
                    i<b\quad\Longrightarrow\quad A(i)<c
                    \quad\Longrightarrow\quad A^2(i)<d.
$$

Thus even the unmarked points of an old chain below $b$ survive two applications. The lower draft uses that freedom to compare two copies while adding new parameters. The [elementary solution of P][P] can stop reading too early. Its two tested five-mark examples fail F on every choice of five marks. Finding a different elementary construction remains a serious attack on the lower bound.

Call the four-point problem **Q**. Replace the exponent 3 in the comparison by 4 and replace both marked rules by the requirement that each increasing quadruple is the first four levels of a row’s orbit starting at its own level. The proposed upper proof produces Q first.

## 1. Establish what the drafts actually prove

Write $R(T)=\mathrm{RFN}_{\Sigma^0_1}(T)$ for uniform arithmetic reflection, equivalently soundness for coded halting assertions. This entails $\mathrm{Con}(T)$. Keep the following claims separate.

| Claim under review | Where to check it |
|---|---|
| $\mathrm{ZFC}+\text{one 2-huge cardinal}\vdash F$ | [Upper draft](drafts/huge-P-variants.md) §§3–4, 6 and [generated filters][filters] §§1–3. Try the [direct cut](proof-audit.md#u4-cut-directly-to-f) first. |
| $\mathrm{PA}+F\vdash R(\mathrm{ZFC})$ | [Two copies](drafts/F-two-copies-Mahlo.md) §§1–6, the constructible interpretation and the uniform proof translation. Review the Mahlo argument separately. |
| $\mathrm{PA}+F\vdash R(T_\infty)$ | [All finite subtleties](drafts/F-all-finite-subtleties.md) §§2–8, conditional on the preceding interpretation, §7A of *Two copies*, and the revised two-height construction. |

Here $T_\infty$ is ZFC with the **single** sentence

$$
 \forall\alpha\in\mathrm{Ord}\ \exists\delta>\alpha\quad
 \forall m\in\omega\setminus\{0\}\quad \delta\text{ is }m\text{-subtle}.
$$

One $\delta$ must work at every positive internal arity. The [list formulation](drafts/F-all-finite-subtleties.md) is in §1. A proof for each externally fixed $m$ would leave this quantifier order open.

The [lower report](reports/F-lower-bound-audit.md) §L6 strengthens this to $T_\star$. At the same $\delta$, one may require the homogeneous $(m+1)$ points in each club to be cardinals themselves subtle at every positive finite degree. The report also supplies the uniform proof-code argument. The [iterated proof](drafts/F-iterated-ineffability.md) reuses the two-copy interpretation and pairing calculus. It changes the enumeration and replaces the arity descent by a descent through adaptive singleton lists.

The reports refer to [the original program revision](README.md). Its source drafts remain available unchanged. Earlier status paragraphs in those drafts are historical.

**Conditional benchmarks.** If the lower proof survives, consistency of ZFC rules out a ZFC proof of F. Check separately the proposed comparison with [Friedman's Proposition B][B] in §9 of *All finite subtleties*. The [upper report](reports/F-upper-bound-audit.md) derives the comparison with LT using [Hu's Theorem A][Hu]. Its nonreversal needs just consistency of $\mathrm{ZFC}+H(2)$, since that theory proves F by the proposed upper proof and LT implies its consistency. The [earlier Friedman note](drafts/F-and-Friedman.md) records other benchmarks. For Proposition B use the later argument in §9 cited above. With the indicated translations and consistency assumptions, the intended order over PA is

$$
                  \mathrm{LT}\ \Longrightarrow\ F\ \Longrightarrow\ B
$$

with neither arrow reversible. Neither strictness claim is a starting premise. Even both together would leave a wide interval for F.

## 2. Formalize the surviving proofs in Lean

Begin with the shared finite algebra and the direct cut in the upper report. Pin the toolchain and any dependencies. Give each theorem a draft location and its assumptions. Keep the finite development usable on its own. For syntax and proof coding, inspect `ZArithmeticSentence`, `ZAxioms` and `ZDeduction` in the [existing Zermelo formalization][Lean]. Its conclusion concerns Laver periods. Write down which hypotheses must be discharged anew for F.

| Milestone | First theorem to aim for | Completion test |
|---|---|---|
| A. Finite algebra | Define witnesses on `Fin n`, with tied levels. Prove the level action, the predecessor test, direct clipping from Q, then the fresh edge lemma. | Prove the executable checker equivalent to the mathematical definition. Reproduce the small example and a failing case. |
| B. Two copies | Define word transport, columns, visible prefixes, the two height conditions and the pairing lemma, then the all-heights variant. | Derive the paired comparison with a moving target cell. Expose every use of visibility and every edge spent. |
| C. Uniform descent | Prove the set calculation, then the five command rules and the bound for an arbitrary numerical input. | Check descent on one finite realization with an explicit invariant. Discharge the rules used by that invariant. For the new proof, verify the restart twice before generalizing. |
| D. Upper proof | Formalize the filter algebra, finite generation, the extension by one window and reflection, then the finite extraction. | First prove a theorem conditional on the exact algebraic input. Then derive that input from the specified set-coded 2-huge hypothesis. |
| E. Arithmetic calibration | Encode theories, proofs, the finite predicate, satisfaction for the required syntax and the two proof transformations. | State and prove the actual derivability claims in §1, including uniformity in proof codes. |

B–C and D can proceed independently after A. A Lean proof from an abstract interface leaves the construction of that interface open. Similarly, a theorem about natural numbers in Lean alone does not certify provability in PA. Keep a list of those gaps. For each completed result save the build command, pinned revisions and `#print axioms` output. Check for `sorry`, unproved imports and assumptions equivalent to the result.

## 3. Move both ends of the interval

### Can we lower the upper bound?

1. **Spend less closure.** Record exactly which sequences the extension step uses inside the target. Try the external last-point method of [the filter note][filters] §§4–5 under closure only for lengths below $\kappa_2$. The decisive test is whether the longer configuration needed for reflection can still be exhibited *inside* the target. An external extra row alone falls short.
2. **Aim for one huge cardinal.** Bypass Q. Build the clipped row directly at width just sufficient to read the interval. Try to extend consecutive triples while preserving the full-domain inequality for all required quadruples. Exhibit a way to recover nonconsecutive witnesses, or give the first overlap where clipping breaks transport. This asks whether the fourth critical point is a cost of the proof.
3. **Try ZFC directly.** Adapt the [one-level extension recurrence](drafts/G-highest-level.md) to F. Keep selected lifts that preserve the last live input and test whether a reserve of unused levels can be restored after each extension. The seven-versus-eight-label example in §5 warns that keeping every available row can destroy the next lift. A construction for every $k$ would force a re-audit of the lower argument.

### Can we raise the lower bound?

1. **Pay for a late block count.** The [restart argument](drafts/F-iterated-ineffability.md) §5 supplies a fresh finite length by spending one height. To reach $\omega^2$, the number of restarts must itself be allowed to arrive after choosing the original height. Exhibit the invariant that pays for this, or prove an obstruction to the current method.
2. **Ask for one coherent set.** Start with a single coloring of all finite subsets. Can the two copies preserve successive sections compatibly across arities? Try first to obtain an infinite set homogeneous separately at each arity, then a set of full cardinality for a Ramsey target. Specify the order type, coloring and ambient model at each step. Separate homogeneous sets for different arities do not suffice. Check especially how an infinite witness would get into the target model.
3. **Test the measure idea.** For a copied subset $X$ of the lower height $\kappa$, try deciding membership in a filter by $\kappa\in X'$. A fresh pairing may move the target cutoff. First test independence of the chosen copy and compatibility for a finite Boolean algebra. Next test coded sequences, completeness and normality. To claim measurability, produce the measure as a set in the model that needs it. A family of externally compatible finite decisions leaves this unresolved.

An eventual calibration would prove $\mathrm{PA}\vdash F\leftrightarrow R(U)$. Keep the two sides distinct. If $U$ is a consistent recursively axiomatized extension of PA and $\mathrm{PA}+F\vdash R(U)$, then $U$ cannot itself prove F. Otherwise it would prove its own consistency.

## 4. Find relatives of different strengths

Start with the [existing variants](drafts/huge-P-variants.md). The proposed reductions are $Q\Rightarrow C\Rightarrow F\Rightarrow G\Rightarrow P$ for the **unbounded** questions. C asks to continue a row and recover it exactly by cutting the continuation. G adds to P a possibly different row $u$ for each quadruple, with $\delta(u)=a$, $u(a)=b$ and $u(c)\le d$. Vary one feature at a time. Novelty and strictness are open.

| Experiment | Exact change | First test |
|---|---|---|
| Marked inputs | In F require the extra inequality only at marked inputs below $c$. | The thinning argument of §4 of the variants draft still gives G. Can thinning or transporting rows restore the gaps between marks? |
| Two applications | Keep P. For each $a<b<c<d$ require some $x:a\to b\to c$ satisfying $x^2(i)<d$ for every $i<b$, with $x^2$ denoting iteration on levels. | F gives this. The fresh edge proof also reads an intermediate mark $b<t<c$. Can we supply that input, or build arbitrarily large examples without it? |
| Continuation | In C compare the clipped continuation with the old row only on levels. Then require equality on labels as in C. | Does equality on labels help copy a newly supplied parameter? The 28-label example rules out one upgrade on the same table. Try changing the table. |
| Orbit length | For each **fixed** $r\ge3$, use comparison by $L_x^r$ and require every increasing $r$-tuple of marks to be the first $r$ levels of one row's orbit starting at its own level. | $r=3$ gives P and $r=4$ gives Q. Try clipping from $r+1$ to $r$, then test whether an extra visible application buys another coherent copy. Keep $r$ independent of $k$. |

For each new statement, repeat the [five project checks][guide] before a long proof. Search the [project map][map] and literature for the same operation, equivalent formulations and existing calibrations. Start with [Dougherty's critical sequences][D], [Van Name's generalized Laver algebras][VN] and Hu's calculus. Priority remains open. Test an elementary construction and look for LT in a single row, orbit, generator or quotient. Model reconstruction belongs in the proof. Drop any proposed finite witness that amounts to a growing fragment of a model, even as an intermediate design.

**What counts as separation?** Allow extra marks, thinning, quotients and entirely different tables. A failed upgrade on one example only refutes that upgrade. For a proposed strict implication $X\Rightarrow Y$ over PA, one route is a consistent recursively axiomatized extension $U$ of PA proving $Y$ while $\mathrm{PA}+X$ proves $\mathrm{Con}(U)$. Then $U$ cannot also prove $Y\to X$. State the precise consistency assumption and proof coding.

**Decision — continue with F.** Its finite statement remains short, and deleting the interval condition gives a concrete control. Audit the two-block restart before relying on the new lower bound. Simplify if a weaker rule gives the same mathematics. Redirect as a target if F is already known, provable in ZFC or implies LT.

[guide]: ../../../method/criteria.md
[map]: ../../program/questions-by-cardinal/README.md
[P]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[filters]: ../../delayed-deletion/upper-bound-attempts/DD-generated-filters.md
[Lean]: https://github.com/hzyhhzy/laver-table-results/tree/1b316bdb78084d207b8644cc2f6c3eb7457d8862/zermelo
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[B]: https://www.kurims.kyoto-u.ac.jp/EMIS/journals/Annals/148_3/friedman.pdf#page=34
[D]: https://arxiv.org/pdf/math/9205202
[VN]: https://arxiv.org/abs/1812.02761
