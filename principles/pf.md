# PF: Partial Functions

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry PF and the write-ups in `results/f/partial-functions/`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2027-01-01: 2 corrections.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen.

In short: PF restates [F](f.md) with a finite list of partial functions on the numbers below N. It needs no preorder and no separate identity element.

## Finite statement

Quoted from [F via partial functions](../results/f/partial-functions/README.md#the-question):

> Identify a natural number $m$ with $\{0,\ldots,m-1\}$. Consider a finite list of partial functions $f_i:N\rightharpoonup N$ indexed by $i\lt N$, each having an initial segment as domain (possibly empty or all of $N$). Require
>
> $$
> \boxed{f_i\circ f_j=f_{f_i(j)}\circ f_i}
> \qquad (i,j\lt N),
> \tag{1}
> $$
>
> where an undefined subscript denotes the identity on $N$.
>
> **Can we mark arbitrarily many indices $a$ with $f_a:a\to a$ so that whenever $a\lt b\lt c\lt d$ are marked, there exists $a\lt i\lt b$ satisfying**
>
> $$
> \boxed{f_i:c\to d,\qquad f_i(a)=b,\qquad f_i(b)=c}\,?
> \tag{2}
> $$
>
> Here $f_i:c\to d$ means that its domain is **exactly** $c$ and every value is below $d$. Equality in (1) includes equality of domains. In particular, when $f_i(j)$ is undefined, (1) says $f_i\circ f_j=f_i$. The maps may repeat values and need not preserve order.

The principle PF says that this is possible for every number n of marked indices.

**Example.** The source gives [a list of eight functions](../results/f/partial-functions/README.md#an-eight-row-example) with the marks 0, 4, 6, 7 and the witness i = 3.

## Definitions

- A **partial function** on {0,…,N−1} may be undefined at some inputs. Its **domain** is the set of inputs where it is defined. An **initial segment** is a set {0,…,m−1}.
- f ∘ g means: first apply g, then f. It is defined where both steps are.
- [**PA**](../definitions/peano-arithmetic.md) is Peano arithmetic, the usual first-order theory of the natural numbers. [**ZF**](../definitions/zf-and-zfc.md) is Zermelo-Fraenkel set theory, and **ZFC** is ZF with the Axiom of Choice.
- **R(T)**, uniform arithmetic Σ⁰₁ reflection for T, is one arithmetic sentence. It says that every Σ⁰₁ sentence proved by T is true. A Σ⁰₁ sentence says that some number passes a mechanical test. R(T) implies Con(T). Some sources write 1-Con(T) for it.
- **Π⁰₂** is the form "for every number there is a number passing a mechanical test".
- An **elementary embedding** j preserves the truth of every first-order formula. Its **critical point** κ is the first ordinal it moves. Write κ₁ = j(κ) and κ₂ = j(j(κ)).
- κ is [**huge**](../definitions/huge.md) if it is the critical point of some j from the universe V into a transitive class M that contains every κ₁-long sequence of its elements. It is [**2-huge**](../definitions/n-huge.md) if this holds with κ₂ in place of κ₁, and [**almost huge**](../definitions/almost-huge.md) or [**almost 2-huge**](../definitions/almost-2-huge.md) if it holds only for all lengths strictly below κ₁ or κ₂. See [Karagila, Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).

## Equivalent description

PF is itself an equivalent description of [F](f.md). PA proves, uniformly in k, that F(k) implies PF(k), and that PF(k+1) implies F(k). See [the equivalence](../results/f/partial-functions/README.md#the-equivalence). A later note simplifies PF to a question about [lengths of words](../results/f/words-and-cuts/README.md). Its equivalence with F is checked by a second reader (two reports, both by Claude, claude-opus-5-6, [summary](../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md)).

## Origin

Kind of origin: **a reformulation of an earlier principle.** PF comes from F. Each label of an F table becomes its row, and outputs equal to e are erased. The composition law reflects how applying one elementary embedding to another interacts with composition ([scope and context](../results/f/partial-functions/README.md#scope-and-context)).

## Status and bounds

| bound | kind | status | source |
|---|---|---|---|
| PF is equivalent to F over PA | paper proof | checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-pf-equivalence-alone-summary.md). Before that, as reported by the source, by AI agents | [proof](../results/f/partial-functions/README.md), [review](../results/f/partial-functions/REVIEW.md) |
| ZFC + one almost 2-huge cardinal proves PF | paper proof, through F | draft for PF. For F itself the bound is checked by a second reader ([summary](../reviews/2026-12-31-claude-f-upper-almost-2-huge-summary.md)) | [upper argument for F](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md) |
| PA + PF proves R(ZFC + an almost huge cardinal) | paper proof, through F | draft, with the dependencies of F | [almost huge](../results/f/exact-structural-reflection/F-almost-huge.md) |
| Lean | none | none for the equivalence | |

**Who the second readers were.** The review names three AI subagents. Two of them read the full draft and passed it. The source does not say which models they were. They did not check the bounds for F.

**Later readings here.** Two reports by Claude (claude-opus-5-6) read the equivalence of F and PF on its own. Both say "holds as written", with two minor points of wording ([summary](../reviews/2026-12-31-claude-pf-equivalence-alone-summary.md)). They confirm the status here. They do not cover the bounds.

Two earlier reports by Claude (claude-opus-5-6) also read the equivalence of F and PF, together with that of F and [FC](fc.md). They found nothing against the part on PF. Their common verdict, "holds with repairs named", is due to FC, so the [summary](../reviews/2026-12-31-claude-f-expression-and-partial-forms-summary.md) does not count them as a confirmation.

**Other bounds.** The table gives the two bounds that the atlas plots. The equivalence carries over every other bound of F as well. They are on the [page for F](f.md#status-and-bounds), with their status.

PF itself is **open**, like F. Whether one huge cardinal suffices is open as well.

## Variants

- [FC](fc.md), a form with colored expressions.
- [Words and cuts](../results/f/words-and-cuts/README.md) drops the special row for each mark and the prescribed position of the witness.
- Without the composition law the question has elementary examples of every size ([scope and context](../results/f/partial-functions/README.md#scope-and-context)).

## Known problems, refutations, retractions

- The review lists seven ways in which the proof could have failed, and how each is met. The first argument for the reverse direction was replaced by a simpler one.
- The finite checks cover small lists only. They do not settle the principle.
- No refutation or retraction was found.

## Corrections by the second reader

- Status and bounds: the review reports in this repository on the two claims in the table were not mentioned. One raised the upper bound for F. The other read the equivalence with PF and left its status as it was. Both added. No status of PF is raised.
- Status and bounds: the page did not say that F has further bounds, which PF inherits. Added, with a link.
