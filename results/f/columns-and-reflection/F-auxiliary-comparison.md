> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-auxiliary-comparison.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: open. Changes at import: 2 links remapped. Not peer reviewed.

# Auxiliary comparisons for full-domain triples

27 December 2026 · Research note

**Status.** The new observation is a sufficient closure property of a binary relation on cells. It isolates a rank problem in the finite comparison. I get the comparisons with a fixed amount of extra prefix available. I have no proof eliminating that cost. In particular this note does not claim a new unconditional lower bound for F.

Use the unchanged finite problem and two-pair interpretation of [B §§1–6][B]. A finite table has left identity and right zero $e$, left distributivity, and total preorder $L_x^3(y)=e$. F requires arbitrarily many ordinary marked levels with every marked triple $a<b<c$ realized by a row starting at $a$ and taking $a$ to $b$ and $b$ to $c$. Given a later mark $d$ one such row must send every level below $c$ strictly below $d$. For example, delete 1 from the classical table on residues modulo 32. The marks $0,1,2,4$ in valuation levels have triple rows $17,13,3,2$ in lexicographic order. The cell predicates below concern the proof only.

## 1. A fixed upper cell and the available comparison

Use $c,d$ for the first pair of cells, $A=V_\kappa$, $B=V_\lambda$, $C=V_\theta$ for the set ranks, and $j:B\to C$ for the cofinal map. The two fixed-formula comparisons in §2 of the companion uniform reflection note are called (4) here. They allow old parameters from $A$. In the auxiliary language a cell or label strictly below $c$ is also an old parameter. The second comparison additionally moves paired arguments from below $d$.

In [B §3][B] a position witness $Q:O\to T$ gives $I=Q\triangleright P$ and $IT_0=Q(PO)_0$. For every old coordinate $t$ with $(PO)_0\le t<T_0$,
$$
                    It< I T_0=Q(PO)_0\le Qt .
$$
The strict inequality uses visibility. Consequently the comparison does not directly identify a fixed further cell with cutoff at or above $(PO)_0$. Adding more pairs later leaves this inequality intact.

Fix a standard prefix length $K$ large enough for the following argument. Let $E_K(a,b)$ be the finite test asking for a column prefix $O$ and an action $P$ fixing below $p_a$, with $a<b$, $Pa=b$, $b$ the cell of the first six entries of $O$ with cutoff $O_0$, and both $O,PO$ leading to the present prefix by edges through position $K$. Take $a$ of endpoint type as well. Use the original admission and visibility requirements. A witness persists by action (transport $P$) and enlargement of the last coordinate. Use signs $K_{\rm neg}K_{\rm neg} E_K$ and $K_{\rm neg} E_K$, where $K_{\rm neg}$ is command rejection. These signs conflict, and so do both of their rejections, by the identity action. In the selection the positive sign admits an actual witness in joint realizations after deciding the inner denial. Equivalently, a finite closure with $E_K$ yields its denial by compression.

Write $H_K(a,b)$ for this selected relation restricted to cells whose interpreted lower universes are actual ZF set ranks in the ambient sense. Use fixed tests of rank hierarchies and satisfaction of all ZF codes. When needed include that the lower-universe representations are correct for old parameters and closed under ambient subsets of their members. These are fixed auxiliary formulas. Both original endpoints pass by the two-pair interpretation. Write $h(a)$ for such a height. In writing $H_K$ impose $h(a)<h(b)$ as well.

The following limited conclusion is useful. For any fixed finite list of ordinary auxiliary formulas, choosing $K$ large enough gives
$$
 H_K(a,b)\quad\Longrightarrow\quad
 \psi(a,\vec v)\ \longleftrightarrow\ \psi(b,\vec v)
                   \qquad(\vec v<a)
 \tag{1}
$$
for the listed formulas. Only the comparison argument of [L §6C][L] is needed. Compress the upper sign into the command excluding an opposite sign on a common upper approximation of the old tuple. At the advanced start, choose $r$ above all comparison ranks, with $r\le K$. The position-$r$ witness from $O$ fixes $a$ and all old cells. Transport the lower sign with $Q\triangleright P$ to $QPO$ and pass to $QT$. The transported command is contradicted by the fixed-cell lemma on the old tuple. Advancing preserves the two prefix edges by composition. A fixed $K$ requires only these bounded prefixes.

In particular choose the list to include the **one** formula for satisfaction of a supplied formula code on a finite assignment at the indicated set rank. The source assignment can be represented below $a$. Then
$$
                H_K(a,b)\ \Longrightarrow\ V_{h(a)}\prec V_{h(b)}
 \tag{2}
$$
for all internal codes. This uses set satisfaction and ordinary old parameters. It does not ask for (1) with an arbitrary formula containing $H_K$.

The original full-height seed gives (4) for any *fixed* formulas using the new signs. One uses the same signed calculus, with $E_K$ a test on cells independent of raw label equality. The ordinary record construction applies to these signs as to other complementary tests, with its prefix cost increased by a fixed amount. No test on earlier labels needs the meaning of a later record. Throughout, the use of this calculus is relative to the earlier finite interpretation.

## 2. Cofinal predecessor and cutoff lemmas

Write $H=H_K$. In particular $H(c,d)$. Comparing the existence of a predecessor below the moving cell, with height above a given $\xi<\kappa$, yields
$$
          \forall \xi<\kappa\ \exists x<c\
                   [\xi<h(x)<\kappa\ \land\ H(x,c)] .
 \tag{3}
$$
The witness on the upper side is $c$. For any such $x$, comparing an intermediate successor of $x$ below the moving cell, again using $c$ on the upper side, gives cofinally many $H(x,y)$ heights below $\kappa$. The same cofinality transfers to $\lambda$ by (4), then to $\theta$ by the cofinal map. For the last step, for arbitrarily large $\eta<\lambda$ transfer the statement “there exists a successor of $x$ of height $\eta$” to $j(\eta)$. The cell $x$ remains fixed. No bound cell is fixed on the upper side.

Let $\mathcal R$ be the ambient class of ordinals whose actual rank is available as a set and satisfies ZF on all codes. Use a fixed auxiliary formula. It includes every height under consideration and the inaccessible rank above $\theta$ provided by the second pair. Define
$$
 Z(x)\ \equiv\ \forall \rho\in\mathcal R\
                  \exists y\,[H(x,y)\land h(y)>\rho].
 \tag{4a}
$$
An ordinal uniquely defined by a fixed auxiliary formula with old parameters cannot equal $\theta$. Indeed its cofinality would be $\lambda$, contradicting the comparison of $\kappa,\lambda$ with the same definition, as in §3 of the uniform reflection note.

If (4a) fails at a predecessor $x$ from (3), the least $\rho\in\mathcal R$ bounding the successor heights is definable from $x$. It is at least $\theta$ by cofinality, hence strictly larger. Such a definable rank works as the set bound of §7.1 of the uniform reflection note. Even if it lies beyond the original $N$, conduct the bounded table recursion in this ZF rank, or in a larger available rank for the sets of tables, with the ambient operations on subsets. For precision if the chosen bound itself is the last available ZF rank, use bounded recursion in ambient Zermelo on the set of finite assignments, codes and truth values over that rank. Its finite partial tables and their whole $\omega$-sequence are subsets of fixed products built by Power Set. Unique recursion is obtained by joining the compatible finite solutions, using Separation. The old attainer sets and countable sequence of them are bounded in $A$ by the same rank-inaccessibility argument, since they are ambient subsets of sets already available in $N$. This use requires the expanded instances of (4) and comprehension.

For the remaining case define a relation on *heights*
$$
 L(\alpha,\beta)\ \equiv\
  \exists x,y\,[h(x)=\alpha\land h(y)=\beta\land Z(x)\land H(x,y)]
$$
and $X(\alpha)\equiv\exists x\,[h(x)=\alpha\land Z(x)]$, requiring valid rank heights. The trace of $X$ below $\kappa$ is unbounded by (3). If for some $\alpha<\kappa$ in $X$ its $L$-successors below $\kappa$ are bounded by $\gamma<\kappa$, there are no $L$-successors in $(\gamma,\lambda)$ by (4). There are none in $(\gamma,\theta)$ either. Transfer the absence in $(\gamma,\eta)$ to $(\gamma,j(\eta))$ for $\gamma<\eta<\lambda$. Yet there is an $L$-successor above $\gamma$ by (4a). The least such is an old-definable member of $\mathcal R$ at least $\theta$, giving the preceding cutoff alternative again. Using $L$ avoids assuming that every cell of small interpreted height is itself below $c$.

## 3. What would suffice, and the cost still missing

One additional comparison suffices,
$$
                 H(x,y)\ \Longrightarrow\ (Z(x)\to Z(y)).
 \tag{5}
$$
Indeed unless a definable upper bound was obtained, every $\alpha<\kappa$ in $X$ now has cofinally many $L$-successors $\beta<\kappa$ in $X$, with $V_\alpha\prec V_\beta$ by (2). The trace of $X$ and of $L$ below $\kappa$ are sets in $N$ by comprehension and subset agreement. Induct on formula codes *simultaneously* for all $\alpha$ in this trace to prove $V_\alpha\prec V_\kappa$. For an existential witness in $V_\kappa$, choose a successor $\beta$ high enough to contain it. The induction hypothesis at $\beta$ verifies the matrix there. Elementarity down to $\alpha$ gives the existential assertion there. A witness in $V_\alpha$ works upwards by induction at $\alpha$. This proves precisely the cofinal test in §7.2 of the uniform reflection note. The hypothetical gain is the full rank-map bound of §7, including its forcing dependencies.

The requirement (5) is substantive. Merely having cofinally many $\beta$ with $V_\alpha\prec V_\beta$ does not justify induction at those $\beta$. Also (1) does not supply (5). With the prefix test above, the formula defining $Z$ already inspects position $K$ and its signed commands need further positions. The position witness in (1) must reach above the ranks used in the comparison. For sufficiently large $K'$ this proves $H_{K'}(x,y)\Rightarrow (Z_K(x)\leftrightarrow Z_K(y))$. It leaves open whether every $X_K$ point has cofinally many such stronger successors. Descent by a fixed number of prefix positions per step would give finite degrees again and cannot be identified with induction over all internal formula codes.

## 4. Why the pure rank comparison cannot supply the missing closure

Here is a negative control for (5) on ordinals. Work externally with an inaccessible $\Lambda$ and put $W=V_\Lambda$. Take $H(\alpha,\beta)$ to mean $\alpha<\beta$, both ranks satisfy ZF, and $V_\alpha\prec V_\beta$. Interpret $Z$ by (4a) on heights. There are cofinally many $\alpha$ with $V_\alpha\prec W$ by closing under witness-rank bounds over the set $W$. Each such $\alpha$ satisfies $Z$, since the later elementary ranks are all $H$-successors.

Fix one such $\alpha$. Let $\beta$ be its **least** $H$-successor. Then $\beta$ has no $H$-successor at all. Otherwise $V_\beta\prec V_\gamma$ for some later ZF rank, and $V_\gamma$ sees the assertion that there is a ZF rank above $\alpha$ elementarily extending $V_\alpha$, with $\beta$ as witness. All tests on these set ranks are absolute. Reflecting the assertion with parameter $\alpha$ into $V_\beta$ contradicts minimality. Thus $H(\alpha,\beta)$ and $Z(\alpha)$ coexist with $\neg Z(\beta)$.

More generally, in this same example let $H$ be any pure class relation definable over $W$ with parameters $p$, implying strict elementary rank extension. Suppose $Z(\alpha)$ holds for some $\alpha$ with $p\in V_\alpha$. If all edges out of $Z$ preserved $Z$, then simultaneous induction as in §3 would yield $V_\xi\prec W$ for every $Z(\xi)$. But the least $H$-successor $\beta$ of $\alpha$ would now be elementary in $W$ and uniquely definable there from $\alpha,p\in V_\beta$. Elementarity puts the unique witness below $\beta$, a contradiction. This is an obstruction to replacing the label test by a pure definable relation in this setting. The argument makes no assertion that the label test has such a definition.

**Decision — continue.** The next target is (5) or a way of making the cofinal-successor test closed under its own successor relation. The cutoff alternative and the simultaneous induction identify where additional information is needed. The numerical obstruction in §1 rules out the direct identification of a later cutoff by the original two transports.

[B]: ../exact-structural-reflection/F-bounded-embedding.md
[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
