> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/crossings/products.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Local rank maps survive every product

28 December 2026 · Paper argument · [Tree rules][V] · [Single maps][S]

## 1. Statement

At width $s$ use the raw-tree algebra $\mathcal L_s$ of [V §4][V]. Its labels act on ordinals by increasing enumeration of a mask, with marker $s$ at saturation. Write $\ell(x)$ for the order type of the mask. The identity $e$ has length $s$.

Say a label $x$ is **locally elementary** if for every $w<\ell(x)$ there exists an elementary map
$$
                    E_w:V_w\longrightarrow V_{x(w)}
          \quad\text{with}\quad E_w(i)=x(i)\quad(i<w).                 \tag{1}
$$
Use set satisfaction throughout. For $w=0$ take the condition to be vacuous. There is no coherence requirement on these maps. In fact one may impose a single function on $V_{\ell(x)}$ whose restrictions to $V_w$ for $0<w<\ell(x)$ work in (1). The proof below works in either version.

**Theorem.** Form a subalgebra by closing the following labels at a common width under products.

* The identity and any cuts.
* Any legal rank-map generators as in [V §4][V]. At their natural width $m=u(l)$ they have mask $u\,''l$ and rule $y\mapsto u(y)$ on $\mathcal L_l$, for an elementary $u:V_r\to V_t$ between full ZFC ranks, with $l<r$.

Arbitrary restrictions and raw paddings to the common width are allowed before taking products. Then **every member** of the subalgebra is locally elementary. One can even interleave products, restrictions and paddings at varying widths. No size estimate or fixed bound on the depth of the terms is required.

The common width need not be below an ambient rank of any of the maps. The algebra used to generate the terms need not contain cuts at any prescribed points. In particular, one cannot evade (1) merely by forgetting auxiliary marked levels and then taking a smaller generated algebra.

## 2. Proof

For each width $s$ define decreasing subsets $P_n^s\subseteq\mathcal L_s$ by recursion on $n$. Let $P_0^s$ be the locally elementary labels and set
$$
 P_{n+1}^s=\{x\in P_n^s:\forall y\in P_n^s\ (x*y\in P_n^s)\}.
$$
At each width this sequence is uniformly definable. Its entire sequence is absolute to any full ZFC rank containing $s$. Indeed such a rank computes the raw-tree algebra and products correctly by [V §4][V], and it contains all functions between the ranks in (1) and computes their set satisfaction correctly. The optional common function can be taken with range contained in $V_s$, so its existence test is equally absolute. Induction in $n$ gives the assertion for the sequence.

We verify simultaneously for each $n$ the following three facts.

1. $e\in P_n^s$ for every $s$.
2. Restriction $R_v$ for $v\le s$ sends $P_n^s$ into $P_n^v$.
3. Raw padding from $v$ to $s$ sends $P_n^v$ into $P_n^s$.

At zero the identity has identity witnesses. Restricting a mask either yields an identity or just shortens the list of tests (1), keeping the surviving values. Padding a proper label leaves its ordinary inputs and their outputs unchanged. This proves the base case, also in the common-function version by restricting the domain of the witness.

Assume the three facts at $n$. The identity case at $n+1$ follows from $e*y=y$. If $x\in P_{n+1}^s$ and $y\in P_n^v$, pad $y$ to $\widehat y\in P_n^s$. Then
$$
                   (R_v x)*y=R_v(x*\widehat y)\in P_n^v.
$$
Together with $R_vx\in P_n^v$ this proves restriction at $n+1$. Conversely, suppose $x\in P_{n+1}^v$ is proper and $y\in P_n^s$. The whole product at the larger width is
$$
                    \widehat x*y=\widehat{\,x*(R_v y)\,}.             \tag{2}
$$
This uses the raw rule on a domain of width $\ell(x)<v$. The input there is $R_{\ell(x)}y=R_{\ell(x)}R_vy$, and the returned child is unchanged as a raw tree. Equation (2) includes an identity child. By the induction hypothesis $R_v y\in P_n^v$, whence the right side is in $P_n^s$. As $\widehat x\in P_n^s$ as well, this proves padding at $n+1$. The identity root was handled separately.

Now take a rank-map generator $x$ at natural width $m=u(l)$. It belongs to $P_0^m$, since $u|V_w:V_w\to V_{u(w)}$ is elementary by relativization for every $0<w<l$. These restrictions all come from $u|V_l$. If $x\in P_n^m$ and $y\in P_n^m$, then
$$
                     x*y=u(R_l y)\in P_n^m .                          \tag{3}
$$
Indeed $R_l y\in P_n^l$ by restriction. Its membership is true inside $V_r$, and transfers under $u$ to the assertion in $V_t$ at width $m$, absolute to the ambient universe. This uses only the smaller input width $l$ on the source side and $u(l)$ on the target side. It proves $x\in P_{n+1}^m$ by induction. A cut at $v<s$ is locally elementary by identity maps on the surviving tests, and its product with $y$ is the padding of $R_vy$. The same induction gives all the cut memberships.

Finally put $P_\infty^s=\bigcap_{n<\omega} P_n^s$. This class of labels at width $s$ is closed under products, since for each $n$ the left factor lies in $P_{n+1}^s$ and the right factor in $P_n^s$. The three facts give restriction and padding closure. All the stated generators belong to $P_\infty$ at their own widths, proving the theorem. $\square$

## 3. Extra rank over ordinary points

In the theorem one can require, for every $w<\ell(x)$,
$$
               E_w^+:V_{w+\omega}\longrightarrow V_{x(w)+\omega},
     \qquad E_w^+(i)=x(i)\quad(i\le w)                                \tag{4}
$$
with elementarity. Indeed, replace $P_0$ throughout the proof by this stronger test. The identity witnesses all its instances for the identity label and surviving instances for any cut. Restriction and padding work as before. Every full ZFC rank containing $s$ contains $s+\omega$ and, by fullness and closure under finite increments, all maps and satisfaction relations needed for heights at most $s+\omega$, so absoluteness still holds. On the rank-map generators (4) is witnessed by $u|V_{w+\omega}$, since $w+\omega$ belongs to the source and $u(w+\omega)=u(w)+\omega$. If desired require all witnesses to be restrictions of one function on $V_{\sup_{w<\ell(x)}(w+\omega)}$ with values in $V_{s+\omega}$. This remains absolute and transfer works without change.

**Thus every trajectory $p\mapsto t\mapsto b$ starting at the first move $p$ of such a label and having $b$ ordinary consists entirely of inaccessible cardinals.** Indeed $E_t^+$ has critical point $p$. This point is a limit ordinal above $\omega$ since finite ordinals, $\omega$ and successors of fixed ordinals are fixed whenever present. The map fixes $V_p$ pointwise by induction on rank. If there were a cofinal function from some $V_\alpha$ for $\alpha<p$ into $p$, it would belong to the source. Its image would have the same domain and values but be cofinal in $t>p$, impossible. By Choice this gives regularity and the strong limit property, since otherwise a smaller ordinal or power set of a smaller ordinal could map cofinally into $p$. Both ranks compute inaccessibility correctly up to and including $t$ in the source and $b$ in the target, since they contain all sets and functions for the tests there. Transfer first at $p$ and then at $t$ proves the assertion.

## 4. Consequence for interval tests

Suppose $x$ is a row in such an algebra with first move $p$ and $x(p)=t$, $x(t)=b$. Suppose $b$ is ordinary, so all three points are inaccessible by §3. Take an ordinary realized level $p<q<t$ with $V_q\models\mathrm{ZFC}$. If the row takes every realized input below $b$ to an ordinary output, then
$$
      t<x(q)<b,\qquad x^2(q)\text{ is ordinary},\qquad
      V_{x(q)}\models\mathrm{ZFC}.
$$
The first two facts use strict increase, realization of $x(q)$ by a product, and the interval test. The last uses $E_t$ and transfer of the statement that $V_q$ satisfies ZFC.

Under these inaccessible hypotheses, applying (1) at $w=x(q)$ gives a full elementary map
$$
              E_{x(q)}:V_{x(q)}\longrightarrow V_{x^2(q)}
$$
of critical point $p$ and images $p\mapsto t\mapsto b$. In particular both heights are ZFC heights, the latter by elementarity. Every $i<q$ has $E_{x(q)}(i)<x(q)$. This holds even when the row $x$ was a complicated product and the original rank-map generators were subsequently discarded. It uses no realization of the ordinals $i<q$ in the algebra.

[V]: ../../variable-prefixes/README.md
[S]: ../../variable-prefixes/single-maps.md
