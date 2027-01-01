> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement-branches/hull.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# One small elementary submodel suffices

Assume $r<a$ are inaccessible and $r$ is supercompact up to $a$. Use $W(r,a)$ from [the exactness theorem](exactness.md). We can dispense with both a varying input predicate and any higher target height. Only one submodel is needed. Moreover one can prescribe a single structure in which to look for it.

## 1. The test

Choose **any** $T\prec H_{a^+}$ of size $a$ containing $a$ and every smaller ordinal. It is transitive. For each nonempty $u\in T$ take a surjection $a\to u$ in $T$ by elementarity. All its arguments are in $T$, so $u\subseteq T$. In particular $V_a\subseteq T$ by the hierarchy and inaccessibility.

**Theorem.** $W(r,a)$ is equivalent to the existence of one $Z$ with
$$
\begin{gathered}
 Z\prec T,\qquad |Z|=r,\qquad r,a\in Z,\\
 Z\cap r\text{ an ordinal},\qquad \operatorname{otp}(Z\cap a)=r,\\
 K=\operatorname{Coll}(Z)\prec_{\Sigma_1} H_{r^+}.
\end{gathered}                                                     \tag{1}
$$
Here $\operatorname{Coll}$ is the transitive Mostowski collapse. No parameter in $T$ needs to be hit beyond the two cardinals. In the forward direction one may include any fixed finite tuple from $T$ and require closure under arbitrary externally prescribed countably many finitary operations on $T$.

**Forward proof.** Use a bijection $c:a\to T$ as in [exactness §3](exactness.md). For $z\in\mathcal P_r(a)$ require $T_z=c\,''z\prec T$, the named constants and closures, $T_z\cap a=z$, $T_z\cap r$ an ordinal below $r$, and
$$
                  K_z=\operatorname{Coll}(T_z)\prec_{\Sigma_1}V.
$$
Every one of these conditions holds at $i\,''a$ in the ultrapower by a normal fine supercompactness measure. For the last one the collapse is $T$ itself, since $i\,''T$ is isomorphic to $T$ and $T$ is transitive. We have $T\prec H_{a^+}\prec_{\Sigma_1}V$. In the transitive ultrapower, the same $T$ is therefore $\Sigma_1$-elementary in the universe of that model. This uses downward absoluteness for $\Pi_1$ and upward absoluteness for $\Sigma_1$. Closure under the chosen operations holds at the seed since each image operation on image arguments has an image value.

At a reflecting $x$ put $Z=c\,''x$. Exactly as in [exactness §4](exactness.md), the elementary submodels $T_z$ for closed witnesses cover every finite tuple of $Z$, giving elementarity, the intersections and the requested closures. For clarity, if the collapse $K$ thinks a $\Pi_1$ statement true about any of its parameters but an external witness refutes it, take a Skolem hull $Y$ with $Y\cap x=z$ for one such $z$, naming the parameters, witness, $Z$, and collapse map. Collapsing $Y$ takes $K$ to $K_z$ and preserves the refutation. This contradicts $K_z\prec_{\Sigma_1}V$. Thus $K\prec_{\Sigma_1}V$. Its size and transitivity give $K\subseteq H_{r^+}$, so (1) follows.

**Reverse proof.** Write $j:K\to H_{a^+}$ for inverse collapse followed by inclusion. It is elementary, $j(q)=r$ for $q=Z\cap r$, it fixes every ordinal below $q$, and $j(r)=a$. We have $q<r$ since $r\in Z\cap a$ and $\operatorname{otp}(Z\cap a)=r$.

Suppose $W(r,a)$ fails. The structure $H_{a^+}$ computes this statement correctly. Although the collection of *all* candidate predicates need not be an element, each individual predicate, point, test and witness belongs to it. Write the formula using quantification over individual sets and functions. In particular there is no need to form the power set of $a$ as one object.

Consequently $K$ believes $W(q,r)$ fails. Take a witness $\bar B\in K$. It is genuinely weakly stationary since the existence of an excluding test is $\Sigma_1$ and $K\prec_{\Sigma_1}H_{r^+}$. As in [exactness §2](exactness.md), $j\,''r$ now weakly reflects $j(\bar B)$, contradicting elementarity into $H_{a^+}$. This is why no prior choice of a bad predicate needs to be put in $Z$. $\square$

## 2. A target supplied by the fixed map

Use the fixed map of [agreement][A] and its transitive seed ultrapower $N$ with factor $\ell:N\to Y$. Then
$$
                      T=H_{a^+}^{N}\prec H_{a^+}
$$
works as the prescribed structure in §1. In fact [partial inverses §6][P] gives $\ell(a)=a$ and pointwise fixation of $V_a$ and of all subsets of $a$ belonging to $N$. Every member of $H_{a^+}^{N}$ can be coded in $N$ by a well-founded extensional membership relation on a subset of $a$ with a distinguished index. Such a relation is fixed by $\ell$ by testing its pairs, and the collapse value is absolute. Thus $\ell$ fixes $T$ pointwise, whereas $\ell(T)=H_{a^+}^Y=H_{a^+}$ since $V_b\subseteq Y$. This proves elementarity. Counting the representatives in $X$ bounds the external size of $T$ by $a$ and $a\subseteq T$ gives equality.

This criterion does not require the partial inverse from [P]. In particular it asks for no agreement on the truth values of external seed queries on a selected substructure.

## 3. What can already be attained without $W$

For every $T$ in §1 all conditions in (1) except the $\Sigma_1$ condition can be imposed simultaneously, even with the extra constants and operations. This uses just measurability of $a$ and regularity of $r$.

Choose $H_\theta$ for a sufficiently large regular $\theta$, with $T$, the operations, $r,a$ and a normal measure $\mu$ on $a$ named, with Skolem functions definable using a well-order predicate. Use elementary submodels in that expansion. A term on $a$ with ordinal outputs restricted to $a$ defines a function in $H_\theta$ by the size bound, and that function is definable in the expansion from the old parameters. Start with a submodel of size $<r$ whose intersection with $r$ is an initial segment, including the requested constants. Take a countable union of Skolem hulls adding all predecessors of the current intersection with $r$ at each step. Iterate $r$ steps by unions at limits and at successors adjoin an ordinal below $a$ above the old intersection with $a$ and in every measure-one set in the current model. Take the Skolem hull. As in [closure §2][C], this end-extends the intersection with $a$. For any term taking a value below a positive old $\beta<a$, totalize it into $\beta$ with default zero. Its unique almost constant value and the corresponding fiber are in the old model, so the new ordinal gives that old value.

No new ordinals below $r$ appear. The final intersection with $a$ has order type $r$ since there are $r$ distinct new ordinals and each proper initial segment has size $<r$. Intersecting the final model with $T$ gives the required $Z$ by the elementary submodel criterion. Its size is $r$ because $a\subseteq T$.

This particular construction has a defect. Let $\langle\xi_\alpha:\alpha<r\rangle$ be its sequence of new ordinals. Every element of the final model is obtained from the initial model and **finitely many** $\xi_\alpha$ by Skolem terms. If $u\in Z$ is a subset of $a$ of size $<r$, all its members appear already in the hull of those same finitely many generators with the initial model. Indeed this smaller hull is elementary and its intersection with $r$ is still the same initial segment. Enumerate $u$ inside it. Moreover no generator outside the finite support can be in that hull. To see this, note that whenever a term at a newly chosen generator $\xi$ gives an ordinal below $\xi$, it gives an old ordinal. Indeed if the regressive part of the term is measure zero, its complement is an old large set, impossible at $\xi$. Otherwise normality gives a unique almost constant value there, and this ordinal and its fiber are in the old model. For an omitted $\xi_\alpha$, start just before its addition, skip it, and adjoin only the finitely many later generators in the support. The smaller hull at each such step is contained in the original model just before that step, so the same normality argument applies. Each new generator exceeds $\xi_\alpha$, hence cannot introduce it as a value of a term. This proves the assertion.

If the collapse $K$ satisfied the last clause of (1), it would contain $V_r$. Indeed $K$ has its own $V_r$ by elementarity. Its internal $V_r$ is closed under actual subsets of members by $\Sigma_1$-correctness, as in [exactness §4](exactness.md). In particular the countable set of collapse images of $\xi_n$ for $n<\omega$ belongs to $K$, being bounded in $r$. Its image under inverse collapse is exactly $\{\xi_n:n<\omega\}$ by a countable enumeration in $K$. This contradicts finite support. Even the requirement $V_r\subseteq K$ alone defeats this construction.

More generally if $K$ contains $V_r$ then
$$
                   [Z\cap a]^{<q}\subseteq Z,\qquad q=Z\cap r .
$$
Pull such a set back to $r$, use regularity and $V_r\subseteq K$, then use its enumeration of length $<q$ to get pointwise transport. The elementary submodels of §3 lack this already for countable sets. The old elementary ranges in [fixed §2][F] have full rank collapse on the open rank but we do not know how to make them the ordinal intersections of elementary submodels as in (1) for the structure in §2.

[A]: ../bounded-reflection/agreement.md
[P]: ../bounded-reflection/inverses.md
[C]: ../selector-lists/closure.md
[F]: ../agreement/fixed.md
