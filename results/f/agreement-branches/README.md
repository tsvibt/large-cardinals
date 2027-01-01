> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement-branches/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# Exactness and partial lifts for Full-Domain Triples

29 December 2026 · [Previous agreement results](../agreement/README.md) · [Original inclusion](../bounded-reflection/agreement.md) · [Definition of F and status of the interpretation](../normality/README.md)

**Open.** Neither the full inclusion nor $\mathrm{PA}+F\vdash R(\mathrm{ZFC}+\mathrm{huge})$ is proved. These are paper arguments in ZFC under the stated hypotheses. Their use for F is conditional on the previous proposed interpretation. There is no Lean verification here.

## 1. The new reduction

Work at a pair $r<a$ of inaccessible cardinals with $r$ supercompact up to $a$. This holds at the critical point and first image of the fixed covering map of the previous notes when $a$ is supercompact. Write $W(r,a)$ for weak reflection of every weakly stationary subset of $\mathcal P_r(a)$ to a set of order type $r$. Weak stationarity means meeting every closure test given by a single-valued function on finite subsets.

For the lower choices with full default in the [original inclusion](../bounded-reflection/agreement.md), finding just one $x$ in the old coding set with
$$
                 \forall y\in C_{q_x}\qquad e_x\,''y\in h(\vec C)(r)
$$
is equivalent to $W(r,a)$. Here $e_x:r\to x$ is increasing and $q_x=x\cap r$. The new results give three other equivalent tests.

* [Exactness](exactness.md) identifies $W(r,a)$ with weak parametric $1$-exactness of $r$ for $a$ in the corrected sense of Bagaria and Lücke. The proof works at the given pair.
* [One submodel](hull.md) asks for a single $Z\prec H_{a^+}$ of size $r$, containing $r,a$ as elements, with $Z\cap r$ an ordinal, $\operatorname{otp}(Z\cap a)=r$, and transitive collapse $\Sigma_1$-elementary in $H_{r^+}$. One may require $Z$ to lie as a submodel inside a prescribed transitive elementary submodel of size $a$ containing $a$. The seed ultrapower supplies such a prescribed structure. A construction by normal-measure generators meets the ordinal conditions but fails even to put all of $V_r$ in the collapse.
* [Partial lifts](lifts.md) asks for each parameter $p\in H_{a^+}$ to find one elementary $g:V_r\to V_a$ with $g(\operatorname{crit}(g))=r$. At stationarily many lengths $\delta<r$ its restriction to $V_\delta$ must extend to an elementary map from a $\Sigma_1$-correct collapse into $H_{a^+}$ sending $\delta$ to $a$ and hitting $p$. The extensions need not agree outside their open ranks.

[Comparison](comparison.md) connects the fixed pair to unrestricted parameter-free $\Pi_1$-ESR assuming no huge cardinal with target below $r$. For the maps with higher truth, $W(r,a)$ is equivalent to $W(a,b)$ whenever the map sends $r$ to $a$ and $a$ to $b$.

## 2. How much of the last test follows from the maps?

Start with [partial lifts §§2–5](lifts.md). For each old parameter the fixed seed gives many such $g$ with good lengths large for **every** normal measure on $r$. Under failure of $W$, each of the resulting partial lifts hits an actual counterexample. One can even keep a counterexample in common along nested systems of arbitrarily large order type below $r$.

What remains is to keep a **single** counterexample in the ranges at stationarily many lengths in $r$, allowing different lifts. Every such length makes the counterexample reflect on $g\,''\delta$. Every local test on $g\,''r$ restricts to a test there on a club of lengths. This would prove the inclusion by contradiction. Failure forces all choices of counterexamples to escape any prescribed list of length $r$ up to the current index on a club. Section 5 gives the corresponding distinction in a normal ultrapower between an internal counterexample and the image of a ground counterexample.

A next question is whether one can use the extra parameters available in the seed ultrapower to choose the partial lifts. In particular the seed ultrapower's $H_{a^+}$ is elementary in the ambient $H_{a^+}$ and must therefore contain a counterexample under failure. The proof in §2 uses definability over the designated higher rank with old parameters to transfer one set of good points. It does not provide that transfer with an arbitrary member of the seed ultrapower as parameter.

## 3. What the agreement trees give

* [Branchless subtrees](branchless.md) rules out a branch argument from the coherent measures and large sets of successors alone. Even inside the actual agreement trees, a subtree can retain these properties and have no cofinal branch. The full agreement tree might still have one.
* [Disjoint intervals](intervals.md) constructs a single increasing enumeration combining exact comparisons on many disjoint intervals over a common bounded initial segment, including a normal-measure-large sublist of tests. The guaranteed domains of comparison themselves form a weakly nonstationary family.
* [Width](width.md) increases the possible number of tests per point in the argument that chooses the covering map after seeing the tests. The improvement depends on cardinal characteristics at $r$ and need not be strict.

Finally $W$ is equivalent here to handling any [list of $a$ selectors](../selector-lists/reflection.md) by one fine $r$-complete ultrafilter allowed to vary with the list. Handling all $2^a$ selectors together at this pair would give hugeness and remains a separate step.
