> **Provenance.** Imported 2026-12-31. Source: branch cardinals/deletion-supercompact, commit 4cc61ff2e11b, path jobs/2026-12-31-deletion-supercompact/choice.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Restoring Choice and retaining the longer rank embeddings

31 December 2026 · Paper argument for review

This is the set-theoretic last step. It assumes the SVC conclusion from the endpoint argument, together with the older [rank-embedding scheme][H]. In isolation it is conditional on those inputs. The new feature here is that a **single** collapse preserves the genuine supercompacts and the scheme with unbounded critical images. The latter yields simultaneous supercompactness and superstrongness at a fixed high degree, with unboundedly many targets.

## 1. Inputs and output

In ZF write W as in [H, §1][H]. For every $\eta<\delta<\gamma$ and $a\in V_\gamma$, require a small elementary embedding
$$
 h:V_{\bar\gamma+1}\longrightarrow V_{\gamma+1},
 \qquad \eta<\operatorname{crit}(h),\qquad
 h(\operatorname{crit}(h))=\delta,\qquad
 \bar\gamma<\delta,\qquad a\in\operatorname{ran}(h).
$$
Require also that $\delta$ is an uncountable cardinal. We use the following hypotheses.

* There is a nonempty set $X$ such that each nonempty $V_\xi$ is the surjective image of $\zeta\times X$ for some ordinal $\zeta$. In the application $X=V_\nu$. A well-orderable family of functions into $V_\xi$ with domains contained in $X$ and whose ranges cover $V_\xi$ suffices, by filling unused positions with one fixed value.
* There are $d$ cardinals satisfying W above $\operatorname{rank}(X)+\omega$, for any fixed finite $d$ under consideration.
* The rank scheme of [H, §1][H] is available, including arbitrarily high finite correctness levels, arbitrarily many additional local W cardinals and any required finite fragment of ZF in the source and target. For this argument the club in the ground instance can always be a tail.

Then the forcing in §2 gives **ZFC with the same $d$ supercompact cardinals** and the following scheme, all at once. For every definable class club $C$, with arbitrary set parameter $z$, and fixed $r\ge1$ and $k\ge0$, there are inaccessible cardinals $\kappa<\sigma$ with $z\in V_\kappa$, $\kappa\in C$, satisfying these properties.

1. $V_\sigma$ satisfies ZFC with $\kappa$ supercompact and at least $k$ further supercompact cardinals above $\kappa$.
2. For unboundedly many $\mu\in C$ there is an elementary $j:V_{\sigma+\omega}\to V_{\sigma'+\omega}$ with critical point $\kappa$, $j(\kappa)=\mu>\sigma$, $j(\sigma)=\sigma'$, and $\sigma'$ inaccessible. Both $\kappa$ and $\mu$ are $\Sigma_r$-correct in the universe. The map also preserves ambient $\Sigma_r$ truth on all its arguments.
3. For each such target there is an extender embedding $i:V\to M$ with
$$
 \operatorname{crit}(i)=\kappa,\qquad i(\kappa)=\mu,\qquad
 {}^\sigma M\subseteq M,\qquad V_{i(\sigma)}\subseteq M .
$$
Moreover $i$ agrees with $j$ on $V_\sigma$ and on $\sigma$. Thus $\kappa$ is jointly $\sigma$-supercompact and $\sigma$-superstrong with unboundedly many $\Sigma_r$-correct targets. As usual the first-order assertion uses set extenders. One can take the set-embedding formulation in part 2 as the axiom and part 3 as its consequence.

In particular one gets a proper class of superstrong cardinals, the scheme that Ord is Woodin, and the essentially subtle scheme in the same model as the named supercompacts. The named supercompacts can all be below $\kappa$ by putting their list into the club parameter. The unbounded quantity in part 2 is the **image**. No unboundedness of the source lengths at a fixed $\kappa$ is proved.

## 2. The collapse

Use the finite partial functions from $\omega$ to $X$, ordered by extension, as $P$. For each $x\in X$ the conditions hitting $x$ are dense. The generic function thus enumerates $X$. Each old $V_\xi$ becomes well-orderable by a surjection from $\zeta\times\omega$ and first preimages. For any name, the possible names of members of its value lie in one old rank, so their valuations can likewise be well-ordered. This proves Choice without selecting a sequence of old surjections.

We record three standard checks because the ground need not have Choice.

* If $\delta$ satisfies W, no $V_\alpha$ with $\alpha<\delta$ maps cofinally to $\delta$. Put a proposed map in the range of a small embedding with critical point above $\alpha$, allowing ample height. Every input is fixed, so every output lies below the critical point. The same conclusion holds for any domain of rank below $\delta$. It implies that $V_\delta$ satisfies ZF. For Replacement, ranks of the values of a definable function on a member of $V_\delta$ are bounded below $\delta$, using the external satisfaction predicate. This argument and the others involving actual rank models may equivalently be used for just the necessary finite fragments.
* For such a $\delta$ above $\operatorname{rank}(P)+\omega$, the extension rank $V_\delta^{V[G]}$ equals $V_\delta^V[G]$. Use the name hierarchy $D_0=\varnothing$, $D_{\beta+1}=\mathcal P(D_\beta\times P)$ and unions at limits, writing names with the subname first. The valuations of $D_\beta$ exhaust the extension rank $V_\beta$. At successors represent a subset by all pairs whose condition forces membership in a given name. This requires no choice of names. These stages through every $\beta<\delta$ have rank below $\delta$ by regularity and the recursion. Conversely valuations of names of rank below $\delta$ stay in that rank segment. There is still no cofinal map from any lower $V_\beta$ to $\delta$. Given a name forced below $p$ to be such a map, collect all values decided by $q\le p$ at names from $D_\beta$, using zero when undecided. This would be a cofinal ground map on a low-rank domain. With Choice in the extension, $\delta$ is therefore inaccessible. A failure of strong limit would give a surjection from a lower power set onto $\delta$.
* W at a named $\delta$ survives the forcing. This is the small-forcing proof of [H, §6][H]. For a desired height and parameter choose a name and take a sufficiently high W witness with the height, name and relevant bounded name and satisfaction tables in the range. Require the critical point to exceed the rank of $P$ and the prescribed lower bound. The embedding fixes all conditions and lifts by evaluating image names with the very same $G$. The tables for forcing satisfaction over a set rank are absolute at both ends by the recursion on names and formulas, with quantifiers restricted to the indicated name sets. Include the recursions at the high end, so that the full lower rank has the corresponding recursions too. Thus the lift on the requested ranks is elementary. The height of the smaller requested rank remains below $\delta$.

In ZFC, W implies supercompactness by the usual seed argument. At a high enough target put $\tau\ge\delta$ in range, say $h(\bar\tau)=\tau$, and write $\alpha=\operatorname{crit}(h)$. Test images of subsets of $P_\alpha(\bar\tau)$ at $h\,''\bar\tau$, which has order type $\bar\tau<\delta$. This gives a fine $\alpha$-complete ultrafilter, normal since the image of any regressive value at that seed is of the form $h(\xi)$ for some $\xi<\bar\tau$. The ultrafilter and all tests have rank in the source, choosing the target with ample finite rank above $\tau$. Transfer its existence to obtain the desired measure at $\delta$.

## 3. Keeping the longer maps and ambient truth

Work first in the ground. Apply [H, §1][H] at a sufficiently high fixed correctness level $s$, taking the tail above the ranks of $P$, the name of $z$, and any specified ordinal bound. Write the resulting maps as
$$
 J:V_\lambda\longrightarrow V_{\lambda'},\qquad
 \operatorname{crit}(J)=\kappa,\qquad J(\kappa)=\mu>\lambda.
$$
The same $\kappa,\lambda$ work for unboundedly many $\mu$. In $V_\lambda$ choose local W cardinals
$$
 \kappa<\delta_1<\cdots<\delta_k<\sigma<\rho .
$$
Use $k+2$ additional cardinals. These choices are fixed for the whole family of targets. The no-cofinal-map fact at each of these cardinals and $\kappa$ is absolute to the ground, since a proposed map has rank in $V_\lambda$. The same holds in $V_{\lambda'}$ for their images. The finite-fragment convention of [H] suffices for this application.

Consequently $V_\rho$ and $V_{J(\rho)}$ are full ZF ranks in the ground. The restriction of $J$ is elementary between them by set satisfaction. All W assertions about the displayed smaller cardinals, including $\kappa$, hold in $V_\rho$, and those below $\sigma$ hold in $V_\sigma$. Indeed for a target below the new bound the small witness, its graph and the satisfaction tests all belong to the smaller rank. Apply §2 in the rank at $\sigma$ to preserve W there. The rank after forcing is the true rank and inherits Choice by inaccessibility in the full extension. This gives part 1.

Lift $J\upharpoonright V_\rho$ to $V_\rho[G]\to V_{J(\rho)}[G]$ by the usual forcing theorem in the two ranks, using $J(p)=p$ for all $p\in P$. In the extension restrict the lift to $V_{\sigma+\omega}$. Its target is $V_{J(\sigma)+\omega}$ and both ranks are the true ones. The lift fixes $V_\kappa[G]$ pointwise and sends $\kappa$ to $\mu$.

For ambient truth, the formula saying that a condition forces a given instance of the fixed partial $\Sigma_r$ truth predicate has some fixed finite complexity, including when the formula code is a variable. Choose $s$ above that complexity. Every tuple in the source has a name in $V_\rho$, hence in $V_\lambda$. The **ambient** truth transfer for $J$ applies to the ambient forcing formula for this name and each $p\in P$. The truth lemma in the full universe on both sides gives exactly ambient truth transfer for the lift. Similarly $V_\kappa\prec_{\Sigma_s}V$ and $V_\mu\prec_{\Sigma_s}V$ in the ground give $\Sigma_r$ correctness of these two ranks in the extension by comparing their forcing formulas with the ambient ones. Here one may increase $s$ to cover all the finitely many auxiliary formulas as well.

Finally choose the correctness requested in the extension high enough to include the definition of $C$ and its unboundedness. Since the parameter $z$ lies below $\kappa$, the two traces of $C$ are unbounded in the two heights. Closedness in the extension gives $\kappa,\mu\in C$. The ground unboundedness of the images remains unboundedness. This proves part 2, with no demand that the defining club in the extension have been a club in the ground.

For the essentially subtle scheme, increase the complexity again to cover a given definable sequence of nonempty families $E(\alpha)\subseteq\mathcal P(\alpha)$ with its parameters fixed. Choose $A\in E(\kappa)$. Then $j(A)\in E(\mu)$ and $j(A)\cap\kappa=A$. This also explains why a statement about ambient truth was retained.

## 4. One extender witnessing both properties

Here we work in the ZFC extension. Compare Tsaprounis, [Elementary chains and $C^{(n)}$-cardinals, Theorem 2.28][T]. We include the argument for the available rank room.

Write $S=V_\sigma$ and $S'=V_{\sigma'}=j(S)$. Use functions $f:S^m\to V$ with $m$ finite and seeds $a\in(S')^m$. The ultrafilter at $a$ tests $a\in j(X)$ for $X\subseteq S^m$. All these tests are in the domain of $j$. Amalgamate finitely many seeds by concatenation and the corresponding projections. This gives the coherent extender ultrapower, with membership and equality tested on the sets of inputs satisfying the indicated relation between functions. The usual Łoś induction uses Choice to choose witnesses on the set of good inputs, using least possible ranks first.

For well-foundedness, suppose there is an infinite descending sequence of representatives. Concatenate their seeds into one countable array. For each adjacent pair let $X_n$ be the subset of the countable input product $S^\omega$ expressing the corresponding membership comparison on the designated finite blocks, allowing unused coordinates. The sequence of these sets belongs to $V_{\sigma+\omega}$ by the fixed finite overhead of the coding. The array of seeds belongs to every $j(X_n)$, so $\bigcap_n X_n$ is nonempty by elementarity and fixation of $\omega$. Any member gives an actual descending membership chain. The ultrapower is set-like, since predecessors of a representative can be represented by functions into a single set containing all members of all its values and a default. Use Choice on set-sized predecessor closures to obtain well-foundedness. Write $i:V\to M$ for the collapsed embedding.

The part $i(S)$ has exactly the representatives with functions into $S$, after modification off a large set. There the comparison $[a,f]\mapsto j(f)(a)$ is a well-defined membership isomorphism onto $S'$. Equality and membership use precisely the defining tests, and every element of $S'$ occurs from the unary identity function. Both sides are transitive, so this is the identity. Thus $i(S)=V_{\sigma'}$, $i(\sigma)=\sigma'$, and $i$ agrees with $j$ on $S$. In particular $i(\kappa)=\mu$, and $i\,''\sigma=j\,''\sigma\in V_{\sigma'}$ by regularity of $\sigma'>\sigma$.

Given any $\sigma$-sequence of elements of $M$, choose representatives $[a_\xi,f_\xi]$. This use of Choice is on sets, bounding the witnesses first by Collection. The seed sequence belongs to $V_{\sigma'}$ by regularity. In $M$ use the increasing enumeration of $i\,''\sigma$ to read the entries at $i(\xi)$ of $i(\langle f_\xi:\xi<\sigma\rangle)$. Evaluating these functions at the corresponding seeds recovers the original sequence in $M$. This proves part 3.

**Additional class predicates.** Fix any definable class $A$, putting its parameters below $\kappa$ and increasing $r$ for the formula defining the trace $X=A\cap V_\sigma$. Then $j(X)=A\cap V_{\sigma'}$ by ambient transfer. In fact $i(X)=j(X)$ for every subset of $S$, since $i(X)\subseteq i(S)=S'$ and membership of $a\in S'$ is tested with the unary identity function at $a$. Consequently
$$
 i(A\cap V_\sigma)=A\cap V_{i(\sigma)},\qquad
 i(A\cap V_\kappa)=A\cap V_{i(\kappa)} .
$$
For every desired height $\theta$ choose $\mu>\theta$. The latter equality gives the usual $A$-strongness test through $\theta$, since $\kappa$ already contains the fixed parameters and $i$ sends the formula defining the original trace to the same formula in $M$. Thus for every definable $A$ there is a proper class of $A$-strong cardinals, as asserted above. This uses only the same set extenders.

## 5. Scope of the lower bound

The forceable theory here is a union of schemes and the assertions for each **fixed finite** number of genuine supercompacts. Each finite proof uses finitely many of them. Under the paper proof-transformation conventions of [H], replace the proof by its forcing translation over the input theory. The collapse adds no natural numbers. For arithmetic output extraction one may argue with a ground natural number alleged to violate the arithmetic conclusion, whose violation persists by arithmetic absoluteness. Only the rank-embedding formulation is needed in the target axioms, so no satisfaction predicate for a proper class ultrapower is required in the proof translation.

A proper class of genuine supercompacts would be stronger than the finite-list conclusion stated here. Neither the local statement in $V_\sigma$ nor the unbounded images in §1 establish it. In particular the restriction of an external embedding to a smaller rank may still have its target above $\sigma$, so it cannot simply be used as an internal witness of extendibility there.

[H]: ../../unf/copying-jumps/UNF-higher.md
[T]: https://myria.math.aegean.gr/~ktsap/elementary_chains.pdf#page=20
