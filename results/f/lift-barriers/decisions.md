> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-lift-barriers/decisions.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# One family of subsets of the endpoint

Here is a reformulation for the **original fixed** covering $H:B_a\to B_b$. It uses ordinary normal measures on $a$ and $b$. Its local approximation property also holds for **every** old family of subsets of $a$. The failure case separates all the normal measures on the two sides using one old family of tests.

Use $a$ supercompact, $h=H|V_a$, $r=\operatorname{crit}(h)$, $h(r)=a$, $\sigma=\sup h\,''a<b$, and the higher truth and predicate closure of [the setup][O]. Write $Z=\mathcal P_r(a)$. All normal measures on cardinals in this note are nonprincipal. A counterexample at $(p,t)$ is weakly stationary on $\mathcal P_p(t)$ and reflects weakly at no point of order type $p$. Write $W(p,t)$ for their nonexistence.

## 1. The old family

Let $E$ consist of the inaccessible $\xi$ strictly between $r$ and $a$ such that

* $r$ is supercompact up to $\xi$, and
* $W(r,\xi)$ and $W(r,a)$ have the same truth value.

The [trace lemma][S] gives supercompactness of $r$. The set $E$ belongs to every normal measure on $a$. In the normal ultrapower at index $a$, all rank-$a$ predicates are present by closure under $a$-sequences, which suffices for the $W$ test. For the first condition one should check more than rank-$a$ correctness. In $V_a$, $r$ is supercompact up to **every** cardinal in $[r,a)$, so all these $\xi$ already satisfy the first condition. Thus one can omit this condition when computing membership in the normal measure. The higher truth comparison makes $H(E)$ the corresponding set for $(a,b)$, and in particular it too belongs to every normal measure on $b$. For the latter use that supercompactness of $r$ up to each cardinal below $a$ transfers to the parallel statement below $b$.

Fix an old well-order of $V_a$. At $\xi\in E$ choose $D_\xi=\mathcal P_r(\xi)$ if $W(r,\xi)$ holds. Otherwise choose the first counterexample at $(r,\xi)$ which belongs to **every** normal fine $r$-complete measure on $\mathcal P_r(\xi)$. Such a choice is possible by [the selector equivalence][S] §1. Use empty defaults elsewhere. All individual choices are in $V_a$, and the relation for the entire sequence is old by higher definability. Write $D'_\theta$ for the moved sequence. Define the old sets
$$
                     A_y=\{\xi\in E:y\in D_\xi\}
                                  \qquad(y\in Z).
$$
They are uniformly coded by one old relation. At every $\theta\in H(E)$,
$$
                   \theta\in H(A_y)\quad\Longleftrightarrow\quad
                         h\,''y\in D'_\theta                     \tag{1}
$$
by $h(y)=h\,''y$ for $|y|<r$.

For a normal measure $\mu$ on $a$ and a normal measure $\tau$ on $b$ put
$$
 B_\mu=\{y\in Z:A_y\in\mu\},\qquad
 C_\tau=\{y\in Z:H(A_y)\in\tau\}.
$$
Both sorts of measures exist. For $b$, use higher truth on measurability of $a$. Also put $C_\theta=\{y\in Z:\theta\in H(A_y)\}$ for $\theta\in H(E)$ above $\sigma$.

## 2. Exact separation

**Theorem.** If $W(r,a)$ holds, then $B_\mu=C_\tau=C_\theta=Z$ for every choice of these parameters. If $W(r,a)$ fails, then

1. every $B_\mu$ is an actual counterexample at $(r,a)$,
2. every $C_\tau$ and every $C_\theta$ is weakly nonstationary on $Z$.

Thus agreement of just the positive decisions $A_y\in\mu\Rightarrow H(A_y)\in\tau$ for one pair of normal measures suffices. It even suffices that $C_\theta$ contain a weakly stationary family at one ordinal $\theta$ as above, without choosing either measure.

**Proof.** The full default proves the positive case since every $y$ is bounded and $\theta>\sigma$. Under failure, $B_\mu$ is exactly the value at $a$ of the moved $D$ sequence in the ultrapower by $\mu$. Indeed the ultrapower fixes every $y\in Z$. Since $E\in\mu$, elementarity gives the counterexample assertion, which is absolute by agreement on $V_{a+1}$. This reasoning does not need correctness about all normal fine measures in that ultrapower.

Higher truth gives failure of $W(a,b)$. Hence $D'_\theta$ is a counterexample at $(a,\theta)$. On $x=h\,''a\subseteq\theta$ of order type $a$, take one excluding test. Pull it back along $h|a$. By (1) it excludes $C_\theta$.

Finally, for any $\tau$ as above there is a single $\theta\in H(E)$ above $\sigma$ with $C_\theta=C_\tau$. Intersect the $\tau$-chosen sides of the $H(A_y)$ for all $y\in Z$, together with $H(E)$ and the indicated tail. This uses $|Z|=a<b$. The assertion in fact holds for $\tau$-almost every such $\theta$. $\square$

## 3. Getting every small list right

Fix **any** normal $\mu$ on $a$. For every family $\mathcal L$ of fewer than $a$ old subsets of $a$ there is a normal $\tau$ on $b$ such that
$$
                    X\in\mu\quad\Longleftrightarrow\quad
                         H(X)\in\tau\qquad(X\in\mathcal L).
$$
Indeed the intersection $X_*$ of the $\mu$-chosen sides belongs to $\mu$ and is old by closure under short tagged lists and definability. The statement that some normal measure contains $X_*$ transfers by higher truth. This works even if the index set of $\mathcal L$ is moved. Only the inclusion of $H(X_*)$ in the desired sides is needed. One may restrict both measures to projections from supercompactness at $|V_{t^++\omega}|$ for the relevant endpoint $t$ by transferring that more specific existence assertion.

In particular the family $\{B_\mu\}$ is contained in the closure of $\{C_\tau\}$ in the topology on $\mathcal P(Z)$ given by specifying fewer than $a$ coordinates. Under failure the two families are disjoint. Their roles are asymmetric.

One can also take an **$a$-complete** ultrafilter on $b$ agreeing with $\mu$ through $H$ on *all* old sets at once. Use a fine $a$-complete measure on $\mathcal P_a(\mathcal L_*)$, where $\mathcal L_*$ comprises all old subsets of $a$. Average the local $\tau$'s over this measure. Completeness and agreement follow by intersections and fineness. The average contains every club of $b$, since each local measure does. Under failure, for any such average $\rho$, the positive sets $H(A_y)$, $y\in B_\mu$, have intersection disjoint from $H(E)\setminus(\sigma+1)$ by §2. Enumerate the positives in length $a$, allowing repetitions. Sending each $\theta$ in that tail of $H(E)$ to its first missed positive, with default zero off the tail, pushes $\rho$ to a uniform $a$-complete ultrafilter on $a$. Indeed every bounded initial list is met $\rho$-almost everywhere. This exhibits the loss of completeness exactly at $a$.

## 4. Separation modulo every normal fine measure

Take $\mu$ projected from supercompactness at $|V_{a^++\omega}|$. In the corresponding longer ultrapower the same calculation at index $a$ gives the very same $B_\mu$, and now the ultrapower contains all normal fine $r$-complete measures on $Z$ and computes their defining tests correctly. This follows from closure under sequences of the given length and the rank bound. Thus for every such measure $U$ on $Z$,
$$
                         B_\mu\in U .
$$
Under failure, $C_\tau,C_\theta\notin U$ by §2, because normality and fineness force closure under each fixed test. In particular it would suffice to agree on a $U$-large set of coordinates for **one** such $U$. Even the union of any fewer than $r$ of the $C_\tau$'s is $U$-null.

An equivalent description uses the matrix $R(y,\theta)\iff\theta\in H(A_y)$. For the average $\rho$ in §3 and any such $U$, under failure one has simultaneously
$$
\begin{aligned}
 &\{y:\{\theta:R(y,\theta)\}\in\rho\}\in U,\\
 &\{\theta\in H(E)\setminus(\sigma+1):\{y:R(y,\theta)\}\in U\}=\varnothing.
\end{aligned}
$$
Thus exchanging the two orders of taking measure-one sets for this single old family would suffice. The matrix uses the external indexing $y\mapsto H(A_y)$. Its being obtained from one old family does not put that indexing itself in an old model.

[S]: ../selector-lists/reflection.md

[O]: ../rank-and-extensions/factor.md
