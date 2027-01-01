> **Provenance.** Imported 2026-12-31. Source: branch cardinals/deletion-supercompact, commit 4cc61ff2e11b, path jobs/2026-12-31-deletion-supercompact/cover.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# A well-orderable cover of each rank by partial maps

31 December 2026 · Paper argument

This is a variation on the minimum lemma of [maps.md, §§2–4](maps.md). It uses the graph itself in place of a seed. The resulting **small violation of Choice** (SVC) removes the need to select or trace any measures. The set-theoretic consequences are in [choice.md](choice.md).

## 1. Target in the interpretation

Take two past columns $S<R$ with $m=c_S,n=c_R$. In the ZF interpretation $N_n$, let $\kappa$ be the ordinal height associated to $m$, as in [E, §6][E]. We claim that for **every** $\gamma>\kappa$ there exists a well-orderable set $\mathcal F$ of partial functions from $V_\kappa$ to $V_\gamma$ such that
$$
                 V_\gamma=\bigcup_{f\in\mathcal F}\operatorname{ran}(f).
$$
All bounds, partial functions, and the well-order in this assertion are sets or relations of $N_n$. In particular the same $V_\kappa$ works at every height. It suffices to prove the claim at $\gamma>\kappa$ because lower nonempty ranks then have the same surjective bounds by using a default value. The cover gives a surjection $\zeta\times V_\kappa\to V_\gamma$ by taking the order type of a witnessing order, evaluating the corresponding partial function and filling unused arguments by $\varnothing$. No simultaneous selection of orders or enumerations is needed.

## 2. The family is well-orderable before we know it covers

Use the full ambient language of [maps.md](maps.md) and [geometry.md](geometry.md). Let $\mathcal A$ be the set in $N_n$ of all partial functions in question, as a subset of $\mathcal P(V_\kappa\times V_\gamma)$. Code interpreted sets by well-founded representatives modulo bisimulation. Write $[u]_n$ for the class when $u$ is low at $n$ and satisfies $W_n$. Use $\mathrm{Act}(g,u,v)$ for the local graph called $D(g,u,v)$ in [E], to distinguish it from the finite principle D.

For $f\in\mathcal A$ let $L(b,f;n,\kappa,\gamma)$ say that $b>n$ and that there is a real auxiliary jump $g$ with endpoint $b$ and a point $d<A(g)$ with $g(d)=n$, satisfying the following requirement for all $(x,y)\in V_\kappa\times V_\gamma$ in $N_n$.
$$
 (x,y)\in f\quad\Longleftrightarrow\quad
 \exists u,v\ \big(
 \mathrm{low}(u,d)\land [u]_n=x\land [v]_n=y\land
 \mathrm{Act}(g,u,v)\big).
$$
Each bracketed equality includes the conditions for being a representative. In particular **both** brackets are calculated at $n$, even for the input. Strict increase determines $d$ uniquely. Endpoint injectivity determines $g$ uniquely. Thus $b$ specifies at most one $f$, even if some other endpoints give relations that fail functionality. The definition never requires a global choice of representatives or a decoding for every $b$.

Now set
$$
 P(b;n,\kappa,\gamma,X)\iff
 b>n\ \land\ (\exists f\in X\cap\mathcal A)\, L(b,f;n,\kappa,\gamma).
$$
Only the specified set quantifiers are interpreted in $N_n$. Form the predicates Basic and $\mathrm{Strong}_P$ exactly as in [maps.md, §2](maps.md), with this choice of $P$. Put
$$
 Q(b;n)\iff b>n\land\mathrm{Basic}(b)\land
                         \exists t>b\ \mathrm{Strong}_P(t).
$$
This is noncircular. In particular $P$ contains no reference to $Q$ or to the family. For $X$ represented below $n$ all parameters of $P$ are in $H_t$ automatically when $t>b>n$.

Use the arbitrary-parameter small-row instances at $n$ to define
$$
 \mathcal F=\{f\in\mathcal A:\exists b\ [Q(b;n)\land L(b,f;n,\kappa,\gamma)]\}.
$$
These instances give external separation on any given set by selecting children of its representative. Membership here is invariant in the representative of $f$. Write $\Psi(n,\kappa,\gamma,\mathcal F)$ for this entire defining equivalence and the bound $\mathcal F\subseteq\mathcal A$.

For any $f\in\mathcal F$ use the minimum lemma with $X=\{f\}$ to obtain a least witnessing $b$. Use external separation on $\mathcal F^2$ to code the relation comparing these least witnesses. It is a linear order because there is at most one $f$ per endpoint. For any nonempty subset $X\subseteq\mathcal F$ in $N_n$, use the same lemma with this $X$. Its least eligible point gives a least member of $X$ in this order. Thus a witnessing well-order belongs to $N_n$. None of this uses the existence of even one qualifying endpoint in advance.

## 3. A missed element would generate its own covering map

Work with the proof rules and finite comparison from [geometry.md](geometry.md). If the claim fails, §2 implies a strengthened existential counterexample. Its matrix supplies the height $\kappa$, an ordinal $\gamma>\kappa$, the family $\mathcal F$, the condition $\Psi$, and a particular $a\in V_\gamma$ with
$$
           \neg\exists f\in\mathcal F\ \exists x\in V_\kappa\ ((x,a)\in f).
$$
Here one can include all named ranks and a witnessing order. The weaker assumption that **no** well-orderable covering family exists implies this strengthened existential by ordinary first-order reasoning with §2. Use cut to refute the strengthened existential. At the ordinary source $C$ its positive test provides the raw witnesses together. This avoids treating a classically proved existence as a literal positive test.

Install the mobile records for the finite transfer list of [E, §§5–7][E], in particular the tests for well-foundedness and bisimulation. Include the single-cut facts with all external parameters universally closed, for use after the comparison. Carry the counterexample data including $\Psi$ and the displayed omission, with the two exactness tests for each formula. At the query $Z$ of [geometry.md](geometry.md) use subscripts $0,1$ for the two assignments and write $n_0=n$, $n_1=Jn$. The following facts are now available in the bounded classical derivation there.

1. $g(n_0)=n_1$ with $n_0<A(g)$, and $n_1<B(g)=\beta<\theta$. The points $\beta,\theta$ are the upper cuts of the two new past columns. By [maps.md, §3](maps.md), $\mathrm{Basic}(\beta)$ and $\mathrm{Strong}_P(\theta)$ hold. Hence $Q(B(g);n_1)$.
2. By the rank comparison [E, §6][E], $N_{n_0}$ is the actual $V_\lambda$ inside $N_{n_1}$ by inclusion of representatives, and $\kappa_0<\lambda<\kappa_1$. On representatives low at $n_0$, well-foundedness and equality at the two cuts agree. In particular every input class represented below $n_0$ in $N_{n_1}$ is in $V_{\kappa_1}$.
3. The local action on old classes, $h([u]_{n_0})=[v]_{n_1}$ when $\mathrm{Act}(g,u,v)$, is a function by [E, §§3,5,7][E]. Indeed every low input has an output low at $n_1$ by the jump square and slot construction. The transfer of well-foundedness and equivalence gives independence of representatives and of outputs. The named inputs are paired by the graph test in [geometry.md, §4](geometry.md). In particular $h(a_0)=a_1$.

In $N_{n_1}$ select from $V_{\kappa_1}\times V_{\gamma_1}$ the pairs defined by the right side of the equivalence in §2 with $d=n_0$ and the actual $g$. This uses external separation at $n_1$ with the new parameters, the same operation used to code a graph in [E, §7][E]. By 2 and 3 this set $f$ is a partial function and contains $(a_0,a_1)$. The only inputs admitted by the test are old classes. Outputs outside the requested rank are harmless since the relation is restricted to the product. We have precisely
$$
 L(B(g),f;n_1,\kappa_1,\gamma_1).
$$
By 1 and the **high-side transported** $\Psi(n_1,\kappa_1,\gamma_1,\mathcal F_1)$ it follows that $f\in\mathcal F_1$. This contradicts the high-side omission of $a_1$.

In particular the proof never needs an assertion that the collection of candidate maps is absolute between the two cuts. Nor does it require the comparison map on the entire old universe to be an elementary embedding as a set. Its graph on the indicated product and the value at one selected element suffice.

## 4. Combining the proofs

The formula $P$ is fixed before the upper-cut tests. Use the upper-cut transfer for the two defining ambient predicates in [maps.md, §3](maps.md). All other needed single-cut instances are installed before comparison, as in [E, §6][E]. These include external separation for the final graph, universally closed over the arbitrary jump and the other parameters. The private block is used for these deductions and for the upper-cut lemmas. Its length can therefore be fixed before looking at the counterexample. The older proofs of W and the unbounded-image scheme have no dependence on this argument.

With $d+1$ earlier cuts before the last one, use the first for the covering theorem and the other $d$ for W in the same interpreted universe. More past columns may be used by any finite list of rank-scheme instances. Each higher W cardinal is above $\kappa+\omega$, so the collapse in [choice.md](choice.md) is small for each of them. This is the only use of a sacrifice of one height.

[E]: ../../unf/copying-jumps/UNF-embeddings.md
