> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-answer-set/dense.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# A single dense requirement for each rule reading the generic

This is a direct use of higher truth. It extends the reflection conclusion beyond the names of the particular small model $N_b$. It also separates the role of genericity from the use of a master condition. No preparatory choice of a particular trace is needed.

Assume $P_*(a,b)$ as in [Lifting §1][L]. For $t=a,b$ work with $U_t=V_{s(t)}$ and the old family $B_t$. Let $\mathcal R_t$ be the variant of HOD inside $U_t$ from [Lifting §2][L], allowing ordinals, $B_t$ and finitely many members of $B_t$ as parameters. It is a transitive ZF model of height $s(t)$. Write $P_t$ for the end-extension forcing of sequences of members of $B_t$ of length less than $t$. This is the same poset in $\mathcal R_t$, in $N_t$ and externally. In particular every short sequence is in $\mathcal R_t$ by the old tagged code and definability. We do **not** assume that every $\mathcal R_t$-dense set belongs to $N_t$.

## 1. A test on arbitrary branches

At a pair $(p,t)$ use a relation
$$
                 L\subseteq P_t\times\mathcal P_p(t).
$$
For a condition $q$ write $A_q=\{y:\exists c\subseteq q\ L(c,y)\}$, where inclusion between conditions means initial segment. For a sequence $g:t\to B_t$ put $A_g=\bigcup_{\xi<t}A_{g|\xi}$. All initial segments are conditions, regardless of genericity. Call a condition good if $A_q$ reflects weakly on some $x\subseteq t$ of order type $p$. Call it dead if no extension is good. Write
$$
                    D_L=\{q:q\text{ is good or dead}\}.
$$
This is dense open. All tests defining $D_L$ are absolute to a transitive ground containing $P_t$, $V_t$ and $L$, since the points and the tests on an individual point are bounded in rank. This uses the single-valued finite-argument convention of [Reflection §1][R].

**Theorem.** At $(a,b)$, for every $L\in\mathcal R_b$ as above, no branch through a dead condition has externally weakly stationary $A_g$. In particular, whenever $A_g$ is externally weakly stationary and $g$ meets $D_L$, there is an initial segment $q\subset g$ such that $A_q$ already reflects. Every extension of $q$ keeps this reflecting point.

## 2. The master condition

First take a relation $L_b$ defined over $U_b$ by a fixed formula from $a,b,B_b$ and a finite tuple from $B_b$, without additional ordinal parameters. Hit the tuple simultaneously by one original covering $H$ using a tagged code. Write $h=H|V_a$, $r=\operatorname{crit}(h)$, so $h(r)=a$. Use the same defining formula over $U_a$ with the preimages and $(r,a,B_a)$ to get $L_a$. The assertion that the definition singles out a relation of the required type transfers by higher truth.

Suppose the theorem fails for $L_b$. The assertion that there exist a dead condition and a branch through it with weakly stationary output for this formula is first order over $U_b$. All branches and closure tests have rank below $s(b)$, so this is the external assertion. By higher truth there are $c\in P_a$ dead and $g:a\to B_a$ through $c$ with $A_g$ externally weakly stationary on $\mathcal P_r(a)$.

For $p\in P_a$ write $p^H$ for the upper condition obtained by applying $H$ to a tagged code and decoding. This is well defined by higher truth and has length $h(\operatorname{lh}(p))$. End extension is preserved, $c^H$ is dead, and
$$
                    L_a(p,y)\ \Longrightarrow\ L_b(p^H,h(y)).
$$
Indeed $y\in V_a$ and all assertions can be made with the old code for $p$. The image conditions of the proper initial segments of $g$ have a union $q\in P_b$ of length at most $\sup h\,''a<b$. The union uses ambient short sequences and extends $c^H$. For every $y\in A_g$,
$$
                             h\,''y=h(y)\in A_q
$$
because $|y|<r$. Hence $A_q$ reflects on $h\,''a$ by pulling any test back to $a$ along $h|a$. This contradicts deadness. There is no need for the upper master condition to belong to any particular generic.

## 3. Removing the ordinal parameters

If a relation $L_b\in\mathcal R_b$ violates the theorem, it is uniquely defined over some rank inside $U_b$ by a formula code, a finite tuple from $B_b$, the parameter $B_b$ and a finite ordinal tuple. Fix the formula code and the old tuple. Among all ordinal codes (including the defining rank) giving a relation which violates the theorem choose the least in a definable well-order of finite ordinal tuples, for instance by maximum entry, then length, then lexicographic order.

The test for these codes uses satisfaction for **set ranks** and the first-order assertion of violation from §2 in $U_b$. Thus the relation given by the least such code is definable over $U_b$ with the allowed old parameters alone, contradicting §2. This minimization selects a violating relation if one exists. It makes no choice of an individual branch from a definable family of branches.

## 4. Consequences for generic capture

* If $G\subseteq P_b$ is generic over $\mathcal R_b$ in the ambient universe, every externally weakly stationary subset of $\mathcal P_a(b)$ in $\mathcal R_b[G]$ reflects at a point of order type $a$.
* More generally, let $M$ be a transitive ZF ground contained in $\mathcal R_b$ and containing $V_b$ as a subset and $b,P_b$ as elements. The same conclusion holds for **every** ambient $M$-generic $G$ and sets in $M[G]$.
* For any specified collection of at most $b$ relations in $\mathcal R_b$, one can take an $N_b$-generic meeting the extra requirements for all these relations. For such a generic none of the corresponding outputs can be an externally weakly stationary nonreflecting set, even if their reading rules lie outside $N_b$.

For the first two claims take a name $\tau$ in the ground and use the relation $L(c,y)$ given by $c\Vdash\check y\in\tau$ in that ground. It belongs to the ground by definability of forcing, hence belongs to $\mathcal R_b$. The dense set $D_L$ belongs to the same ground by the absoluteness in §1. For the union $g$ of $G$, the truth lemma gives $A_g=\tau^G$ when the value is a subset of the required space. The last assertion uses the ambient closure of $P_b$ and a recursion meeting the listed $D_L$ together with the dense sets in $N_b$. It does not require an ambient $\mathcal R_b$-generic to exist.

There is a useful one-sided version for the specific answer $C$ of [Seed §3](seed.md) under failure. It is enough to require $C\subseteq A_g$, since then $A_g$ is externally weakly stationary. For any branch with this containment, **every** initial segment has an extension forcing reflection in the sense of §1. Thus a nonreflecting output containing $C$ would have to avoid the explicit dense open $D_L$ along that entire branch.

For a positive reading of a name in either of the first two claims, any condition forcing nonreflection of the named family in the ground is dead. Otherwise take a good extension $q$ and its reflecting point $x$. Strengthen $q$ to choose a name for an excluding test on $x$. This uses the density of witnesses for a forced existential assertion, without a maximum principle. In the ambient universe extend successively to decide the value at each finite argument in $x$, taking unions at limits and at the end. There are only $a<b$ arguments and every such union is a condition in the ground. The resulting test belongs to $V_b$. A closed member of $A_q$ inside $x$ for that test gives a contradiction, since the last condition forces its membership and the value at every one of its finite arguments. This argument does not assume the existence of a full ambient generic over the larger ground.

This construction gives no method for assigning the successful guesses in [Rows §2](rows.md) to a generic. It shows why merely increasing the height of the definable ground, while keeping the forcing and full genericity there, still encounters the same reflection test.

[L]: ../normality/lifting.md
[R]: ../selector-lists/reflection.md
