> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-comparison-codes/omission.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# What a comparison system must omit

Use [the system criterion][S] and write $S_t=V_{t+1}=\mathcal P(V_t)$ for **one successor rank**. Assume $a$ is inaccessible. On an unbounded set $T\subseteq a$ of inaccessibles let
$$
       t_{\xi\eta}:S_\xi\to S_\eta\qquad(\xi<\eta\text{ in }T)
$$
be elementary, of critical point $\xi$, sending $\xi$ to $\eta$ and commuting on triples. Write $Q\subseteq V_a$ for the tagged code of $T$ and these transitions. Use ordinary finite tuple codes, so that the graphs of the individual maps can be read by a first-order formula over $(V_a,\in,Q)$. We first need neither a covering nor maps to the endpoint.

## 1. A uniform enumeration

For $X\in S_\xi$ put
$$
       j_\xi(X)=\bigcup_{\eta\in T,\ \eta>\xi}t_{\xi\eta}(X),
       \qquad L_Q=\bigcup_{\xi\in T}j_\xi\,''S_\xi .
$$
By [S, §4][S], $L_Q$ is the elementary direct limit with actual membership. It is transitive, contains every element of $V_a$ and $V_a$ itself, and each $j_\xi:S_\xi\to L_Q$ is elementary. The calculation uses
$$
                   j_\xi(X)\cap V_\eta=t_{\xi\eta}(X)
$$
for $\eta>\xi$ in $T$, since later transitions fix $V_\eta$ pointwise. If there are compatible elementary endpoint maps $f_\xi:S_\xi\to S_a$ of critical point $\xi$ taking $\xi$ to $a$, then $f_\xi=j_\xi$ and $L_Q\prec S_a$ by [S, §5][S]. Restricting to any unbounded thinning gives the same $L_Q$ by commutation.

There is one relation $E_Q(z,y)$ first-order over $(V_a,\in,Q)$ whose sections enumerate all of $L_Q$. For $z=(\xi,X)$ as above, ask that $y\in t_{\xi\eta}(X)$ for some $\eta\in T$ above $\xi$. Give invalid indices the empty section. In particular $|L_Q|=a$.

Here is one closure fact we will use repeatedly. For any finite tuple of predicates $\vec P$ from $L_Q$, every subset of $V_a$ first-order definable over $(V_a,\in,\vec P)$ with bounded parameters belongs to $L_Q$. Indeed the analogous separation instance over the open rank holds in every $S_\xi$. It transfers to the direct limit, where the open rank is the actual $V_a$, and the truth of the relativized formula is absolute. Tuples and relations on the open rank can be treated by the same separation.

## 2. Old codes and prescribed lists

Now assume the old family $B_a$ of [the covering hypotheses][O], of size $a$ with its well-order and definable closure. If $Q$ is old, then $E_Q$ is old, and $L_Q\subseteq B_a$ by taking sections. For an old bijection $w:a\to V_a$ the set
$$
                       D=\{\alpha<a:\neg E_Q(w(\alpha),\alpha)\}
$$
is old and differs from every member of $L_Q$. Thus $L_Q$ omits even an old subset of $a$. The same diagonal works against the union of the $L_Q$ for any collection of systems with a single old code indexed by elements of $V_a$, by including the system index in $z$.

In [the nested range construction][C] at $a$, prescribe as the list $d:a\to S_a$ an external enumeration of $B_a$, or just of its subsets of $a$. The endpoint ranges then collectively contain the list, including after any unbounded thinning. Therefore **no unbounded thinning has an old code for its lengths and transitions**, even on the single successor ranks. For the longer construction, restrict the endpoint maps to $S_\xi$. Every listed member of $S_a$ in the original range is still in the restricted range, by definability of this rank from $a$. This obstruction is independent of $W(r,a)$. It leaves the question of one sparsely marked system open.

## 3. A system cannot contain its own code

Drop the oldness assumptions. If $Q\in L_Q$, separation from §1 would put
$$
                     \{z\in V_a:\neg E_Q(z,z)\}
$$
in $L_Q$, contradicting the enumeration. Hence **$Q\notin L_Q$**. This applies equally to every code obtained by unbounded thinning. In particular the code cannot be first-order definable over the open rank from bounded parameters and any finite list of predicates in $L_Q$.

There is a stronger well-foundedness statement. Put
$$
 \beta(L)=\sup\{\operatorname{otp}(R):R\in L\text{ codes a well-order on a subset of }V_a\}.
$$
Use tagged domain and order data. Then $\beta(L_Q)<a^+$ by the size bound. For any other such system $Q'$,
$$
                     Q'\in L_Q\quad\Longrightarrow\quad
                      \beta(L_{Q'})<\beta(L_Q).
$$
To see this, $L_Q$ contains a well-order of $V_a$, by transfer of existence of a well-order of the open rank from the stages. Its well-foundedness is absolute since a countable descending sequence of elements of $V_a$ belongs to $V_a$. With $Q'$ as parameter, enumerate the sections of $E_{Q'}$ in this well-order of the indices. Take the ordinal sum of the well-orders coded by the sections, skipping invalid ones, and append a final point. The graph can be formed on tagged pairs in $V_a$ by the separation in §1. In particular the validity test for a section is first-order over $V_a$ by the same countable-sequence observation. The resulting well-order in $L_Q$ has type strictly above $\beta(L_{Q'})$.

Consequently there is no infinite sequence in which each system's limit contains the next system's code. If any systems exist, one of minimum $\beta$ has a limit containing no such code at all. The analogous minimum within the systems with endpoint maps excludes all codes of systems with endpoint maps from that limit.

## 4. Which definitions are ruled out?

For a system with endpoint maps, $L_Q\prec S_a$. Thus no formula over $S_a$ from parameters in $L_Q$ can define $Q$ uniquely. The same holds over $H_{a^+}$, using its usual interpretation by well-founded extensional codes. In particular, uniqueness in the universe by a $\Sigma_1$ formula of set theory with parameters from $L_Q$ is impossible. We detail the correctness involved, as the last assertion also works for stationary $T$ without endpoint maps.

Suppose $T$ is stationary. Whenever a sentence of the form
$$
               \exists X\subseteq V_a\quad
                    (V_a,\in,\vec P,X)\models\varphi
$$
holds with $\varphi$ first-order and $\vec P$ a finite tuple in $L_Q$, it has a witness in $L_Q$. If the limit saw no witness, every sufficiently late stage in $T$ would see none for the restricted predicates by elementarity of the limit maps. These preimages are the restrictions by §1. An actual witness $X$ reflects with the predicates to club many $V_\eta$, by regularity and the elementary submodel criterion applied to the expanded open rank. This contradicts stationarity. Finite tuples of witnesses can be encoded together. With endpoint maps the same witness property follows directly from elementarity.

For clarity, let a $\Sigma_1$ formula uniquely define $Q$ in $V$ from $\vec P\in L_Q^{<\omega}$. Its bounded-matrix witnesses can be taken in $H_{a^+}$. Take an elementary hull of size $a$ in a sufficiently large rank containing the parameters, $Q$ and witnesses, and containing $V_a$ pointwise. Collapse it. The parameters and $Q$ are fixed, and bounded truth is absolute. Thus existence holds in $H_{a^+}$ and any resulting solution there is also a solution in $V$.

This existence assertion has exactly the witness form above. Code a transitive set of hereditary size at most $a$ by a well-founded extensional relation on a subset of $V_a$ with distinguished labels for the objects. Include a tagged copy of every $u\in V_a$ with exactly the prescribed predecessors. For an object $P\subseteq V_a$ require its label to have precisely the labels for $u\in P$ as predecessors. This also works for the candidate output $Q$, supplied as a separate predicate among the witnesses. The code may reuse a base label when an object is already in $V_a$. The well-foundedness check is first-order over the open rank as in §3. The bounded matrix is evaluated directly on the coded membership relation. Conversely a valid code collapses to a transitive set with the prescribed parameters and gives genuine bounded truth. The witness property therefore gives a solution in $L_Q$, necessarily $Q$ by uniqueness, a contradiction.

For arbitrary formulas of $H_{a^+}$ with endpoint maps, quantifiers can range over such pointed codes in $S_a$, identifying objects by isomorphism of their pointed transitive closures. The isomorphisms themselves have codes in $S_a$. Hence a unique definition over $H_{a^+}$ translates to one over $S_a$, as claimed. None of these arguments rules out definitions using predicates outside $L_Q$ or arbitrary higher truth over the designated $V_{s(a)}$.

[S]: ../lift-barriers/system.md
[C]: ../lift-barriers/coherent.md
[O]: ../rank-and-extensions/factor.md
