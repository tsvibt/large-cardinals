> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-trace-bounds.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Delayed deletion, bounds on answer strings, and zero sharp

Research draft · 25 December 2026

## 1. Main result and remaining question

In the adjacent models of the proposed DD lower bound, the following targets are equivalent.

1. The surrounding ZF segment contains $0^\#$.
2. The ordinal $\lambda=(\kappa^+)^L$ has cofinality $\omega$ in that segment.
3. The external measure decisions on **constructible** subsets of $\kappa$ form a set in the surrounding segment.
4. For one fixed sequence of constructible batches, an internal rule gives **at most $\kappa$** candidate strings per batch, including the right one. A cofinal set of batch indices suffices.
5. An internal function gives just an **ordinal upper bound** on the constructible code of each correct string on a cofinal set of indices.

There is a sixth version directly in terms of labels, proved in §6. All older labels below the critical cell may be used as indices for upper bounds. The index can vary with the question, and need never become a set in the interpretation. Section 5.1 gives a separate test allowing unlimited list size if the first indices crossing a cutoff are sufficiently concentrated.

This sharpens the [previous list criterion](DD-external-measures.md) in three respects. The width bound now includes $\kappa$ itself. The input sequence can be fixed in advance. The conclusion would already give a model with $0^\#$, well beyond the intended upgrade to a single stationary partition axiom covering all finite arities.

**What is still missing.** I have not obtained any of these equivalent conditions from finite DD. The argument gives a sharp obstruction on the other side. If $0^\#$ is absent, every internal rule that always covers the right string must offer $\kappa^+$ distinct constructible candidates on **every sufficiently late batch**. A rule coded in $L$ faces the corresponding obstruction inside $L$ regardless of whether the surrounding model has $0^\#$.

The arguments below take the adjacent models as hypotheses. The earlier construction of the models from DD and the proposed arithmetization remain subject to review. The results are research arguments, with no claim of priority.

## 2. Setup and codes

Use the notation of [the stationary partition draft](delayed-deletion-large-cardinal-bound.md), §§6–8. Put $M=N_1$, $N=N_2$ and $L=L^M$. Assume elementary inclusion of the ZF segments, and a different external elementary embedding
$$
 j:M\longrightarrow N,\qquad
 \operatorname{crit}(j)=\kappa,\qquad
 N_0=V_\kappa^M,\quad M=V_{j(\kappa)}^N.
$$
The equalities use the identifications from the elementary inclusions. All statements about ranks, cardinals and well-founded sets are internal. No external well-foundedness is needed. We assume $\kappa>\omega$ and pointwise fixation of the lower segment. The standard cofinal-map argument gives regularity and uncountable cardinality of $\kappa$ in $M$. A cofinal map from a smaller ordinal would have an image map still taking the same values, contradicting cofinality in $j(\kappa)$.

Put
$$
 D=\mathcal P(\kappa)^L,\qquad \lambda=(\kappa^+)^L,\qquad
 U(A)\ \Longleftrightarrow\ \kappa\in j(A)\quad(A\in D).
$$
This notation for $U$ denotes an external predicate. We have not assumed it a set. By GCH in $L$, fix in $L$ a bijection $e:\lambda\to D$. Fix also a constructible sequence of surjections $\pi_\beta:\kappa\to\beta$ for $0<\beta<\lambda$. Use indices $\kappa\le\beta<\lambda$ throughout. The batches and the correct answer strings are
$$
 F_\beta=e\circ\pi_\beta,\qquad
 t_\beta=\{\xi<\kappa:\kappa\in j(F_\beta)(\xi)\},\qquad
 r_\beta=e^{-1}(t_\beta). \tag{1}
$$
Thus $r_\beta$ is a single ordinal below $\lambda$. We do not assume that $\beta\mapsto r_\beta$ is an internal function.

**Individual traces return.** For any $F:\kappa\to D$ in $L$, the same formula defines $t(F)$ in $L^N$, using the set parameter $j(F)$. It lies in $M$ by the rank comparison. Elementary inclusion then puts it in $L^M$. For each $\xi<\kappa$ the equation $j(F)(\xi)=j(F(\xi))$ gives the correct bit. If instead $F\in M$ is arbitrary, $t(F)$ still belongs to $M$. The latter assertion does not require the entries to be constructible.

In particular, from $t_\delta$ we recover
$$
 W_\delta=U\cap e\,''\delta=\{e(\pi_\delta(\xi)):\xi\in t_\delta\}\in L.
 \tag{2}
$$
Every bounded portion of the codes in (1) is consequently available in $L$. For instance $r\restriction[\kappa,\delta]$ is computed in $L$ from $W_\delta$, $e$ and the surjections. When $\delta<\lambda$, its range is bounded in $\lambda$ by regularity of $\lambda$ in $L$.

A fact used repeatedly below concerns sequences belonging to the model. If $\langle A_i:i<\eta\rangle$ belongs to $M$, $\eta<\kappa$, and every $A_i$ passes the external test, then their intersection passes it, by applying $j$ to the sequence. This holds even if the sequence itself is nonconstructible. Any subset of $\kappa$ passing the test is unbounded. These observations apply to the model's own countable sequences, including in nonstandard models.

## 3. No closed constructible family of questions

This is the key calculation. A club $C\subseteq\lambda$ in $L$ can be chosen, independently of $j$, so that
$$
 \boxed{\quad \delta\in C\quad\Longrightarrow\quad
 \exists\eta<\delta\ \forall\beta\in[\eta,\delta)\quad r_\beta\ge\delta.\quad} \tag{3}
$$
Take $C$ above $\kappa$ and increase $\eta$ to at least $\kappa$. In words, for every one of these cutoffs, all sufficiently late batches below the cutoff have correct strings coded outside it. No choice of the coding bijection removes the phenomenon. The club may of course depend on the coding.

### 3.1 Choosing the club

Inside $L$ take a sufficiently large regular $\theta$, for instance $(\lambda^{++})^L$. Use $H_\theta^L$ with a fixed well-order and its least-witness Skolem functions. Include $\kappa,\lambda,e,\vec\pi,L_\kappa$ and the satisfaction relation for the set structure $(L_\kappa,\in)$ as fixed parameters. For $\kappa<\delta<\lambda$ let $X_\delta$ be the hull of these parameters and **every ordinal below $\delta$**. The club is given by
$$
 X_\delta\cap\lambda=\delta
$$
at limit $\delta>\kappa$. Indeed the hull has size at most $\kappa$ in $L$. Closing the cutoff under all the ordinal outputs below $\lambda$ takes countably many steps there, and the hull uses finite supports. This gives unboundedness and closure. We only need ordinary set-sized Skolem hulls.

Fix such a $\delta$ and abbreviate $X=X_\delta$. We have $X\cap D=e\,''\delta$ by the bijection and elementarity. Both $X$ and $W=W_\delta$ belong to $L$. The following argument would lead to a contradiction if
$$
 \forall F\in X\quad
 (F:\kappa\to D\ \Longrightarrow\ t(F)\in X). \tag{4}
$$
To see why failure of (3) implies (4), suppose there are cofinally many $\beta<\delta$ with $r_\beta<\delta$. For $F$ as in (4) its range is contained in $e\,''\gamma$ for some $\gamma<\delta$. Indeed there is such a bound below $\lambda$ by regularity in $L$, and a bound can be chosen in $X$. Pick a good $\beta$ above $\gamma$. Then $F,\beta,t_\beta$ belong to $X$. Recover $t(F)$ by looking up the indices of the entries of $F$ in $F_\beta$, using least preimages. This construction belongs to $X$ by elementarity. No sequence of good indices is needed. Each separate witness $\beta$ is in $X$ because it is below $\delta$.

### 3.2 Why closure is impossible

Under (4), work **inside $L$ with the set parameters $X,W$**. The answers on the range of each $F$ in (4) can be computed from $W$, so closure is an ordinary internal assertion. We can use induction for every internal finite arity.

For every $n\ge1$ and binary coloring $f:[\kappa]^n\to 2$ in $X$ there is an $H\in W$ homogeneous for $f$. All such $H$ belong to $X$. For $n=1$ one fiber passes the test, and both fibers are in $X$. At the induction step form the last-coordinate sets
$$
 A_t=\{\alpha>\max(t):f(t^\frown\langle\alpha\rangle)=1\},
 \qquad t\in[\kappa]^n.
$$
A $\kappa$-list of these sets, using a bijection of $\kappa$ with the increasing $n$-tuples chosen in $X$, is in $X$. By (4), the coloring $g(t)=\mathbf1_{A_t\in W}$ belongs to $X$. Choose $H\in W$ homogeneous for $g$ with bit $i$. Then
$$
 B=\{\alpha\in H:\forall t\in[H\cap\alpha]^n\
 f(t^\frown\langle\alpha\rangle)=i\}
$$
belongs to $X$ and is homogeneous for $f$. It is also in $W$.

For the last claim, the external verification uses $\kappa\in j(H)$, $j(H)\cap\kappa=H$ and $g(t)=j(f)(t^\frown\langle\kappa\rangle)$. Every individual tuple here is fixed since its rank is below $\kappa$. Thus $\kappa\in j(B)$. This calculation verifies one universally quantified closure rule on the sets $X,W$ for **all** tuple lengths in the model. The rule mentions no $j$ once written with $W$. It is therefore available in the internal induction. The same observation applies to the two-fiber rule at arity one.

Now take the binary truth colorings of $(L_\kappa,\in)$ for all formulas on increasing tuples of ordinals. Every coloring lies in $X$, since satisfaction was included and all numerical codes belong to $X$. In $L$ choose a sequence of homogeneous members of $W$, one per formula, using the constructible well-order. Their intersection is unbounded in $\kappa$ by the countable-sequence calculation of §2. Thus $L$ has an uncountable set of order indiscernibles for its own $L_\kappa$. By [Jech, Corollary 18.18](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/18-large_cardinals_and_L.pdf#page=12), this implies $0^\#$ inside $L$, which is impossible.

This proves (3). In particular no hull of the indicated form can handle all its own lists using just the answers already coded in the hull. This is an obstruction on a single set of questions, before any global assembly of a measure.

## 4. The exact bound

Say an internal function $b:A\to\lambda$ succeeds if $A\subseteq[\kappa,\lambda)$ is unbounded in $\lambda$ in $M$ and
$$
 \forall\beta\in A\quad r_\beta<b(\beta). \tag{5}
$$
Only the function and domain need to belong to $M$. The assertion of correct coverage refers to the external test.

### 4.1 From any bound to a countable cofinal sequence

First note that **no bound (5) can belong to $L$**. Indeed $\lambda$ is regular there. Pick $\delta\in C$ a limit point of $A$ closed under the bounds from earlier indices. Then $r_\beta<\delta$ for cofinally many $\beta<\delta$, contradicting (3).

For a bound in $M$ we can make the argument without ambient choice. There are only two cases for the cofinality of $\lambda$ in $M$.

- If $\operatorname{cf}^M(\lambda)\le\kappa$, the surjections in §2 along a cofinal sequence give a surjection from $\kappa\times\kappa$ onto $\lambda$, hence from $\kappa$ onto $\lambda$.
- Otherwise $\lambda$ is a regular cardinal in $M$ and equals $(\kappa^+)^M$. Every smaller ordinal already has cardinality at most $\kappa$ by the constructible surjections.

In the second case perform the same closure-point calculation in $M$. Explicitly, start above an arbitrary index. At each step choose a larger member of $C$, above the next available element of $A$ and above all values of $b$ at indices up through the preceding step. Bounds on such initial images follow from regularity. Take the supremum of the $\omega$ steps. It is below $\lambda$, in $C$, a limit of $A$, and closed under $b$ on earlier inputs. This contradicts (3). All choices can be by least ordinal.

In the first case, let $p:\kappa\to\lambda$ be onto. Apply the individual-trace calculation to $e\circ p$ in $M$. Its trace, pushed forward, gives the whole of $U$ as a set of $M$.

In fact **the cofinality must be $\omega$**. Once $U\in M$, the actual code function $r$ belongs to $M$ by (1). Starting at any $\delta_0\in C$, choose recursively
$$
 \delta_{n+1}=\min\{\delta\in C:\delta>\delta_n,\
    \delta>\sup_{\kappa\le\beta\le\delta_n}r_\beta\}.
 \tag{6}
$$
The upper bound at each step exists by (2) and regularity in $L$, even if $\lambda$ has collapsed in $M$. If the supremum of the sequence were below $\lambda$, it would be a member of $C$ closed under all earlier $r_\beta$, contradicting (3). Thus (6) is cofinal.

We have shown that (5), $U\in M$, $\lambda<(\kappa^+)^M$ and $\operatorname{cf}^M(\lambda)=\omega$ are equivalent. The easy converses use $b(\beta)=r_\beta+1$ when $U\in M$, or the surjection calculation when $\lambda$ has collapsed.

### 4.2 Why this is exactly zero sharp

Suppose $U\in M$. Repeat the internal induction of §3.2, this time in $M$ for **all constructible colorings**, with the set $U$ instead of $W$. The required closure under the formation of $g$ is precisely return of individual traces to $L$. For each truth coloring of $L_\kappa$, take the least constructible homogeneous member of $U$. Now the sequence of choices is in $M$ and need not be in $L$. Its intersection $I$ is unbounded in $\kappa$ by §2 and gives order indiscernibles for $L_\kappa$.

Inside $M$ one can apply the indiscernibles theorem in $L[I]$, which has choice. The ordinal $\kappa$ is still regular uncountable there, and the set structure and its satisfaction relation agree. Thus $0^\#$ exists in $L[I]$ and in $M$ by absoluteness of the remarkable well-founded Ehrenfeucht–Mostowski theory. See [Jech, Corollary 18.18 and Lemma 18.19](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/18-large_cardinals_and_L.pdf#page=12).

Conversely, if $0^\#\in M$, reason in $L[0^\#]$ of $M$. The ordinal $(\kappa^+)^M$ is an uncountable cardinal in that inner model. It is inaccessible in $L$ by [Jech, Corollary 18.3](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/18-large_cardinals_and_L.pdf#page=2). In particular it exceeds $(\kappa^+)^L=\lambda$. This completes the equivalence.

The implication from a collapse of $(\kappa^+)^L$ to $0^\#$ here uses the **adjacent shift**. It is not an assertion about arbitrary forcing extensions of $L$.

### 4.3 Candidate lists, including lists of size exactly $\kappa$

Suppose $R\in M$ assigns sets of candidates to the batches $F_\beta$ on an internal unbounded set $A$ and $t_\beta\in R(\beta)$ throughout. Ignore candidates outside $D$. If $0^\#$ is absent then $\lambda=(\kappa^+)^M$ is regular. Form the sets
$$
 B_\beta=\{\xi<\lambda:e(\xi)\in R(\beta)\}.
$$
The set of $\beta\in A$ for which $B_\beta$ is bounded is internal. If it were unbounded, the suprema of the successors of these codes would give a bound (5) on that unbounded subdomain. This was ruled out in §4.1.

Consequently, **for every sufficiently large $\beta$ in $A$, the candidate set contains $\lambda$ distinct constructible strings**, since an unbounded subset of the regular cardinal $\lambda$ has that size. This does not require a well-order of the nonconstructible candidates. In particular an internal assignment with at most $\kappa$ candidates throughout implies $0^\#$. Conversely when $0^\#$ exists the code function and the singleton lists are internal.

The same argument within $L$ using (3) shows that any constructible assignment covering the true strings on its entire unbounded domain has eventually full width as measured in $L$. Even a successful construction must take care which universe is doing the counting.

## 5. A one-sided test with a single image argument

The following version may be easier to try in the finite trials. For $\kappa\le\tau<\lambda$ write
$$
 u(\tau)=\sup_{\kappa\le\beta\le\tau}(r_\beta+1)<\lambda. \tag{7}
$$
For each particular $\tau$, **one** image $j(F_\tau)$ suffices to compute (7). First recover $t_\tau$ using $\kappa$, then use (2) and the original codes to compute all the earlier strings. Even if $u$ is not a set in $M$, this evaluation at one point uses an ordinary formula with ordinary parameters in $N$.

**Search bound criterion.** $0^\#\in M$ if and only if there is a function $g\in M$ on $C$ with
$$
 \kappa\le g(\delta)<\delta,\qquad u(g(\delta))>\delta
 \qquad(\delta\in C). \tag{8}
$$
Equivalently the bound only needs to reach **one** $\beta<\delta$ whose answer code is at least $\delta$. It can leave both $\beta$ and the answer unspecified.

If $0^\#$ exists, $r$ is a set in $M$, so take the first such $\beta$ by (3). Otherwise $\lambda$ is a regular uncountable cardinal in $M$. In the inner model $L[g]$ it remains regular uncountable, $C$ remains club, and the function is regressive there. Here and below a function on ordinals can be coded by a set of ordinals. By pressing down some fiber $g^{-1}(\tau)$ is unbounded. Unboundedness is absolute to $M$. For every $\delta$ on that fiber the *same* $u(\tau)<\lambda$ would have to exceed $\delta$, a contradiction. The use of $L[g]$ avoids any assumption of a stationary pressing-down theorem in bare ZF.

**Stronger failure statement.** Without $0^\#$, every internal regressive proposal has a single value $\tau$ such that it fails at unboundedly many $\delta$ with $g(\delta)=\tau$. With $g\in L$ this conclusion holds without any assumption about $0^\#$ in $M$, by pressing down in $L$. In particular even a proposal that handles arbitrarily many individual cutoffs can be defeated on an entire unbounded fiber with just one computed trace.

This form separates the direction of the two bounds. In (5) the record bounds an answer code from above given a batch. In (8) the record bounds the search for an answer code **above** a given cutoff. The latter guarantee is existential on the answer side and can be checked with one paired input.

### 5.1 A way to allow arbitrarily large lists

There is a more selective use of (8). Suppose a rule in $M$ supplies, at each $\delta\in C$, a family of possible strings for $F_\delta$, including $t_\delta$. Retain only constructible strings consistent on repeated entries. From one such string decode all earlier answers as in (2), without presuming they are correct. Keep the **first** index $\beta\in[\kappa,\delta)$ where the decoded answer has $e$-code at least $\delta$. Discard strings with no such index. Call the set of resulting indices $J_\delta$.

The true string survives by (3), so $J_\delta$ is nonempty. There is no bound here on the size of a list or on the number of candidates giving a particular first index.

**If $0^\#$ is absent, there is a club of $\delta\in C$ on which $J_\delta$ is cofinal in $\delta$.** For suppose the set $S$ of cutoffs with bounded $J_\delta$ were stationary in $M$. There $g(\delta)=\sup J_\delta$ is regressive and satisfies the inequality in (8). The set $S$ is still stationary in $L[S,g]$, since every club there is club in $M$. Pressing down gives an unbounded constant fiber, contradicting (7). Hence a club misses $S$. Intersect it with $C$. This argument only asks for the rule on $C$, and stationarity is computed at the regular $\lambda$ under the no-sharp assumption.

At every $\delta$ on that club with $\operatorname{cf}(\delta)=\kappa$, there must be $\kappa$ distinct first indices. Such cutoffs meet every club by taking a strictly increasing $\kappa$-sequence in the club and its supremum. The same result holds in $L$ for any constructible rule covering all correct strings, independent of the ambient verdict about $0^\#$.

This suggests testing one specific source of ambiguity in a construction with many choices of transport. Can their predicted **first indices** be bounded strictly below $\delta$, even if the strings themselves range over an arbitrarily large set? It suffices to do this on $C$ at cutoffs of cofinality $\kappa$ in the regular case. The conclusion requires an internal family of predictions. External nonuniqueness of transports on its own is not the hypothesis.

## 6. Translation to the DD labels

Use the auxiliary structure $\mathcal H$ in §§4–6 of the stationary partition draft. Write $h$ for its external elementary map, $c_i=h^ic_0$ and $B_i$ for all labels in cells below $c_i$. The sets of $N_i$ are interpreted as internally well-founded representatives from $B_i$ modulo bisimulation. The assumptions used here are the pointwise fixation of $B_0$, the induced maps and the ordinary comprehension assertion with **arbitrary auxiliary parameters**. I do not assume Hu's stronger graph assertion (6.1).

### 6.1 An auxiliary definition on a set gives a subset

For $a\in M$ an auxiliary formula, with arbitrary fixed parameters, selecting some of the elements of $a$ gives a set of $M$. This assertion concerns ordinary auxiliary formulas, with no $h$ on a variable. To see it, take a well-founded representative of $a$ in $B_1$. On its row select the member representatives satisfying the formula, using the interpretation of equality to make the condition invariant. The parameterized row property codes exactly that subclass by a label in $B_1$. The label is well-founded because all its members are. Its class is the desired subset. This applies also to graphs on a prescribed set product. In particular auxiliary parameters outside $M$ may be used to define an internal bound on $\lambda$.

### 6.2 An unbounded family already indexed by old labels would suffice

Suppose an ordinary auxiliary formula with parameters defines a partial function
$$
 q:B_0^m\longrightarrow\lambda
$$
with unbounded range, for a fixed finite $m$. Values here and below are single-valued modulo the set interpretation. **Then $U\in M$.**

Indeed extend this to an auxiliary surjection onto $D$. For a value $\gamma=q(z)>0$, take as further input an old representative of an ordinal $\xi<\kappa$ and output $e(\pi_\gamma(\xi))$. The old segment represents every such ordinal and the range is all of $D$. Call the resulting partial surjection $Q(z,x,A,\vec p)$, writing the fixed parameters as $\vec p$. Include the appropriate segment and domain parameters in this list. This is a formula in the ordinary auxiliary language.

Apply $h$ to the formula with its parameters. At the **same old inputs** $z,x$ the transformed definition with parameters $h\vec p$ gives exactly the class of $j(A)$ in $N$. The reason is pointwise fixation of these inputs and elementarity, including uniqueness modulo the interpreted equality. Thus the following definition on $D$ is ordinary once the two finite parameter tuples have been given.
$$
 A\in U\ \Longleftrightarrow\
 \exists z,x\text{ old}\ \exists A'\,
 \bigl(Q(z,x,A,\vec p)\land Q(z,x,A',h\vec p)
                  \land\kappa\in^{N} A'\bigr). \tag{9}
$$
All quantifiers over sets in (9) abbreviate quantifiers over representatives in the appropriate segments. There is no occurrence of $h$ on a variable. Section 6.1 now gives $U$ as a set in $M$.

The point is that $z$ can consist of **arbitrary lower labels**, including ones that do not represent well-founded sets. No comparison of the size of that entire label space with $\kappa$ is needed.

### 6.3 The bound with old-label witnesses

It suffices to have a single ordinary auxiliary definition, with fixed parameters, of a partial function
$$
 q(\beta,z)<\lambda,\qquad z\in B_0^m,
$$
such that on a cofinal internal domain $A$,
$$
 \forall\beta\in A\quad\exists z\in B_0^m\quad r_\beta<q(\beta,z).
 \tag{10}
$$
The domain $A$ may itself be given by an ordinary auxiliary definition on $\lambda$. There is no need to select the correct old witness uniformly.

If some fiber in $z$ is unbounded in $\lambda$, §6.2 applies with $\beta$ as an additional fixed parameter. Otherwise send $\beta$ to the supremum of the values on its fiber, with default zero for the empty fiber. This graph is ordinary and yields an internal function by §6.1. On $A$ it satisfies (5). This proves the claim. Conversely $0^\#$ gives a code function in $M$ and one can ignore $z$.

If the proposed rule returns a collection of strings indexed by old labels, use the successor of the code of each constructible output and ignore the other outputs. The argument also works if the rule can only supply ordinal bounds, without supplying strings. Allowing multivalued outputs for a fixed $z$ with no bound on their codes would destroy this argument. The single-valued upper bound is what §6.2 uses.

## 7. The remaining finite problem

Here is a way to test (8) in the finite semantics of [Hu, §§5–9](https://hexagonmath.org/pdf/2612.03816v1) and the proposed DD adaptation. It requires one **new paired name per challenge**, with the background segment parameters held fixed. It does not require a graph on the entire domain.

Take names for the segment cutoffs, the codes from §2, $C$ and an ordinary proposed $g$. The ordinary sign must give that $g$ is defined on $C$ and $\kappa\le g(\delta)<\delta$ there. Use a fixed construction of $C$ as in §3.1, verified inside $M$ with the constructible parameters. Consider this counterexample pattern.

1. A name for $\delta\in C$ and a name $x$ representing $F_{g(\delta)}$ in $N_1$.
2. A paired name $y$ for $x$, so in a trial with first columns $S,T=PS$ the labels at the first time obey $Px=y|_{T_0}$.
3. The ordinary auxiliary sign asserting, in $N_2$, that the string $\{\xi<\kappa:\kappa\in y(\xi)\}$ gives a value in (7) **at most** $\delta$. In this formula $y$ denotes its interpreted class. The decoder uses the original $e,\vec\pi,\kappa$ and the original ordinal $g(\delta)$, with no shift applied to those parameters.

To remove any ambiguity about the decoder, take $\tau=g(\delta)$ and use the string to form $W_\tau$ by (2). For each $\kappa\le\beta\le\tau$ form the subset of $\kappa$ whose members are the $\xi$ with $e(\pi_\beta(\xi))\in W_\tau$. Require an $e$-code **strictly below** $\delta$ for every one of these subsets. This is exactly the failure of (8), including at the endpoint. It is a fixed ordinary set formula after supplying $y$. It uses neither an internal truth predicate for the shift nor a bound on the number of lifts of $P$.

**Why this is a legitimate test of failure.** The ordinary signs in the pattern are handled by the earlier record construction. For the single pairing, after any simultaneous action $J$, choose one answer $P'$ with $P'J=JP$ and the required critical point. Then $P'(Jx)=J(Px)$ and slot composition preserves the pairing. Advancing one edge also preserves it. This test has no two independently transported copies of $P$ to identify on a new argument.

If the proposed construction gives an open condition with those background parameters and the correct ordinary assertions, and some fixed trial length rules out the pattern in all its sufficiently high realizations, the resulting structure satisfies (8). Otherwise take an actual failing $\delta$ in the resulting structure, choose a name for the batch and a paired name, and realize the selected signs and pairing together on an arbitrarily long trial. That contradicts the proposed finite exclusion. A proof that no open extension can have the pattern is also sufficient.

Conversely, in any resulting structure without $0^\#$, every such $g$ has an unbounded fiber of failures as in §5. One pair $x,y$ for that fiber works simultaneously for any prescribed finite number of larger failing cutoffs, by collecting the names and requirements. These are failure patterns in the interpreted semantics. They do not count the number of distinct masks in a single lift problem.

**The unresolved step is producing $g$ with this exclusion.** Ordinary comprehension supplies the code of a specified auxiliary definition. It does not turn the pointwise existence of the cutoffs in (3) into a single auxiliary definition selecting them. In particular, choosing the first escaping batch using $j$ separately at every cutoff simply assumes the missing collection. Any construction whose entire proposal is constructible fails by §5.

## 8. Consequence for strength

If the earlier finite interpretation and its uniform verification hold and one proves the new exclusion uniformly for the trials it uses, the resulting target would be
$$
 \mathrm{PA}\vdash
 \mathrm{DD}\ \longrightarrow\
 \mathrm{RFN}^{\mathrm{arith}}_{\Sigma^0_1}
       (\mathrm{ZFC}+\exists\,0^\#).
$$
The reason is that $M$ would contain $0^\#$. Interpret the inner model $L[0^\#]$ there to get choice and the sharp. Its arithmetic is unchanged. The earlier common-realization argument for numerical witnesses would still be necessary.

This is a conditional lower-bound target. The present work establishes the equivalences under the adjacent-model hypotheses and the single-pair test, without proving the missing finite exclusion. It supplies neither a weaker upper bound on DD nor a reversal to LT.
