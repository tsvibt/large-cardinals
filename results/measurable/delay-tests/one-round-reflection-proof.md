> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/one-round-reflection-proof.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# One more round of questions

*An elementary proof of the finite graph equivalences*  
December 23, 2026 · Research draft · No independent review or machine verification

## 1. Result

Let $T_r$ be ZFC plus the existence of at least $r$ distinct measurable cardinals, with $T_0=\mathrm{ZFC}$. For a positive integer $r$ let $P_e(r)$ assert that for every $d\ge3$ there is a graph satisfying the rules on pages 2–3 with $r$ layers and delay $e$. Write $\mathrm{RFN}_1(T)$ for uniform arithmetic $\Sigma^0_1$ reflection, equivalently the assertion that every individual halting claim proved by $T$ is true.

**Theorem.** For each fixed $r\ge1$, the following equivalences are provable in Peano arithmetic, with the usual effective presentations of the theories.

$$
\begin{aligned}
P_0(r)&\ \longleftrightarrow\ \mathrm{RFN}_1(T_0),\\
P_1(r)&\ \longleftrightarrow\ \mathrm{RFN}_1(T_r).
\end{aligned}
$$

The proof below gives the two transformations, including why PA can verify them. It uses the precise finite rules from *How late may a test arrive?* In particular the witnesses required at the next round are demanded only when a next round exists. The tables are arrays on the final vertex set, even when their names appear early.

**Quantitative form.** Given a target-theory proof that a deterministic program is total, one can compute a depth threshold. In every successful graph of depth $d$ above it, each input through $d$ has a genuine successful computation with output less than the number of vertices. Thus, whenever graphs exist at every depth, their minimum size eventually strictly dominates that program.

## The proof in brief

The forward direction produces a proof of each fixed finite existence claim by a different finite expansion of table definitions. Reflection supplies actual graphs.

For the reverse direction interpret a quantifier at stage $i$ as ranging over stage $i+1$. Why should this obey logic? A table for a formula built early enough has a fixed truth value on a fixed tuple. The projection rule makes that value agree with this moving interpretation throughout an interval of stages. This gives time to construct the witnesses to set-theoretic axioms, and it lets us check a Hilbert proof without cut elimination.

The decisive quantifier pattern is $\exists p\,\forall h$. At stage $i$ its witness $p$ must arrive by $i+1$ and must work for every $h$ available at $i+2$.

# 2. The finite test

Use nested finite vertex sets $V_0\subseteq\cdots\subseteq V_d=V$ with an acyclic directed relation $E$ on $V$. Put $C(a)=\{x:xEa\}$. There are nested finite pools $\mathcal R_0\subseteq\cdots\subseteq\mathcal R_d$ of named Boolean tables of positive arity on $V$. Names may be distinct even if arrays agree.

At stage $i<d$, old means in $V_i$ or $\mathcal R_i$, next means in $V_{i+1}$ or $\mathcal R_{i+1}$. Fix outputs once their inputs first coexist. Below, $j\ge i$ in a next-round obligation always means $i\le j<d$. Column equalities and pointwise identities apply on all of $V$.

1. **Columns.** $0,H\in V_0$, $C(0)=\varnothing$ and $0EH$. Distinct old vertices have a next vertex in the symmetric difference of their columns. Every nonempty old column has a next member whose column is disjoint from it.
2. **Adjunction.** Old $a,b$ have a next vertex with column $C(a)\cup\{b\}$, in $C(H)$ if both inputs are in $C(H)$. This last column $C(H)$ is transitive and its members have distinct columns. For old $a\in C(H)$ require $C(a)\subseteq V_{i+1}$. Initial vertices $0,\ldots,d$ lie in $C(H)$ with $C(k)=\{0,\ldots,k-1\}$.
3. **Bounds.** For old $a$ choose next $b$ with $zEyEa\Rightarrow zEb$. For $j\ge i$, if $x\in V_j\setminus C(b)$, some $y\in V_{j+1}$ satisfies $yEx$ and $y\not E a$.
4. **Tables.** Equality and $E$ are initial. Old tables have next tables for complement, intersection at equal arity, and substitution of variables or old vertices into argument slots. Variables can repeat or go unused. The new arity for substitution may be any integer from one through the input arity plus one.
5. **Projection.** For old $R(\bar x,y)$ of arity at least two choose next $B(\bar x)$ with $R(\bar x,y)\Rightarrow B(\bar x)$ globally. For $j\ge i$ and $\bar x$ from $V_j$, a positive $B(\bar x)$ requires some $y\in V_{j+1}$ with $R(\bar x,y)$.
6. **Restriction.** For old $a$ and old unary $R$ there is a next vertex with column $C(a)\cap R$, identifying a table with its positive entries.
7. **Selection.** For old $a$ and old binary $R$ choose next $b$ and next binary $S$, a partial function contained in $R\cap(C(a)\times C(b))$. For $j\ge i$ and $x\in C(a)\cap V_j$, if any $y\in V$ satisfies $R(x,y)$ then some $z\in V_{j+1}$ satisfies $S(x,z)$.

The last two rules, on page 3, are the only ones specific to ultrafilters.

# 3. Recording and sampling

Set $I_0=H$. Include vertices $I_l,u_l$ in $V_0$ for $1\le l\le r$. Write $X_l=C(I_l)$. All $X_0,\ldots,X_r$ are pairwise disjoint.

**8. Record.** For layer $l$ and old binary table $R\in\mathcal R_i$, choose a next vertex $q_{l,R}$ with $C(q_{l,R})\subseteq X_{l-1}$. For each $j\ge i$ and $h\in X_{l-1}\cap V_j$ there is $b\in V_{j+1}$ such that

$$
C(b)=\{x\in X_l:R(h,x)\},\qquad
hE q_{l,R}\ \longleftrightarrow\ bE u_l .
$$

**9. Copy.** For each $0\le i\le d-3$ and layer $l$, choose one $p_{l,i}\in X_l\cap(V_{i+1}\setminus V_i)$ such that for every binary $R\in\mathcal R_i$,

$$
\forall h\in X_{l-1}\cap V_{i+1+e}\quad
R(h,p_{l,i})\ \longleftrightarrow\ hE q_{l,R}.
$$

Only this subscript depends on $e$. All nine tests on supplied finite data are decidable by bounded iterations. Auxiliary lists of choices can be included in the code.

## An ordinary set-theoretic lemma

Suppose $J$ is infinite and $u$ is a set. The following property makes $U=u\cap\mathcal P(X)$ a nonprincipal ultrafilter closed under intersections of at most $|J|$ members. For each family $(A_h\subseteq X)_{h\in J}$ and each $a$, suppose

$$
\exists p\in X\quad p\ne a\quad\land\quad
\forall h\in J\ (p\in A_h\longleftrightarrow A_h\in u).
$$

Indeed, pad any shorter list by repetition. Test $X,\varnothing$, complements, and two sets together with their intersection. The answers must obey the corresponding Boolean rules because one point realizes them together. Test $\{a\}$ while excluding $a$. Finally test a family of large sets together with their intersection. The additional question fits because $J$ is infinite. Conversely, an ultrafilter as stated realizes every such list by intersecting all the selected sides and omitting $a$.

Let $\kappa$ be the least size of a partition of $X$ into sets outside $U$. Singletons give such a partition. Then $|J|<\kappa\le|X|$. A failure of completeness below $\kappa$ would partition $X$ by the first failed membership test, plus the small intersection, using fewer than $\kappa$ parts. Hence pushing $U$ forward along a witnessing partition gives a nonprincipal $\kappa$-complete ultrafilter on $\kappa$. This proves measurability [1].

# 4. From reflection to graphs

Fix the numeral $d$. Work in $T_0$ for $e=0$ and $T_r$ for $e=1$. The vertices will be actual sets and $E$ restricted membership. Take $H$ to be the hereditarily finite sets. Choose pairwise disjoint $I_l$ disjoint from $H$ and free ultrafilters $u_l$ on them.

For delay zero the $I_l$ can all be countably infinite, using Choice. For delay one use increasing measurable sizes $\kappa_l$ and transport their measures to the $I_l$. Thus $|I_{l-1}|<\kappa_l$.

## Constructing one round

Give table names meanings on the entire universe by formulas with set parameters. At this fixed depth the formulas are drawn from a bounded list of shapes. Projection means genuine existential quantification. For each old binary table record

$$
q_{l,R}=\{h\in I_{l-1}:\{x\in I_l:R(h,x)\}\in u_l\}.
$$

Do all closure work on old data. For rule 3 take $b=(\bigcup a)\cup\mathcal P(a)$. For rule 7 use Collection and Choice to select a witness for each eligible member of $a$. Its graph is a set and serves as a new table. Use its range as the bound. Supply witnesses due on every old argument, including for operations chosen earlier. For example, for every old positive projection on an old tuple add an actual witness, even if none has appeared yet. Add all children of the old elements of $H$. Each round adds only finitely many objects.

**No delay.** After closure, insert samples in increasing order of $l$. When choosing the sample for layer $l$, all the indices in $I_{l-1}$ that will be present at the end of this round are known. Later samples belong to disjoint sets. Intersect the finitely many ultrafilter-selected sides of these questions over the finitely many old tables. Omit the finitely many old points. A point remains.

**One round of delay.** For each old table use all of $I_{l-1}$ at once. There are fewer than $\kappa_l$ questions even after taking the finite union over tables. Completeness allows the same choice of a fresh point. This point will work for every future index of those tables.

After $d$ rounds restrict everything to $V_d$. When rule 5 or 7 has a trigger witnessed anywhere in the final graph, it already held in the universe, so the required early witness was supplied. The same observation covers nonempty columns in rule 1. All column identities restrict correctly.

Page 9 gives the uniform proof generator. Reflection applied to these individual existential graph assertions gives $P_e(r)$.

# 5. A finite truth lemma

We now reason about a single finite graph. Use the relational language of membership with equality, variables and named initial vertices. Use $\neg,\land,\exists$ as primitives and expand all abbreviations. A quantifier at stage $i$ ranges over $V_{i+1}$ and evaluates its body at $i+1$. Atomic formulas use the actual graph. Boolean connectives do not change the stage. Write $[A]_i(s)$ for the resulting bit at assignment $s$ from $V_i$.

Fix a finite list of formulas closed under subformulas. Use $m\ge2$ variable slots, enough for all variables appearing, including bound variables. Let $L\ge1$ bound formula syntax-tree sizes after expansion. Put

$$
B=m+4L,\qquad K=d-L.
$$

**Stability lemma.** Each formula $A$ has an $m$-ary table $T_A$ available by stage $B$ such that for $B\le i\le K$ and $s\in V_i^m$,

$$
[A]_i(s)=T_A(s).
$$

In particular the bit for a fixed tuple cannot change anywhere in this interval after that tuple appears.

**Proof.** Lift atomic tables to arity $m$ using dummy slots and substitute variables and constants. Complements and intersections handle the Boolean steps. For $\exists x_k\, A$, substitute into $T_A$ to form the $(m+1)$-ary table $R(s,y)=T_A(s[k:=y])$, then project away $y$. Here $s[k:=y]$ replaces slot $k$ by $y$. This costs two rounds. The stated $B$ is generous.

Prove the equality by induction, with the stronger upper limit $i+\operatorname{qr}(A)\le d$, where $\operatorname{qr}$ is quantifier nesting depth. On any tuple from $V_i$ the projection identity is exact:

$$
T_{\exists x_k A}(s)=1
\quad\Longleftrightarrow\quad
\exists y\in V_{i+1}\ T_A(s[k:=y])=1 .
$$

Right to left uses the global implication in rule 5. Left to right uses its next-round witness. Induction on the body gives the desired moving truth condition. This proves the lemma.

**One useful consequence.** If a universal statement holds at $i$, it controls an argument that first appears at a later stage $k$ in the interval. Move the universal statement to $k-1$ by stability, then instantiate it. Dually, an existential witness first found at stage $k$ suffices for truth at $i$ provided $i<k\le K$. We call this waiting. Stay within the stability interval and leave one round per nested quantifier. Unused variables are immaterial by the recursive definition. One can always fill spare slots with $0$.

# 6. Verifying the set axioms

Use a convenient first-order presentation in the language with $0,H$. Include empty set, Extensionality, Foundation, adjunction and its closure on $H$, transitivity of $H$, $0\in H$, a bound on union and subsets, Separation, Collection, and Choice for disjoint families. Use universal closures for the schemes. The bounds axiom is

$$
\forall a\ \exists b\ \big[
\forall y\in a\,\forall z\in y\ (z\in b)
\ \land\ \forall x\ (x\subseteq a\to x\in b)\big].
$$

This presentation proves ZFC by fixed derivations. Adjunction gives pairing, and $H$ is inductive. Separation on the bound gives Union and Power Set. Collection and Separation give Replacement. Disjointify a family by tagging each element with its source set to derive ordinary Choice.

Check each axiom at stage $B$, with enough room as on page 8. In the following checks $j$ is the stage after its universal parameters are chosen.

**Elementary axioms.** The graph identities for $0,H$ hold globally. A witness in the symmetric difference supplied by rule 1 refutes equality of the columns of any distinct pair. Its disjoint member proves Foundation whenever nonemptiness holds. Adjunction is exact on the full graph. Rule 3 proves the bounds axiom. When $x$ lies outside the bound, the next-round difference witness refutes $x\subseteq a$ at the required stage.

**Separation.** For a matrix $A(x,\bar t)$ specialize the table on page 5 at the chosen parameters and unused slots. This gives a unary table at $j+1$. Restrict it to $a$ at $j+2$. Its column satisfies the required biconditional by the truth lemma. Wait to use the resulting witness to the existential, then transfer back.

**Collection.** Use the scheme

$$
\forall a\,\forall\bar t\ \exists b\ \forall x\in a\
\big(\exists y\, A(x,y,\bar t)\to\exists y\in b\, A(x,y,\bar t)\big).
$$

Obtain the binary table for the matrix by $j+1$, and apply selection by $j+2$. For an eligible $x$ at the next universal test, any positive antecedent supplies a true table entry. Rule 7 gives a selected witness in the bound by the next round. Its entry makes the body true by the lemma. Again waiting justifies the original existential.

**Choice.** Its verification is given separately on page 7 because a projected range might otherwise seem to contain a value from an unseen source.

# 7. Choice and the delayed axiom

**Choice.** For a disjoint family $a$ we need a set meeting each nonempty member exactly once. Use the sentence $\forall a\,(\operatorname{Disj}(a)\to\exists c\,\operatorname{Trans}(c,a))$ with the evident membership formulas.

Choose $a$ at stage $j$ with disjointness true. Use rule 7 on $R(x,y)$ meaning $yEx$, obtaining a partial function $S$ and a bound $b$. Transpose $S$, project and restrict the resulting range table to $b$ to obtain $c$ by $j+4$. Wait until then to verify the transversal claim.

For an early test $xEa$, if $x$ is nonempty, selection gives $S(x,z)$ for some $z$ in the next round. Then $zEb$ and the projection includes $z$, so $zEc$. Conversely any tested $yEx$ with $yEc$ gives a positive range bit. Projection supplies a source $w$ one round later with $S(w,y)$. Thus $wEa$ and $yEw$. By stability we may instantiate the original disjointness with $x,w,y$ after all three are present. It gives $w=x$. Every tested common member therefore comes from $S(x,-)$, proving uniqueness. This uses only a fixed number of additional rounds.

## The single axiom used for each delayed layer

Let $R_F(h,x)$ be the ordinary membership formula saying that the ordered pair of $h,x$ belongs to $F$. Include a sentence for each $l$ with $J=I_{l-1}$, $X=I_l$, $u=u_l$:

$$
\begin{aligned}
\forall F\,\forall a\;\exists p\in X\ \big[&p\ne a\ \land\ \forall h\in J\ \exists b\\
&\big(\forall x\,(x\in b\leftrightarrow (x\in X\land R_F(h,x)))\\
&\qquad\land\ (p\in b\leftrightarrow b\in u)\big)\big].
\end{aligned}
$$

After $F,a$ arrive, specialize the table for $R_F$ and wait until stage $i$ when it is old. Use that round's sample. It differs from $a$ by freshness. The universal $h$ now ranges over $V_{i+2}$. The delay-one identity applies to every such eligible $h$. Rule 8 supplies $b$ by $i+3$. Its exact column identity and the truth lemma verify the universal $x$ at $i+4$. Waiting transfers the result back. The delay-zero rule stops a round too soon for this argument.

Inside ordinary set theory take $F$ to code any indexed family by its incidence pairs. The lemma on page 3 applies, since $H$ is infinite. It yields $|I_{l-1}|<\kappa_l\le|I_l|$ successively. This first-order theory therefore proves $T_r$. It suffices to add the sample sentences and the indicated constants to the background theory. The existence of the measurable cardinals follows by ordinary first-order deductions there. We do not invoke the infinite lemma in the ambient finite graph. For zero delay use only page 6 and Choice.


# 8. Soundness for one proof

Take a Hilbert proof from the closed axioms on pages 6–7. Use propositional tautologies, equality and substitution axioms, universal instantiation and distribution, modus ponens and universal generalization. There are no function symbols. Definitional notation is eliminated first, with bound variables renamed to avoid capture. The only terms are variables and initial constants.

Let $h$ be the maximum number of generalizations along a dependency path. Take $m,L,B,K$ as on page 5 for the whole proof, including the expanded axioms, their matrices and any needed constituent formulas. A sufficient depth is

$$
d\ \ge\ B+h+3L+30 .
$$

Here is the accounting for the closed premises. Start at $B$. A parameter prefix costs at most $L$. An extra wait of at most four rounds constructs any needed witness, table or range. Checking the remaining formula uses at most $L$ further rounds. For Choice, instantiate disjointness as $\forall x,w,y\,[(xEa\land wEa\land yEx\land yEw)\to x=w]$. The additional source witness and this re-instantiation together take at most four rounds. Thus all assignments used to verify the premises are within $B+2L+10\le K$. Every sampling round has at least three rounds remaining.

**Proof invariant.** A line of generalization height $g$ holds at every stage from $B$ through $B+h-g$, on all assignments then available.

* Closed nonlogical axioms hold at $B$ by the preceding checks, then throughout the interval by stability.
* Propositional axioms use the ordinary Boolean truth functions. Equality is identity. Capture-free substitution commutes with moving evaluation by induction, because the domains at each nesting depth depend only on that depth and the starting stage.
* For $\forall x\,A\to A[t/x]$, the value of the term $t$ is already available. Evaluate the body one round later, then use stability. For $\forall x(A\to D)\to(A\to\forall x D)$, with $x$ absent from the free variables of $A$, truth of $A$ persists for the next round independently of $x$. This verifies distribution.
* Modus ponens operates at a single stage. Generalization at $i$ asks for the premise on every assignment at $i+1$, precisely the extra stage reserved by the invariant.

The conclusion holds at $B$. In particular, this checks arbitrary intermediate formulas of the proof without a cut-elimination argument. The full finite graph never needs to satisfy the ordinary axioms of an infinite universe.

# 9. Uniformly producing the forward proofs

One cannot appeal to a single truth predicate for arbitrary definitions over the universe. The following construction makes the uniformity needed on page 4 explicit.

**Descriptors.** Give a name a finite expression with parameters that are actual sets. Leaves are equality, membership, or a binary relation coded by a set of ordered pairs. The latter is used for a selected graph. Constructors are Boolean operations, substitutions with a finite argument map, and projection. A descriptor first produced by round $i$ has height at most $i$. Carried names keep their descriptors. Distinct names may use the same descriptor.

**A proof with a predicate letter.** In the language of the target theory add a temporary predicate $D(t,s)$ for evaluation of the descriptor $t$ at a finite tuple $s$. Permit the usual set schemes for formulas involving $D$. Assume just the finitely many recursion clauses for valid descriptors up to height $n$, universally over parameter values and arities. Projection uses $\exists y\,D(t,s^\frown y)$ for the child descriptor. Suppose $n\ge3$.

There is one fixed proof in this language of graph existence at depth $n$. Use the construction of page 4 by induction on the round. Store finite sets of vertices and names, the descriptor attached to each name, the previously chosen outputs and the samples. For each finite list of tasks, use Collection and finite choice to discharge the tasks. Rule 7 also uses Collection and Choice on the possibly infinite source set. Its selected graph is a leaf, so there is no extra height cost. Require the selected sides for old tables on all indices in the delayed case, and on the frozen finite list in the other case. Every assertion here is an ordinary formula using $D$. The proof invokes only finitely many set scheme instances.

**Removing the letter.** For each numeral $n$ build a formula $D_n$ by syntactic recursion. $D_0$ evaluates leaves. $D_{k+1}$ evaluates leaves directly and each constructor using $D_k$ on its children. Generate proofs that $D_{k+1}$ and $D_k$ agree through height $k$. The base is the leaf case. For the step, split by root constructor and use the preceding agreement on the children, including under the existential in projection.

This agreement gives all the recursion clauses with $D_n$ itself on both sides up to height $n$. Substitute $D_n$ and the numeral for $n$ into the fixed proof. Each expanded scheme line is an ordinary target-theory instance. Thus PA verifies a proof generator for every fixed depth. It never asserts that the target theory has one uniform predicate for all heights.

# 10. Extracting real witnesses

A finite directed acyclic graph with distinct child sets on the transitive column $C(H)$ collapses there to an actual transitive family of hereditarily finite sets. Recursively send $x$ to the set of images of its children. Induction on maximum height proves injectivity using distinct child sets. Equivalently, use the integer codes $\sum_{yEx}2^{\mathrm{code}(y)}$ on this column.

**Bounded absoluteness.** If the free arguments of a bounded set formula belong to $C(H)$ and are available at a stage with enough rounds remaining, moving truth equals ordinary truth on their collapses. Indeed every member of a bounding object appears by the next stage by rule 2 and is again in $C(H)$. Apply induction to the body. The initial ordinals collapse to their actual values.

For specificity let $N_0(t)$ test emptiness, and put
$$
N_{k+1}(t)\equiv\exists s\in t\,[N_k(s)\land
(\forall z\in t\,(z\in s\lor z=s))\land(\forall z\in s\,z\in t)].
$$
This bounded test says $t$ is exactly the ordinal $k+1$.

Fix a universal deterministic counter machine. Halting on input $k$ can be written as the existence of a finite tuple of hereditarily finite sets satisfying a bounded set formula. Use a finite ordinal for time and finite ordinals for the register values. Include the configuration graph, its component objects and auxiliary finite domains among the witnesses. Quantify over times, entries and components inside these supplied sets. Check totality and uniqueness of the entries on the time domain, the initial configuration, successive steps and final halt. Check finite ordinals by ordinality and the absence of nonzero limit ordinals at or below the proposed ordinal. These are bounded checks. No unbounded correctness assertion is part of the certificate.

Inside the theory of pages 6–7, all hereditarily finite sets belong to $H$ by induction and adjunction. Hence a target-theory proof of this halt gives a proof asking for those witnesses as elements of $H$. Use a conclusion $\forall t\in H\,[N_k(t)\to\exists\bar w\in H\,\delta(t,\bar w)]$, with $\delta$ the bounded check. Test it at initial vertex $k$ using $d\ge k$.

By page 8 a sufficiently deep graph validates that proof. The existential block supplies witnesses in $C(H)$. Bounded absoluteness gives a genuine computation. The same argument for a totality proof uses a variable input and the bounded finite-ordinal test. Every starting number through $d$ works in the same graph. A successful output ordinal $y$ has $y$ distinct children, whence $y<|V|$.

## Formal scope

The graph test, evaluations, collapse, depth bound and proof transformations admit primitive recursive implementations. The background axiom translations are fixed derivations and scheme substitutions. The inductions on pages 5, 8 and 9 are on finite codes. For uniform reflection it suffices to use the fixed universal machine and the standard effective conversion of existential arithmetic into halting. These arguments are available in PA. The argument is a paper proof of formalizability. It has not been checked in a proof assistant.

# 11. Consequences and checks

**Putting the implications together.** Let $T$ denote $T_0$ for delay zero and $T_r$ for delay one. Write $F_e(r,d)$ for existence of a graph, with all finite choices included in its witness. Pages 4 and 9 give, uniformly for $d\ge3$,

$$
\mathrm{PA}\vdash
\forall d\ge3\ \mathrm{Pr}_{T}(\ulcorner \widehat{F_e(r,\dot d)}\urcorner).
$$

The hat means translation of arithmetic into set theory and the dot means numeral substitution on codes. Apply $\mathrm{RFN}_1(T)$ to obtain $P_e(r)$.

Conversely, pages 5–8 and 10 give a computable bound $N(\pi,k)$ from a proof $\pi$ of a halt on input $k$, allowing for translation and the initial numeral. PA verifies that a successful graph at depth $N(\pi,k)$ supplies the halt. Therefore $P_e(r)$ gives $\mathrm{RFN}_1(T)$. Neither direction assumes that either side is true.

**A check on the separation.** For one layer, ZFC plus a measurable proves $P_0(1)$, since the rank up to a measurable is a transitive model of ZFC with the actual natural numbers. If consistent, the same theory cannot prove $P_1(1)$, since this would give its own consistency. This compares the two tests without presuming there really is a measurable cardinal.

**Why the timing matters.** A free ultrafilter on a countable set rejects all singleton questions. At delay zero a fresh sample can dodge the finitely many indexed singletons already tested. At delay one the prepared family can expose the index of that very sample by projection. In contrast, allowing a new table to depend on the sample would be too strong. It could use the sample's singleton as a constant row regardless of the size of the point set.

**Scope.** The graph closure rules implement substantial set theory. The theorem calibrates the extra round on that fixed background. It does not derive those background rules from a simpler algebraic law.

## References

1. [Jech, *Set Theory*, chapter 10](https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/10-measurable_cardinals.pdf). The least-cardinal argument for countably complete ultrafilters.
2. [Quinsey, *Some Problems in Logic*, chapters I–II](https://arxiv.org/abs/1904.10540). Background on staged finite witnesses and reflection.
3. [Hu, *Classical Laver tables and the Wholeness Axiom*](https://hexagonmath.org/2612.03816v1). Motivation for the witness and domination questions. The graph theorem and proof given here are separate from these references.
