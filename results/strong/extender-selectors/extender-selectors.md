> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/extender-selectors.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# One selector, two selectors, and a color

Research draft · 24 December 2026

**Question.** Can the extra power of an extender over a normal measure appear as a short rule about choices that remain compatible as new questions arise?

**Result of this investigation.** I get a proposed characterization of three large-cardinal properties by the same copying rule. The difference between one and two simultaneous rows is especially interesting. I give proofs at the level of ZFC in §§2–6. In §§7–9 I give a finite graph and matrix version and a proposed transfer to uniform arithmetic reflection. This last step needs a separate formal audit. The construction still uses considerable machinery to generate the questions. I have not established novelty.

| Local requirement | Proposed infinite characterization | Target of the finite statement |
|---|---|---|
| One selector | Strong unfoldability | Arithmetic $\Sigma^0_1$ reflection for ZFC + a strongly unfoldable cardinal |
| Two selectors sharing the copy | Strongness | The same reflection for ZFC + a strong cardinal |
| Two selectors preserving an arbitrary color, below a common bound | Woodinness of the bound | The same reflection for ZFC + a Woodin cardinal |

Here “strong” has its usual large-cardinal meaning. A single strong cardinal is the central target. None of these three rows uses a scheme of increasing degrees of hugeness.

## 1. Prior art and what it changes

I compared the [Mitchell-order draft](../../measurable/first-matches/first-matches.md) and [previous literature survey](../../../literature/first-matches/first-matches-literature.md) against work on concrete incompleteness, coherent ultrapowers, extender normality, small models, algebraic extensions and structural reflection. The closest matches are below.

### Finite statements and arithmetic

* [Harvey Friedman, Set Equation Tower Theory 3, FOM 406](https://www.fomarchive.ugent.be/2010-March/014488.html), §§1 and 3. A finite tower codes partial self-embeddings. The announced lower and upper consistency bounds in Theorem 3.2 involve a Ramsey and a measurable, respectively. [FOM 385](https://fomarchive.ugent.be/2010-January/014281.html) announces finite greedy clique statements at the separate finite-huge consistency level. Both are important precedents for the program. I have not verified the announced proofs.
* [Friedman, Turing Degrees/4, FOM 105](https://fomarchive.ugent.be/2001-April/004878.html), §5, Proposition 5.1 and Theorem 5.2. The Woodin claim concerns contractions of infinite sequences of degrees. The post explicitly gives the second-order complexity. This is a nearby strength result with an infinite witness.
* [Quinsey, *Some Problems in Logic*, Chapter II, Corollary 2.6](https://arxiv.org/pdf/1904.10540), attributes the core correspondence of fulfilment with reflection to Kripke. This is very close to the logic in §§7–9. The simple possibility of converting a fixed formal theory to a finite search is old. The selector characterization must carry the mathematical interest.
* [Van Name, *Generalizations of Laver tables*, §§9.1–9.2 and Problem 10.2](https://arxiv.org/pdf/1812.02761) and [Hu, *Classical Laver tables and the Wholeness Axiom*, §§3–4 and Theorem A](https://hexagonmath.org/pdf/2612.03816v1) cover a different route via iteration of application. Here there is no requirement that even the second image of the critical point be visible.

### What counts as an extender?

* [D. A. Martin, *Determinacy of Infinitely Long Games*, §6.1, Lemmas 6.1.2 and 6.1.4–5](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf). His normality clause is the closest analogue of the earlier Mitchell fibre trick. A function of several coordinates returning something below one coordinate can be read as a new, consistently named coordinate. His countable completeness clause realizes a whole sequence of requests jointly. The latter is equivalent to well-foundedness under the other hypotheses. Three agreeing tests do not supply it.
* [T. M. Wilson, *The large cardinal strength of Weak Vopěnka's Principle*, Definition 2.2, Remark 2.3 and Lemma 2.6](https://arxiv.org/pdf/1907.00284). Boolean operations, inverse projections, bounded projection and preservation of well-foundedness reconstruct a genuine embedding. The proof explicitly uses seeds indexed by objects of a transitive set. In the construction below, a selector can answer a bounded projection by actually picking its witness. A single seed coding a sequence supplies the separate well-foundedness argument.
* [Audrito and Steila, *Generic Large Cardinals and Systems of Filters*](https://arxiv.org/abs/1511.05326), also [Audrito's thesis §5.1](https://www.logicatorino.altervista.org/matteo_viale/audrito-phd-thesis.pdf). Their domains consist of restrictions of collapse maps. Fineness, coherence, and the guessing of regressive values are close to what a copy does here. [Cox, *On the universality of the nonstationary ideal*, Lemma 2.14 and Theorem 4.2](https://arxiv.org/pdf/1704.05791) is a warning against overshooting. Requiring short extenders of unbounded lengths to be canonical projections of the nonstationary ideal characterizes supercompactness. I only request closure under specified operations from one seed.
* [Bagaria and Goldberg, *Reflecting measures*, §5](https://math.berkeley.edu/~goldberg/Papers/ReflectingMeasures.pdf). Their combinatorial characterization of higher strongness adds concentration on specified correct ordinals to the ordinary extender clauses. Theorem 5.6 has a correctness assumption on the target ordinal. This is relevant to coloring. It still quantifies over an infinite system of measures.

### Why compare just two rows?

* [Friedman, *Working with Nonstandard Models*, Theorems 1.3–1.4](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/Balt073103-21hprsq.pdf) is particularly close. He identifies the first measurable as the threshold above which every algebra admits a proper extension preserving the isomorphism types of finitely generated subalgebras. The extension there may be chosen freely. Here a whole rank must be accommodated, two structural operations are preassigned, the copy must fix old points it encounters, and the same row extension must work with every partner. Finitely generated subalgebras in both arguments can be infinite.
* [Boney, *Definable Coherent Ultrapowers and Elementary Extensions*, §§2–3](https://people.math.harvard.edu/~wboney/papers/BoneyDefCohUlt.pdf) separates the elementary-extension content of coherent ultrafilters from normality and well-foundedness. [Forti, *A simple algebraic characterization of nonstandard extensions*](https://arxiv.org/abs/1101.0548) treats extensions of unary functions and the role of joint representations. These precedents make a many-function extension unsurprising. Section 4 below explains why two selectors can bind arbitrarily many decisions together.
* [Bagaria and Lücke, *Patterns of Structural Reflection*, Definitions 1.21 and 1.29, Theorems 1.22, 1.28 and 1.30](https://www.math.uni-hamburg.de/home/luecke/publications/patterns.pdf) give the closest hierarchy comparison. For the first occurrence at the indicated definability level, testing substructures of size at most $\kappa$ gives strong unfoldability, while testing the whole product gives strongness. There are limit-cardinal qualifications in their pointwise statements. Our proposed local versus global distinction is implemented by changing the number of rows sharing one copy.
* [Lücke, *Strong unfoldability, shrewdness and combinatorial consequences*, Definition 1.1](https://www.math.uni-hamburg.de/en/personen/luecke/publications/sunf_shrewd.pdf) supplies the precise small-model definition used below. [Boney and Osinski, *Model-theoretic characterizations of large cardinals (Re)²visited*, §3](https://arxiv.org/pdf/2505.15574) give characterizations via Henkin compactness for sort logic. Their witnesses and languages are infinitary.

**Search boundary.** I did not find a finite selector-copying statement with a proved arithmetic calibration for a strong or a Woodin cardinal. I looked for the exact operation and for the mechanisms above, including indexed arXiv full text, author manuscripts and the FOM archive. This does not exclude differently presented results, unpublished work or inaccessible articles. I would claim no priority for the realization of countable tests, extender reconstruction, the local/global distinction, or the arithmetic transfer method.

## 2. The short rule

For transitive sets $S\subseteq T$ use the two operations

$$
 a+b=a\cup\{b\},\qquad
 a[b]=\text{the unique }z\text{ with }\langle b,z\rangle\in a,
$$

with value $\varnothing$ if there is no unique answer. Use Kuratowski pairs. A **selector** on $S$ chooses one member of each nonempty $x\in S$ and sends $\varnothing$ to $\varnothing$. Write $\mathrm{Sel}(S)$ for the set of selectors.

Choose, **once**, a table assigning a selector $\widehat f$ on $T$ to each selector $f$ on $S$. For every starting point $t\in T$ and any $d$ rows $f_1,\ldots,f_d$, require an injection $p:D\to S$ with

1. $\varnothing,t\in D\subseteq T$, and $p(x)=x$ on $D\cap S$.
2. $D$ is closed under $+$, lookup, and the chosen $\widehat f_i$.
3. On $D$,
   $$
   p(a+b)=p(a)+p(b),\qquad
   p(a[b])=p(a)[p(b)],\qquad
   p(\widehat f_i(a))=f_i(p(a)).
   $$

Rows may repeat. The rule itself forces the target selector to extend the old one. Start at any old point and use transitivity to see that its selected member is old and hence fixed. In the colored version also require $x\in A\iff p(x)\in A$ for $x\in D$. Allowing a larger $D$ than the generated closure makes no difference, by restriction. The generated closure is countable. We ask for a map on one common domain for the selected rows. A separate map for each row would leave the one-row condition unchanged.

For inaccessible $\kappa$ put $S=V_\kappa$. Write $C_d(\kappa)$ if the rule works for arbitrarily large limit ranks $T=V_\theta$. Equivalently one can ask, for every set $u$, for some transitive, adjunction-closed $T$ containing $u$ and $S$ as elements. The converse proof only needs every prescribed rank included as a subset. For this equivalence see the proof below, since arbitrary selectors need not restrict to arbitrary nontransitive sets.

**An equivalent way to visualize the test.** In parallel start with $(\varnothing,\varnothing)$ and $(t,s)$, where $s$ is a proposed answer in $S$. Close under componentwise adjunction, lookup and the chosen pairs of rows $(\widehat f_i,f_i)$. Require that equality in either coordinate always implies equality in the other, and that every pair whose first entry lies in $S$ has identical entries. If closure never violates these rules the generated pairs are exactly the graph of a suitable injection. Thus one can ask for a single answer $s$ that survives every subsequent computation. In the other direction any copy gives such an $s=p(t)$.

For example, take $t$ to be a list of arbitrarily chosen seeds. The answer $s$ then has to supply their small counterparts compatibly on every lookup. The arithmetic version in §7 uses named domains to ensure that all computations of the interpreted universe are covered.

**Claims in ZFC.**

$$
\begin{aligned}
 C_1(\kappa)&\iff \kappa\text{ is strongly unfoldable},\\
 C_2(\kappa)&\iff \kappa\text{ is strong}.
\end{aligned}
$$

For inaccessible $\delta$, require that for each $A\subseteq V_\delta$ there be an inaccessible $\kappa<\delta$ with the colored two-row rule at arbitrarily high limit ranks below $\delta$. This is equivalent to $\delta$ being Woodin. Equivalently use the container formulation with $u,T\in V_\delta$. No single $\kappa$ is fixed across colors.

## 3. Why a large cardinal supplies the table

**Strong.** For a desired limit $\theta>\kappa$, choose an elementary $j:V\to M$ with critical point $\kappa$, $j(\kappa)>\theta$ and $V_{\theta+\omega}\subseteq M$. The excess is harmless since strongness is available at every height. Take $\widehat f=j(f)\restriction T$. Outputs stay in $T$ by transitivity. The table is a set, using an embedding supplied by a set extender.

Close a seed under the requested operations. Enumerate the resulting countable domain without repetitions, using a finite or countable index set. Record the tables of the operations on these indices, and label each old index with the actual element of $S$ it denotes. These data are fixed by $j$ since $\kappa$ is regular uncountable. In $M$ the original enumeration realizes this diagram with $j(f_i)$ on $j(S)$ and the prescribed old values. By elementarity there is a realization in $S$ using the original $f_i$. This gives $p$. The same reasoning handles any fixed finite number of rows.

**Strongly unfoldable.** For one $f$ choose a transitive $\kappa$-model $M_0$ containing $\kappa,S,f$, of size $\kappa$ and closed under sequences of length $<\kappa$. Obtain it by closing an elementary submodel of a sufficiently large $H_\chi$ and collapsing, including the transitive closure of the parameters. Strong unfoldability gives $j:M_0\to N$ reaching beyond $\theta+\omega$ with that rank in $N$. Use $j(f)\restriction T$.

The enumeration of the generated domain lives in $N$ since the rank bound has slack. The seed need not be in $M_0$. Only the countable diagram and the old labels must be there, and closure gives this. They are fixed by $j$. The realization in $N$ transfers back to $M_0$. Choose one working extension for each $f$ by Choice. This argument does not make separately selected extensions compatible.

**Woodin.** Use the standard characterization by $A$-strongness below $\delta$ (Wilson, §1). Take enough height to have the specified rank and agreement of $j(A\cap S)$ with $A$ there. Include the color of each index in the countable diagram. All ranks used can still be chosen below $\delta$.

## 4. How two rows recover an extender

Here are the details responsible for the strength of the rule. They also specify the limits of the argument if one simplifies it.

**Packing requests.** Fix a limit $\lambda>\kappa$ and request $T$ containing $V_{\lambda+\omega}$ as a subset. Use seeds from $Y=V_\lambda$. Any countable list of such seeds can be included in one copy. Start at the graph of the list, which belongs to $T$. Every natural index can be produced from zero by $a\mapsto a+a$, and lookup retrieves each entry. A copy preserves membership among its elements since $b\in a$ iff $a+b=a$, and $p$ is injective. It also preserves any fixed finite tuple coding built by adjunction. Extra constants from $S$ can be included in the list and are then fixed.

**Making one selector do many jobs.** Given an old label $i\in S$, a finite tuple $\vec a$ and a set $b$, put
$$
 m=\langle i,\langle\operatorname{code}(\vec a),b\rangle\rangle,\qquad
 B(i,\vec a,b)=b\cup\{m\}.
$$
Use a finite injective tuple code including length. The marker has rank strictly above the rank of $b$, so it is the unique highest-rank member. Decoding it recovers all inputs. No two different requests conflict. Every copy containing the inputs preserves the construction. In $S$ any collection of at most $\kappa$ differently labelled instructions can thus be implemented by one selector.

* For a relation $R\subseteq S^l$ put $b=2=\{0,1\}$ and return its characteristic bit on $\vec a$.
* For a function $g:S^l\to V$, take the last input as the separate bound $b$. On the designated label and inputs return $g(\vec a)$ if it belongs to $b$, and the marker otherwise. Only a set function is needed. For tuple lengths or inputs outside the specified instructions choose arbitrary members.

For each relation use its own dedicated selector and standard label. At target tuple $\vec a$ the extended selector returns a bit. Indeed, in a copy containing the inputs and both bits the output maps to a bit, and injectivity plus fixation excludes every other output. Denote the bit by $e(R,\vec a)$.

**The two-row step.** Given a countable list $(R_n,\vec a_n)$, pack all the $R_n$ into one additional selector $g$ at labels $n$. For each $n$ compare $g$ to the dedicated selector for $R_n$ using a joint copy containing $\vec a_n$ and the two labels. Both calls on the small side read the same tuple and give the same bit. So their target answers agree, independently of the copy. Now take one copy of $g$ containing all the tuples and labels at once. We obtain

$$
 R_n(p\vec a_n)\iff e(R_n,\vec a_n)=1
 \quad\text{for every }n.
 \tag{*}
$$

The copy can also contain any extra countable list of seeds. We may include a bounded witness instruction in $g$ alongside the bit instructions. The use of two rows was only to make the packed answers agree with the already fixed answers. This is why the number two is sufficient.

**Coherence.** Put $U_{\vec a}=\{R:e(R,\vec a)=1\}$ at each finite tuple from $Y$, using relations of its arity. Simultaneous finite realization proves the Boolean laws, including the empty and full relations. Apply (*) to a relation on a subtuple and its pullback to a larger tuple to get equality of the answers. This works for permutations and repetitions as well. For any countable list of accepted predicates, (*) gives one assignment satisfying them all. In particular each individual ultrafilter is countably complete.

**Normality.** Suppose the accepted relation on $(\vec a,b)$ says $g(\vec x)\in y$, for $b\in Y$. In a packed selector include both this bit and the corresponding bounded witness instruction. Let its target answer on $B(i,\vec a,b)$ be $c$. In a copy of the packed row the bit is true, so its answer is $g(p\vec a)\in p(b)$. The marker cannot be the target answer, since its image is the small marker, outside $p(b)$. Hence $c\in b$, in particular $c\in Y$.

Now jointly copy that same packed row and the dedicated bit row for $g(\vec x)=z$ at $(\vec a,c)$. The packed bit is still true, the witness is still $c$, and the equality bit must be true. Thus an actual old seed $c$ represents the value. This is the extender analogue of testing the fibre at the returned value in the Mitchell draft. It uses a new coordinate depending on earlier ones.

**Reconstruction.** Form terms $[g,\vec a]$ with $g:S^l\to V$ a set function. Compare terms by equality and membership on the combined support using the corresponding $U$. Coherence gives the usual directed ultrapower. Łoś's induction uses Boolean laws and choice of witnesses on a set of inputs, with Collection before Choice for unbounded witnesses. The constant terms give an elementary map. An infinite descending membership chain would give countably many accepted adjacent comparisons, contradicting Foundation by (*). The quotient is set-like. Below $[g,\vec a]$, representatives on enlarged supports can be changed on a small set to range in $\bigcup\operatorname{ran}(g)\cup\{\varnothing\}$, leaving just a set of possibilities. These are also the usual ingredients of Wilson's Lemma 2.6.

Let $s_b=[\mathrm{id},b]$. Membership of these terms is exactly membership on $Y$ by the copies. Normality says that the predecessors of $s_b$ are precisely $s_c$ for $c\in b$. After transitive collapse, $s_b=b$ by induction. For $b\in S$ it is the constant term for $b$. All seeds belong to $j(S)=V_{j(\kappa)}^M$, so $V_\lambda\subseteq M$ and $j(\kappa)\ge\lambda$. Choosing $\lambda$ above the desired height gives strict movement, and all smaller ordinals are fixed. This proves strongness. The resulting strong embedding supplies a fresh table supporting arbitrary countable families of rows at once. In §3 simply include countably many operation tables in the diagram and use the fact that the embedding fixes the indexing naturals. In the colored case apply (*) to $A\cap S$ at each seed to obtain exactly the required predicate agreement. For a fixed color, the same $\kappa$ works at every requested height below $\delta$.

## 5. Why the one-row converse is different

Fix a transitive $\kappa$-model $M_0$ as in Lücke's Definition 1.1. It contains every element of $S$ by closure, transitivity and inaccessibility. We work externally in $V$. Choose Skolem operations for the set structure $(M_0,\in)$ externally, so no internal global well-order or internal full power set is needed.

Take the family of finite-arity functions $S^l\to M_0$ generated by projections and constants from $M_0$ under those operations, substitutions and variable changes. It has size at most $\kappa$. Include the truth relations for every formula applied pointwise to such functions, in particular the equality and membership comparisons. Supply the bounded witness instructions for each generated function. **All of this fits in one selector**, using distinct labels in $S$.

Use its one extension to decide all these bits. A single copy containing the supports and labels realizes every countable sublist. Boolean laws and coherence follow as before, on this collection of relations. Form the corresponding term structure. The truth lemma for existential formulas follows from closure under the external Skolem choices. Its constant map is elementary on $M_0$. The descending-chain proof and the bounded witness argument use only this same selector. For the latter, the test $g(\vec x)=z$ is available because projections are in the family. The quotient is a set, and its collapse contains $V_\lambda$.

For movement there is a useful subtlety. It would be unjustified to suppose $p(\beta)$ is an ordinal whenever $\beta$ is one. Instead, in the transitive collapse the seed $s_\beta$ is the actual $\beta$, by normality. Thus it satisfies the absolute formula for ordinalhood. On every small input $x\in S$, $M_0$ satisfies $\mathrm{Ord}(x)\Rightarrow x\in\kappa$. The truth lemma applied to this implication at the seed now gives $\beta\in j(\kappa)$. This works for all $\beta<\lambda$, while all ordinals below $\kappa$ are fixed. This proves the proposed one-row characterization.

This argument also illustrates why the labels are essential. One selector can pack the tests of an entire structure of size $\kappa$. The full set of predicates on $S$ has size $2^\kappa$. Two-at-a-time comparison removes that restriction without asking for a common copy of all rows.

## 6. Two small checks and a failure mode

1. If choices on $T$ may be made *after* seeing the second row, the proof of (*) fails. The bit assigned to a dedicated test may change with the packed row. The quantifier order must fix all extensions before the challenges.
2. If copies need only contain finitely many prescribed coordinates and there is no way to read a list, the descending-chain proof fails. A list indexed by the ordinary naturals is supplied by a single vertex and read with operations already in the rule. In a finite sample those reads are only demanded as far as the stages reach.
3. Literal finite transitive sets cannot play the roles of $S,T$. Inductively every hereditarily finite set is generated by zero and adjunction. A genuinely closed finite domain would either fail to exist or force the generated points to be fixed. The finite version below therefore closes in stages.

## 7. A finite version

This is a deliberately explicit first version. It is substantially longer than the two-row rule. Its purpose is to make the reverse implication approachable. It is a graph and matrix presentation of finite fulfilment. One can reasonably object that the background already carries too much set theory. A canonical finite algebra remains a separate goal.

### 7.1 Pieces and moves

There are points, a directed graph $E$ on the points, and labeled zero-one matrices on the points. Different labels may have identical entries. No rule distinguishes matrices by equality of their labels. Write $x\in a$ for $xEa$ and call the incoming neighbors of $a$ its column. Points name columns. All set language in the following rules refers to **named** columns. The following is the fixed list of requirements to be tested in stages.

**Points.** Different points have different columns. Every nonempty column has a member with no incoming edge from that column. There are an empty column $0$, adjunction $a+b$, union $\bigcup a$ and power column $P(a)$. Their membership tests at $z$ are respectively false,
$$
 z\in a\ \lor\ z=b,\qquad
 \exists y\in a\ (z\in y),\qquad
 \forall y\in z\ (y\in a).
$$
Use a point $h$ with $0\in h$, transitive and strictly linearly ordered by $E$ on its members, with $a+a\in h$ for each $a\in h$.

**Matrices.** Include $E$, equality, each row mask $K_a(x,y)\iff x=a$, and the two coordinate projections of ordered pairs. Thus the first projection holds at $(u,x)$ iff $u=\langle x,y\rangle$ for some $y$. Use $\langle x,y\rangle=\{\{x\},\{x,y\}\}$ built by adjunction. Close matrices under entrywise NOR, converse and Boolean matrix multiplication
$$
 (R;Q)(x,z)\iff\exists y\ (R(x,y)\land Q(y,z)).
$$

**Selection.** For every matrix $R$ and point $a$, choose one hit of each nonempty row of $R$ indexed by a member of $a$. The range must be a named column $b$. For precision, use an answer $s(R,a,x)$, default zero on empty rows or outside $a$. For $x\in a$ require $R(x,s(R,a,x))$ if any $R(x,y)$, and require
$$
 z\in b\quad\iff\quad\exists x\in a\ (R(x,z)\land s(R,a,x)=z).
$$
There is no demand that selections made for different $a$ be coherent.

**Containers.** Each point belongs to some transitive column. Call a column $B$ a world if it contains $0,h$, is transitive, is closed under adjunction, union and power column, and contains the range of every named function from an element of $B$ into $B$. A named function is a column of ordered pairs with exactly one value per argument and no other members. A range is given by the membership test $z\in b\iff\exists x\ \langle x,z\rangle\in f$. These are fixed graph conditions.

**The additional test.** Use exactly one of the following versions.

* Choose a world $S$. For every point $u$ there are a transitive adjunction-closed $T$ containing $u,S$ as members and an assignment of extended selectors as in §2. Require the §2 copy from every seed for one row, or alternatively for two rows.
* Choose a world $W$. For every column $A\subseteq W$ there is a world $S\in W$ such that the same two-row test holds for every $u\in W$ with $T\in W$ and $x\in A\iff p(x)\in A$ on the copy. The color is chosen before $S$.

For this test all tables, functions and domains are named by points. A selector is a named function on the indicated column with the values specified in §2. An assignment is a column of pairs with exactly one suitable target selector per source selector and no other entries. An injection is a named function with distinct outputs on distinct inputs. Include lookup as a point operation with the unique-or-zero specification of §2, expressed using pairs and $E$. The operations and the tests just given are fixed. Their arities do not grow with the required height.

### 7.2 What testing in stages means

A height-$n$ instance has finite point and matrix lists with nested sublists through levels $0,\ldots,n$. All constants and designated starting worlds occur at level zero. Tables for operations are filled on the finite lists, with arbitrary fillers when untested. The members of $h$ in the entire point list form an $E$-chain. Each level meets this chain in an initial segment, strictly enlarged at every step.

Use the following common convention for the fixed requirements of §7.1. This precise convention matters because, for example, a missing witness to a matrix product in an early list may become available later.

1. Expand the fixed definitions using the displayed membership tests. A bounded quantifier is an ordinary quantifier guarded by membership. Write implications as disjunctions with the first input negated, and equivalences as both implications. Push negations to the atomic tests. Keep the named operations as functions. For a choice of prenex convention take variables fresh, traverse the two children of each Boolean connective left before right and move their quantifiers outward in that order. Use separate requirements for the stated clauses. Both sorts are nonempty.
2. Supply one answer table for each existential choice indexed by the preceding universal inputs in that requirement. Replace that choice by its table entry. No formula, proof, machine or variable collection of requirements is part of an instance. This expansion is a fixed preprocessing step. Equivalently one can tabulate the finite games with a consistent answer for each history of challenges.
3. Every operation and answer table applied to inputs available at level $i<n$ must give an output at level $i+1$. Test the remaining Boolean conditions for **every** assignment of universal inputs from level $i$ whenever all subterms can be evaluated within the remaining stages. More precisely, for a condition of maximum term depth $l$ test it for $i+l\le n$, counting constants and variables as depth zero. This depth convention applies even to empty input lists. All answers must be reused when the inputs reappear.

For clarity one can name each fixed compound graph condition by its own zero-one predicate with its defining equivalence, including that a function, row, or assignment has the stipulated domain. This gives a fixed alternative presentation with the same all-heights argument in §§8–9. In particular the quantifier order of the extra test is
$$
 \forall u\ \exists T,H\ \forall f_1,\ldots,f_d,t\
 \exists D,p\quad [\text{the guarded copying conditions}],
$$
with validity of $T,H$ required independently of the challenges. The inputs to $H$ cannot include the future choices of rows or seed. In the colored case prefix this with $\forall A\,\exists S$ and the corresponding guards. Worlds fixed at the outset are constants with the appropriate world condition.

The finite statement $F_d$ says that there is a passing instance at every positive height. Write $F_{\rm col}$ for the colored version. All checks are primitive recursive on finite data. One possible statistic is the maximum passing height on at most $m$ points and $m$ matrices, default zero. Height is bounded by $m$ by the prefix rule.

### 7.3 Which part does the work?

The graph and matrix rules remain unchanged across all three problems. In particular no measures, coherent families of filters, well-founded tree predicates or satisfaction relations for arbitrary formulas occur among the inputs. The cost is the fixed machinery for sets, classes and stages. These are finite model approximations in an important sense. The local rule in §2 is the part I would try to retain in a substantially simpler construction.

## 8. Recovering the infinite theory and building the finite samples

### 8.1 Reading the requirements without the stage bounds

The graph and matrix requirements recover ZFC. Here are the details behind the choice of matrix operations.

* A diagonal tests a property of a point. Coordinates of an arbitrarily long but fixed tuple can be read by composing the two pair projections. Equality and membership of two coordinates pull back using those projections, the indicated atomic matrix and a converse. Intersect with the diagonal. A constant test is supplied by a mask. Valid tuple codes are inductively recognizable by existence of the relevant projections. Take a one-point tuple to be its entry and append each new coordinate by pairing.
* NOR gives all Boolean operations. If $D$ is a diagonal on extended tuple codes and $L$ projects an extended tuple onto its old code, then $L^\smile;D;L$ restricted to the old diagonal expresses existential projection. Every old tuple has a code extension by every new point. This gives a matrix for every fixed binary formula by induction on syntax, including formulas with unrestricted point quantifiers. For the final conversion from a diagonal on pairs, use the converse of the first projection on the left and the second projection on the right. This is the familiar finite class-comprehension argument in a binary relation presentation. Compare [Jech, *Set Theory*, Chapter 6, Bernays–Gödel theory](https://liutianren.com/discrete/ref/Logic%20and%20Set%20Theory/Jech%20-%20Set%20Theory.pdf#page=76).
* Selection on a diagonal gives Separation. On a functional matrix it gives Replacement. On the matrix relating a nonempty $x$ to each pair $\langle x,y\rangle$ with $y\in x$, it gives a set coding a choice function on any set of nonempty sets. Foundation follows from the minimal-member rule. Adjunction, union, power, $0$ and $h$ supply the other axioms. This uses no class choice scheme.
* In ZFC the worlds are exactly $V_\kappa$ for inaccessible $\kappa$ with $h\in V_\kappa$. To see this, let $\kappa$ be the height of the ordinals in the world. It is a limit above $\omega$. No element of the world can map cofinally to $\kappa$, since its range and then its union would belong to the world. This proves regularity and cardinality of $\kappa$, and power closure gives strong limit. Induction gives $V_\alpha$ in the world for $\alpha<\kappa$ using range and union at limits. For the other inclusion, by membership induction every member has rank below $\kappa$. Otherwise the ranks of its members would be cofinal there, or a member would already violate the induction hypothesis.

The domain $h$ in an infinite model need not equal $\omega$. It is an infinite ordinal. This suffices for the two uncolored versions. In the colored version imposing $h\in S$ for every selected world also causes no difficulty in the upward construction because we take $h=\omega$. For the reverse implication it only restricts the allowed witnesses. The container formulations in §2 now give the three claimed cardinal properties.

### 8.2 From ZFC with the cardinal to a sample at any specified numeral height

Work with actual sets as points and definable binary relations with set parameters as matrices. Interpret all operations on points literally. For an input set of rows of a definable matrix, Collection followed by Choice supplies a range of selected hits. Choices can be made consistently on the finitely many requested arguments. At each expansion take all function values on the previous finite lists and retain the values already chosen. Include in the next point list the finite prefix of $\omega$ through every natural number so far requested and at least one more number, with $h=\omega$. All Boolean tests on parameters whose terms fit are then inherited from the true structures.

There are two issues with using a proper class here.

1. Universal matrix inputs in §7.1 occur only in the matrix operations and selection. Matrix outputs for the operations use fixed expressions. All the remaining unbounded choices, including the selector assignments, are ordinary set assertions. To answer the selection requirement for a matrix and row set, one chooses a range and a corresponding set-sized choice graph, retaining it for all later arguments. Default values outside the row set cause no problem. The extra test only uses set-coded functions.
2. For a **specified numeral** $n$, unroll the finite list of matrix expression shapes of depth at most $n$ from the primitive matrices and masks. Allow arbitrary set parameters at their leaves. Each shape is a fixed formula. Thus the proof uses only finitely many Separation and Collection instances. Formal expression labels can be kept even when all their entries agree. When two syntactic labels coincide, retain the same choices for that label.

For a completely explicit way to avoid any ambiguity over arbitrary Skolem choices, choose responses for the finitely many encountered prefixes of the quantifier games so that the remaining suffix is true in the set universe. For set-only clauses this is possible by ordinary first-order reasoning for those fixed formulas. For the matrix clauses first use the specified concrete operations, then do this for their set-only suffixes. There are no existential choices of arbitrary classes. At the end restrict the graph and matrices to the final points. Truth of a universal matrix on the sampled inputs uses the retained witnesses for positive existential assertions and the actual class values for all negative assertions.

## 9. The arithmetic transfer

Write $T$ for ZFC with the chosen single large-cardinal axiom, and $F$ for the corresponding finite assertion. The proposed conclusion is
$$
 \mathsf{PA}\vdash F\ \longleftrightarrow\
 \mathrm{RFN}^{\rm arith}_{\Sigma^0_1}(T).
$$

**Upper direction.** Section 8.2 gives a proof generator on numeral heights. Matrix shapes are finite expressions, and recursively expanding a shape, instantiating Separation or Collection for it, and unrolling one stage are syntactic operations. A finite list of these proofs can be produced recursively. The target for each height is an existential arithmetic fact about finite data. Uniform reflection therefore gives $F$ if the proof generator is verified in PA.

**Lower direction.** I give an alternative to the bounded-sequent descent in the earlier Mitchell draft. Use a universal theory $U$ obtained by making all the choices in §7.2 into function symbols. The proof of §8.1 gives an interpretation of each $T$-proof in $U$. The varying set-theory axiom proofs use the syntax induction for matrices. The selector and cardinal equivalence uses fixed ZFC proofs. For the proper-class ultrapower in §4 the first-order version is the existence of set extenders at each height. The ultrafilters are sets defined from the selector table. The usual class terminology is eliminable using the finite-support terms and the set-like collapse, as in Wilson's proof.

Use the equivalent reflection problem for a machine halting on a numeral input. An accepting computation can be described by leading point witnesses for a time $t$ and register bound $b$ in $h$, plus sets of states and ordered-pair entries of register histories. The remaining checks quantify only over the two initial segments through $t,b$ of $h$. Use the order given by $E$ on $h$, with endpoints included. Pair terms are built by adjunction. All other tests are Boolean combinations of membership and equality, with the successor test expressed by absence of an intermediate position. Input numerals can be represented by a bounded chain of successive positions. In the interpreted set theory a genuine finite run gives this description on any infinite ordinal $h$.

Suppose no genuine computation exists. Negate this history assertion and Skolemize its bounded part as well. On any finite sample one can interpret the extra response functions as follows.

* For any proposed history with valid bounds, read the bounded checks on the actual two finite chains. Even with arbitrary fillings of deep pair terms, these bits define a proposed finite history. If all the checks succeeded there would be a genuine run. Thus the bounded negation has a winning choice of counterexamples. Use least winning responses in the two actual finite chains, with default zero for invalid guards or irrelevant branches.
* Those responses are already present at the level of the bounds because that level contains the whole prefix. If a proposed bound is outside $h$ the failure of the guard suffices. One may split the bounded assertion into cases, with the bound checks as the first conjuncts. Guarded disjunctions do not require new points. This produces an interpretation of the Skolemized negation satisfying the needed ground instances while respecting the stage bound.

A translated proof of the history assertion gives a first-order refutation from the universal clauses and this Skolemized negation. Herbrand's theorem, or ordinary first-order cut elimination with equality as universal congruence axioms, gives a finite propositionally inconsistent set of ground instances. Take a height greater than the maximum term depth in the expanded instances plus the maximum fixed clause depth. Every term appears by its depth, and every such ground instance is true in the sample, a contradiction. This uses proof transformations in pure first-order logic. It uses no cut elimination within ZFC. For the underlying method compare [Quinsey, Chapter II](https://arxiv.org/pdf/1904.10540) and [Buss, *On Herbrand's theorem*](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/herbrandtheorem/paper.pdf).

**Status and audit targets.** These are mathematical proof drafts. To check the uniform PA claim, formalize the numeral proof generator, the graph language including sorts and guards, and the Herbrand construction with equality, keeping the prefixes for both time and values. The argument for ordinary consistency needs only finite ground instances, without the special history construction. The step to reflection needs the latter. I have not run an automated proof checker. In particular none of the conclusions about PA is being reported as a published theorem.

## 10. What to keep

The main result worth testing independently is §§2–5. The effective question count changes from $\kappa$ to $2^\kappa$ by increasing the number of simultaneously copied rows from one to two. The mechanism is a shared comparison against a packed row, with the answers fixed before that comparison. The bounded witness automatically lies in its old target set. The single seed supplies the countably many positions necessary for well-foundedness.

A shorter finite problem should seek a generated family of selectors closed under two constructions. It must encode a bit on a tagged finite tuple, and it must select a value from a previously supplied bound with a detectable fallback. To go from one row to two it must also pack the required lists without destroying their labels. The current matrix system supplies all of this through set formation. Replacing it by an intrinsic rule is the largest remaining gap from the classical Laver benchmark.
