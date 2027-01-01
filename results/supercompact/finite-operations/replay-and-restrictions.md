> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/replay-and-restrictions.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Replay and restrictions of partial transformations

Supercompacts project · 26 December 2026 · Research proof draft

I get the following proposed separation over ZFC. The two finite statements differ by one closure condition on the image of a map.

$$
\begin{aligned}
 &\mathsf{ZFC}\vdash\mathsf{Replay},\\
 &\exists\text{ a measurable}\quad\Longrightarrow\quad
 \mathsf{ClosedReplay}\quad\Longrightarrow\quad
 \operatorname{Con}(\mathsf{ZFC}+\text{there is a super Ramsey cardinal}).
\end{aligned}
$$

Section 3 gives both the direct supercompact proof and a reduction to one measurable. Section 7 gives a self-contained lower bound using an ineffable cardinal. Section 8 strengthens this via Gitman’s super Ramsey criterion. The latter is the part I would check most carefully.

Both finite principles are arithmetic $\Pi^0_2$ statements. The arguments below need independent checking. In particular the lower bound concerns what a model believes about an ordinal. It does not produce a large cardinal in the ambient universe.

**The idea.** One arrow sends old maps to new maps acting on transported arguments. At its first skipped point, a copied row produces another arrow which runs the old maps on the *original* arguments. Ask whether deleting entries of a replay can ever give an available map outside the replay image. Requiring the answer to be no lets information flow back from the larger table. The proof uses this on the restrictions of a single constant map. The same background algebra with exact replay, including its occurrence at the skipped point, admits a ZFC construction.

For orientation, the lower bound has three steps. The two families of rows let a copy transfer calculations across a gap. Closure under restrictions puts a common bound on all subsets of a short interval, giving an internal set universe. At the gap itself, the same closure lets us bring back new answers to old questions. That last step supplies a measure predicate whose decisions can be collected on small families.

## 1. The finite statement

A label serves both as a point and as the name of a partial transformation. Read a blank as $0$, including when the answer becomes an argument of the next lookup. Thus $f[0]$ is a genuine lookup. Value $0$ means no edge. Write $u\sqsubseteq v$ for inclusion of the nonblank graphs, so $u$ can be obtained by erasing entries of $v$.

Use two finite tables $A,B$ on initial segments of one finite linear order, with the field of $A$ contained in that of $B$. Each has its own lookup. The same label may name different rows. The first two labels are $0,1$. In both tables require

$$
 0[x]=0,\qquad 1[0]=1,\qquad 1[x]=0\ (x>0),\qquad
 f[x]>0\ \Longrightarrow\ x<f\text{ and } f[x]\le f.
$$

These conventions hold throughout the finite arrays. Zero is usable as a key, and the single edge $0\mapsto1$ gives a test for a blank.

### Two families of rows

Each table has two columns of row names $K_b,S_b$. Their laws, tested locally as specified below, are

$$
\begin{aligned}
 K_b[a][t][x]&=
 \begin{cases}a & a,t<b,\ x<t,\\0&\text{otherwise},\end{cases}\\
 S_b[f][g][x]&=
 \begin{cases}f[x][g[x]]& f,g,x<b,\\0&\text{otherwise}.\end{cases}
\end{aligned}
$$

The first provides all constant maps of specified length. The second is bounded pointwise application, the usual $S$ rule of combinatory logic with cutoffs. Both are ordinary rows, so a partial application such as $K_b[a]$ can itself be passed to another map. There is no syntax or formula parameter in the finite statement.

### A copy and a replay

Choose $1<k$ and $L$ in $A$, and a row $s$ in $B$. Write $s(a)=s[a]$ in $B$. It vanishes outside $A$ and acts as a strictly increasing copy from $A$ into $B$, with

$$
\begin{aligned}
 s(x)&=x\quad(x<k),&s(k)&>k,\\
 s(f[x]_A)&=s(f)[s(x)]_B,&
 s(K_b^A)&=K_{s(b)}^B,\qquad s(S_b^A)=S_{s(b)}^B.
\end{aligned}
$$

The row $L$ vanishes on inputs $\ge k$ and takes values below $k$. Put

$$
       r=s(L)[k]_B<s(k).
$$

Require, for target $f,x$,

$$
 r[f]_B[x]_B=
 \begin{cases}
 f[x]_A & f,x\in A,\\
 0&\text{otherwise}.
 \end{cases}                                                     \tag{R}
$$

Here and below membership in a table means membership in its field. The notation $r[f]_B[x]_B$ means two successive target lookups. In particular the replay of the empty row is empty. A positive old label will have a nonempty row once distinguished from $0$.

The extra condition for **ClosedReplay** is just

$$
 \boxed{\quad g\sqsubseteq r[f]\quad\Longrightarrow\quad
         g=r[h]\text{ for some }h\in A.\quad}                       \tag{D}
$$

Here $f\in A$, $g\in B$, and inclusion and the two outer lookups are in $B$. Only restrictions actually named in the target are requested. This makes the image a lower set in the ordinary restriction order.

### Rounds and the finite boundary

A witness for $n$ consists of the two lookup arrays, their two columns each, the cut and the distinguished labels. Number the entire order from zero. Initially mark $0,1,k,L,s,s(L),s(k),r$, checking the displayed seed equations and inequalities. A mark applies in both tables containing the label. Perform $n$ rounds, retaining all marks.

1. In each table, for marked inputs mark all lookup results and both column values. Each label marked in that table must have a greater label there. Mark its immediate successor. For every ordered pair of marked rows $u,v$ in that table, if $u\not\sqsubseteq v$, mark the first key $x$ with $u[x]\ne0$ and $u[x]\ne v[x]$. Distinct marked rows must differ as finite graphs.
2. Test the two column laws, all copy laws (including strict increase), the support and range requirements on $L$, and (R) on all marked free inputs in the indicated tables. Evaluate the displayed nested expressions literally in the given arrays. Mark all intermediate results as well.
3. In the closed version test (D) whenever $f,r[f],g$ are marked. Use the actual finite graphs for inclusion. On success of the premise require a preimage in $A$ and mark the least such preimage.

All steps in a round use the marks at its start. The additions take effect at the next round. Step 1 makes the restriction comparisons verifiable by individual lookups. It also prevents distinct names from becoming indistinguishable as one passes to a generated structure. The first disagreement is an observation in the finite check. Neither it nor successor is a new column that the copy must transport.

**Replay** says that for each $n\ge1$ a witness exists with steps 1–2. **ClosedReplay** includes step 3. All tests are bounded loops in the finite data and $n$. The unused boundary is allowed to have repeated rows and arbitrary column values. In particular the assertion never demands a largest label with a successor.

## 2. From actual tables to finite checks, and back

Call a system of actual tables one satisfying the laws everywhere, with extensional rows (one name per represented graph), no greatest labels and least witnesses for failed inclusions. The field orders need not be externally well-founded. In (D), if used, preimages are unique by (R) and extensionality of $A$.

**Finite extraction.** In well-ordered actual tables perform the stated rounds. Keep the induced order on the marks, and restrict the arrays by retaining entries with both inputs and output present, using zero for omitted entries. Do the corresponding restriction of the columns. Each tested comparison of rows that failed inclusion keeps its first witness and both values there. Include these values as extra boundary labels when necessary. On a common set of retained labels, deleting entries with omitted output preserves a true inclusion. Thus tested comparisons give the same result, and distinct tested rows remain distinct. For (D) also keep the value of $r$ on the chosen preimage. A spurious smaller preimage of a positive label cannot arise by deletion. For the zero label the least preimage is already zero. Include intermediate values for all tests. Successors of tested labels are retained. These observations give the same rounds after renumbering, without requiring another round on the extra boundary.

**Limit.** Conversely take a nonprincipal ultraproduct of one finite witness for each depth. Keep the labels generated from the seeds in a standard finite number of rounds. More precisely, use the two lookups, the columns, successors, first failures of inclusion and, in the closed version, least preimages when the premise holds, together with intermediate lookups. Outside a specified domain use zero as the default. Each fixed finite calculation occurs in sufficiently deep witnesses on a set in the ultrafilter. Induction on its depth proves all local identities in the generated tables. A label in the smaller field is available there even when generated by the larger table.

If inclusion fails in the ultraproduct on two generated rows, the first failure is generated and survives. Thus inclusion agrees with inclusion on the generated tables and failed inclusions have least witnesses there. This proves extensionality and transfers (D) in the closed case, including its existential conclusion. Every nonempty row has a least nonblank key by comparing it with zero. All uses of minimization below will follow from that fact. No external well-order of the limit is assumed.

## 3. The two upper constructions

### 3.1 Tables of all bounded maps

Work on a strong limit cardinal $\lambda$. A graph is bounded if its keys and its nonzero values are together bounded strictly below $\lambda$. We want unique labels below $\lambda$ for all such partial maps, with all labels used, and a common bound on the names of maps on each fixed bounded square.

We will also specify a regular uncountable $\delta<\lambda$ with $2^{<\delta}=\delta$. Require that every graph bounded strictly below $\delta$ have a name below $\delta$. Put those graphs first in a priority order of type $\delta$, then order remaining graphs by least strict bound on coordinates, breaking ties by well-orders of initial cardinal length. For each bound below $\lambda$ the initial segment needed for its graphs has size less than $\lambda$ by the strong limit property.

Assign $0,1$ as in §1. At each ordinal $2\le\eta<\lambda$ give it the earliest unused graph all of whose keys are $<\eta$ and values $\le\eta$. There is always a candidate, for example the fresh singleton $0\mapsto\eta$. Once the graphs of any given priority initial segment with a common coordinate bound are eligible, they are exhausted in at most the order type of that segment many further steps. This proves the common bound on names below $\lambda$. For a graph bounded below $\delta$, its priority predecessors need not share its particular bound, but there are fewer than $\delta$ of them, so regularity gives a common bound below $\delta$. This proves the extra requirement.

All the rows $K_b,S_b$ exist. Build their innermost rows first, then name the arrays of these names and finally the outer rows, using the common bound at each step. The lookup bound controls all innermost values. An empty inner or intermediate row always has name $0$. The column laws determine their names uniquely by extensionality. Call the resulting table $D$.

For a table $E:t^2\to t$ with $t<\delta$, define $q_D(t,E)$ by taking the name $u_f$ of each row $x\mapsto E(f,x)$ padded with blanks outside $t$, and then the name of the map $f\mapsto u_f$ on $t$, blank elsewhere. It is below $\delta$ by regularity and the extra naming requirement. Use zero for malformed inputs. We regard the cutoff $\delta$ as part of this definition.

### 3.2 Closed replay from supercompactness

Let $\kappa$ be supercompact. Take $\delta=\kappa$, $\lambda>\kappa$ strong limit of cofinality above $\kappa$, and $A=D$ as above. For instance take the supremum of a strictly increasing continuous beth sequence of length $\kappa^+$ starting above $\kappa$. Write $F_A=(\lambda,E_A)$ for its field and lookup. By Laver anticipation choose an embedding $j:V\to M$ with critical point $\kappa$, $j(\kappa)>\lambda$, $M$ closed under $\lambda$-sequences and $j(\ell)(\kappa)=F_A$ for a Laver function $\ell$.

Set $B=j(A)$, $k=\kappa$. The map $j\upharpoonright\lambda$ belongs to $M$ by closure. Its range is bounded below $j(\lambda)$ since $M$ computes the cofinality of the latter above $j(\kappa)>\lambda$. Thus the map, with zero padding, has an actual name $s$ in $B$. Elementarity gives all copy laws.

In $A$ let $L$ name the row $\alpha\mapsto q_A(\ell(\alpha))$ for $\alpha<\kappa$, blank elsewhere. Applying $j$ to this definition gives

$$
 s(L)[\kappa]=q_B(F_A)<j(\kappa),
$$

where the image naming rule uses cutoff $j(\kappa)$. This is (R) on every old row with precisely the requested padding. If a $B$ row has graph contained in one such replay, its graph in $V$ is bounded on the old field. It already has an $A$ name $h$. The target replay $r[h]$ has exactly this graph, so extensionality proves (D). Apply finite extraction.

### 3.3 Plain replay in ZFC

Work in the constructible universe. Use CH and Jensen's $\Diamond_{\omega_1}$. Let $B=D$ with $\delta=\omega_1$ and $\lambda$ strong limit of cofinality greater than $\omega_1$. Use a diamond sequence to guess, at each countable $\alpha$, a well-order and lookup on the set $\alpha$. Collapse the guessed order to its order type $t$ and transport the lookup to get $F_\alpha=(t,E)$. The ordinal $t$ can be larger than $\alpha$, and is always countable for a valid guess. Use the default for an invalid guess.

For precision, fix a bijection between $\omega_1$ and the tagged pairs and triples of its elements. The ordinals closed under the coding and all decoding coordinates form a club. On that club the initial segment of a code for an order and a ternary lookup graph codes exactly their restrictions. This is the only guessing step.

Let $d$ be the $B$ name for the row $\alpha\mapsto q_B(F_\alpha)$ on $\omega_1$, blank elsewhere. Take a continuous increasing chain of countable elementary substructures $H_\alpha$ of the ordered table $B$ with its columns, all containing $d,\omega_1,0,1$, and with $\alpha\subseteq H_\alpha$. Write $H$ for their union and fix a bijection $e:\omega_1\to H$. On a club,

$$
 H_\alpha\cap\omega_1=\alpha,\qquad e[\alpha]=H_\alpha .
$$

Indeed close under bounds on the countable intersections with $\omega_1$, on the indices of each $H_\alpha$ in $e$, and on the stages at which points of the enumeration appear. Code the order and lookup of $H$ along $e$. By diamond there is a $k>\omega$ on the intersection of the clubs with exactly the correct guess. Closure under lookup ensures the restricted relation is a total lookup on the substructure.

Collapse $H_k$ in its label order to get $A$. Its field is the countable ordinal $t$ guessed at $k$. The uncollapse fixes every label below $k$ and sends $k$ to $\omega_1$. Its graph is bounded in $B$ and therefore has a name $s$. Elementarity ensures extensionality, the algebra laws and all copy requirements. The collapse $L$ of $d$ is blank at and above $k$, and all its values are below $k$, by the two properties of $d$ and $H_k\cap\omega_1=k$. Exactly as required,

$$
             s(L)[k]=d[k]=q_B(F_A)<\omega_1=s(k).
$$

The guess recovers the whole old table even though the guessed row itself belonged to the substructure. The construction chose the predicting row before forming the chain. The code guessed at one stage is that of the eventual union restricted to the stage.

Finite extraction proves the plain assertion in the constructible universe. Natural numbers and the check of each finite witness are absolute, so ZFC proves the assertion. This example cannot meet (D) even on a single replay of the constant one map on $\omega$. The target has uncountably many restrictions of that row, whereas $A$ is countable.

### 3.4 An upper bound of one measurable

The full strength of the construction in §3.2 can be reduced. Start with a measurable and work in the usual inner model built from a normal measure, so that we have a measurable $\kappa$ and GCH (Silver's theorem on $L[U]$). The conclusion is arithmetic and hence absolute back out. In this paragraph call this working universe $V$. Use the normal ultrapower $i:V\to N$. We use that $N$ is closed under $\kappa$-sequences, computes $\kappa^+$ correctly, satisfies GCH, and thinks $i(\kappa)$ inaccessible. Normality makes the identity seed equal to $\kappa$, so every object of $N$ is $i(g)(\kappa)$ for some $g$ on $\kappa$. To see closure, choose representatives for the terms of a $\kappa$-sequence, apply $i$ to the sequence of representatives, and evaluate its first $\kappa$ entries at the seed. This closure also puts every well-order of a subset of $\kappa$ in $N$, giving the assertion about $\kappa^+$.

**Use a shorter table.** Inside $N$ take $\lambda=\kappa^+$ and name all bounded graphs below $\lambda$ exactly once on $\lambda$. For the priority construction of §3.1 put the graphs bounded below $\kappa$ in a first block of length $\kappa$, then put all remaining graphs in a block of length $\kappa^+$. This is possible by GCH. Every graph has fewer than $\lambda$ predecessors and these have a common bound by regularity, so every graph receives a name. The special naming property below $\kappa$ follows the same way. The common bound on *all* names for each bounded square from §3.1 need not hold now. For the two column laws it suffices that each individual outer array uses fewer than $\lambda$ names at a time. This follows from $b<\lambda$ and regularity, building the rows from the inside out. Call the result $A$.

Crucially, $A$ still names **every** bounded graph below $\kappa^+$ in $V$. Such a graph has at most $\kappa$ entries and belongs to $N$ by closure. Also $F_A\in N$ and $\lambda<i(\kappa)$. Choose $g$ with $i(g)(\kappa)=F_A$. In $V$ take the name $L$ in $A$ for $\alpha\mapsto q_A(g(\alpha))$ below $\kappa$, zero elsewhere. Here $q_A$ uses cutoff $\kappa$. This row exists by the just proved fullness in $V$. Applying $i$ to the defining equation gives in $B_0=i(A)$
$$
                  i(L)[\kappa]=q_{B_0}(F_A)<i(\kappa).
$$
The image rule uses cutoff $i(\kappa)$. This replays all of $A$ with blank padding.

**Store the copy.** The graph of $i\upharpoonright\lambda$ need not belong to $N$. Extend $B_0$ in $V$ as an end extension with all old rows padded by blanks. Use an existing name if that graph already has one, and otherwise append it as a new row $s$. Its keys and values are old labels. Close under the two column laws as follows. At each stage process every cutoff currently present. For its inner arrays, intermediate arrays and outer rows, reuse a name if its graph is already present, and otherwise append a fresh label after all labels so far. Process any set of requests in a well-order, building inner levels first. To ensure growth, also append a new label whose row maps zero to that label and is otherwise blank. It is fresh by regression. Iterate for $\omega$ stages.

Every addition respects the lookup bound and extensionality. No old column value changes. For a fixed old cutoff, a new argument in any of the three slots gives a blank, as required by the cutoff and the padding. All old lookup values persist, so the construction yields actual columns on the union $B$. In particular $s$ copies $A$ and gives the same replay at $k=\kappa$. Even a newly appended restriction of a replay has a graph bounded below $\lambda$ in $V$, hence an old name in $A$. Its exact replay has the same graph and uniqueness of names gives (D). This last step is why the short table needs fullness in the entire working universe.

## 4. What the two families calculate

Work in the actual, possibly externally ill-founded, tables of §2. Denote the cuts $[0,k)$ of $A$ and $[0,s(k))$ of $B$ by $I,J$. Use the language of order, lookup, zero and one. The defining observations in the finite check do not have to be transported.

**Bounded abstraction.** For an expression $T(x)$ built out of variables, constant labels and application, a row can be formed with value $T(x)$ for $x<b$ and zero elsewhere. First take $b>1$. Here is the construction.

* A constant $a$ on this interval is $K_c[a][b]$ with $c>a,b$. Write this as $C_b(a)$ for the proof.
* For the variable itself take $F=S_c[K_b][C_b(1)]$ with $c$ greater than $b$ and both operands. Then take $S_d[F][0]$ with $d>b,F$. On $x<b$ the result is $K_b[x][1][0]=x$. For $x\ge b$, the row $K_b[x]$ is zero, by the column law twice and extensionality. Thus the result is blank there as well.
* For $T(x)=U(x)[V(x)]$ use $S_c[P][Q]$, where $P,Q$ already tabulate $U,V$ and $c>b,P,Q$. Outside the interval $P[x]=0$, which keeps the result blank even when $x<c$.

For $b\le1$ use a larger working interval and the restriction trick in the next paragraph. The construction is syntactic bracket abstraction with explicit bounds. In particular when another free variable occurs, one first carries it as a variable, replacing it by the expression $K_c[y][b]$ for its constant row during abstraction in $x$.

Here is the uniformity detail needed for nesting. Let all free and quantified variables range over a common interval $[0,m)$, $m>1$. Allow any fixed finite list of constant labels. Every application expression has a uniform strict bound on its values on this box, since lookup never exceeds its left operand. In the preceding recursion choose each new cutoff larger than the bounds for the expressions already built, and than $m$. Thus the result is again a pure application expression in the remaining variables with fixed additional labels. Those labels are constants such as $S_c$ and $K_c$. No variable-indexed column call is needed. To restrict to a variable length $t<m$, gate the value $v$ at $x$ by
$$
                 K_c[v][K_d[1][t][x]][0],
$$
with cutoffs sufficiently large. This returns $v$ for $x<t$ and zero otherwise. Abstraction on the common interval gives the required row. All choices of fixed cutoffs still work for the corresponding expressions on $[0,s(m))$, since the bounds used only order inequalities and regression, and the copy transports the column labels.

**Bounded truth.** The condition $x<y$ has Boolean value $K_c[1][y][x]$ for sufficiently large $c$. Negation of a Boolean $v$ is $1[v]$, conjunction gates one Boolean by the other, and equality is mutual failure of strict comparison. Existential quantification over the interval is tested by abstracting the Boolean body and testing the resulting label for being nonzero. A row has a nonblank value exactly when its name is nonzero, by extensionality. Variable upper bounds are handled by the order test. Thus every bounded formula in the indicated language is calculated by an application expression on a suitably bounded box. Fixed parameters can be outside the box. For nested bounded quantifiers a single box containing the parameters and all possible bounds suffices by regression. The construction works uniformly for the corresponding box in $B$.

It follows that $s$ preserves and reflects bounded formulas, also with old row names as parameters. A nonempty bounded definable set has a least element by abstracting its characteristic function and inspecting the first failure of inclusion in the zero row. In particular every definable subset of $I$ has a characteristic row in $A$, using $k$ as the bound, with blanks outside $I$. The analogous assertion holds for $J$ in $B$.

On $I$ the two lookups agree by copying, regression and fixation below $k$. The cuts are structures since lookup never exceeds the left operand. Relativizing all quantifiers to the respective cuts proves
$$
                             I\prec J.
$$
This statement also holds with extra predicates on $I$ read from any old parameter rows and on $J$ read from their $s$-images. These assertions concern each formula in the specified language. They use no predicate for the copy inside $I$.

## 5. The bounds needed for a set universe

The element $k$ cannot have an immediate predecessor in $A$. Such a predecessor would be fixed and would immediately precede $s(k)$ in $B$, with $k$ strictly in between. So $I$ has no last point. It contains a nonzero limit point. Otherwise $k$ would be the first nonzero limit in $A$, and $s(k)$ the first in $B$, even though $k$ keeps exactly the same predecessors in $B$. Both firstness statements are bounded. Least elements of nonempty definable subsets of $I$ follow from §4. In particular successors exist in $I$.

**Bounded images.** A definable function in $I$ on a definable subset of $[0,a)$, $a<k$, has bounded image in $I$. Otherwise its definition would give a function cofinal in $J$ by elementarity. Every possible argument is still in $I$, and its domain membership and value are unchanged, so this function would miss the entire interval from $k$ up. The argument works on any fixed finite product of bounded intervals.

**A common bound on subsets.** A mask on $a$ is a row with only values zero and one, blank at and above $a$. This is a bounded test on its name $z$ and $a$, since any nonblank input is strictly below $z$. For $a<k$, every such $A$ mask $z$ satisfies
$$
                        s(z)=r[z]\le r<s(k).
$$
Indeed the transported mask still has support below $a$ and the same values there. Exact replay and extensionality give equality. Thus $z<k$ by monotonicity. By §4 every definable subset of $[0,a)$ in $I$ therefore has its unique mask name in $I$.

Take $p$ to be the constant one row of length $k$ in $A$. Every $B$ mask on $a$ is a restriction of $r[p]$. By (D) its name is at most $r$. If the mask names on $a$ were cofinal in $I$, they would be cofinal in $J$ by elementarity. But $r\in J$ and $J$ has no last point. All masks recognized by $J$ are actual $B$ masks by regression. This proves a common strict bound in $I$ on all the names of masks on $a$.

This is the first use of (D). A separate bound for each individual name would not suffice for the power set argument.

**Coding.** For $x,y\in I$ use the mask of $\{x\}$ and the mask of $\{x,y\}$, then take the mask of the set of these two names. Denote the resulting injection by $\pi(x,y)$. All finite sets involved are bounded and the names are uniquely definable. Equality of the resulting unordered pairs of singleton and doubleton names recovers $x,y$, as in the Kuratowski pairing. Bounded images give bounds on tuple codes on bounded boxes. These definitions and the results for each formula about minimization, bounded images, common bounds and coding transfer to $J$ by elementarity. In particular $\pi^J$ agrees with $\pi^I$ on $I^2$.

## 6. A model from the larger cut

We use the larger cut $J$ because it contains the point $k$. The following details explain the interpretation, including its behavior for externally ill-founded orders. The graph construction is used only in the proof.

### 6.1 Small sets and coding

Call a definable subset of $J$ **small** if bounded, allowing parameters throughout. Code tuples by iterating $\pi$. Finite products, finite tagged unions and definable images of small sets are small by §5. A uniformly definable family of small sets with a small index set has small union. For each member take the least strict bound and apply the image bound to these bounds.

Every small set $D$ has a small definable family of codes for its definable subsets. Take $a$ strictly bounding $D$. Use the mask names on $a$ whose nonblank keys are contained in $D$, with incidence given by lookup. Section 5 gives completeness, uniqueness and the common bound. All definable relations on a fixed small set can therefore be quantified over by single labels. To allow varying small sets one can code a bound together with a mask. Checking equality of decoded sets is first-order in $J$. No truth predicate is needed. Every quantified code describes a definable relation, and every bounded definable relation has a code.

### 6.2 Pointed graphs

Use as objects small directed graphs with a distinguished root. Write $v\prec u$ for a child of $u$. Require **internal well-foundedness**, meaning that each nonempty definable subset of the vertex set has a vertex with no child in that subset. This is a first-order test in $J$ by §6.1. External well-foundedness is neither assumed nor needed. For a vertex $u$ write $G_u$ for the same graph with $u$ as root. Unreachable vertices cause no problem.

Identify two objects when there is a bisimulation relating their roots. A bisimulation is a relation for which every child on either side has a related child on the other. Quantify only over coded relations, which is possible on the small product. Identity, reversal and relational composition prove equivalence. Composition is definable and small. Put $H\in G$ if $H$ is equivalent to some $G_v$ with $v$ a child of the root. Bisimulation makes this independent of representatives. For extensionality, if two roots have the same children up to equivalence, the relation of equivalence between their vertices is definable and is itself a bisimulation on the pairs it contains. Adjoining the pair of roots works, since all their children match. This proves extensionality.

Every particular first-order formula about these objects translates to a formula of $J$ by quantifying over valid codes, using bisimulation for equality and the preceding definition for membership. Parameters can be represented by any codes. In particular definable selections of vertices used below count as definable in $J$.

**Assembly.** From a small definable family of coded objects form a new root over disjoint tagged copies of their graphs, linked to the corresponding roots. Section 6.1 bounds the disjoint union. The result is internally well-founded. A nonempty definable subset hitting a component has a minimal vertex there, and otherwise consists just of the new root. The same argument allows adjoining a fresh root over any definable selection of vertices of one graph. No global collapse on an externally ill-founded order is involved.

### 6.3 The axioms

* **Empty set, pairing and union.** Use a childless root, assembly of two objects, and a root over all grandchildren, respectively.
* **Foundation.** In an object with children, consider the definable subset of its vertices equivalent as rooted graphs to some child of the root. A minimal vertex in this subset represents a member disjoint from the object.
* **Separation.** A formula selects a definable subset of the child vertices. Adjoin a root over this subset.
* **Power set.** Use the small parameter space of §6.1 for subsets of the set of child vertices. For each parameter adjoin a root over its selected children, then assemble the resulting objects. Every internal subset is represented. Given an object $Y$ all of whose members are in $G$, select the children $v$ of the root of $G$ with $G_v\in Y$. This selection is definable using a code for $Y$. The corresponding object equals $Y$ by extensionality. Conversely each assembled object is a subset.
* **Replacement.** Given a functional formula on the members of a set, choose the least witness code in $J$ for each child vertex. Such a code exists by definable minimization in §5. The image of this small family is bounded and definable, so assembly gives the range. This works for every standard formula, including formulas quantifying over all graph codes.
* **Choice.** For a set of nonempty sets, represent each distinct member by the least child vertex in its equivalence class. For each of those vertices take its least child. Use the pairing operation on objects to build the usual ordered pairs, and assemble the resulting graph of a choice function. All choices of vertices are definable and the indexing set is small.

**Infinity and ordinals.** For each $a\in J$ use the small graph on $[0,a]$ in which the children of a vertex are its strict predecessors, rooted at $a$. Denote its object by $\bar a$. The graph is internally well-founded by minimization. Its members are exactly the $\bar x$ with $x<a$. These objects are transitive and all their members are transitive, hence they are ordinals by the other axioms. They are distinct since $x<a$ gives $\bar x\in\bar a$ and Foundation forbids self-membership. Successors go to ordinal successors. The first nonzero limit $w$ of $J$ exists by §5 and is below $k$ by elementarity from $I$. Thus $\bar w$ is the least nonzero limit ordinal and supplies Infinity. In particular $\bar w=\omega$ of this model.

Let $M_J$ be the quotient structure just obtained. It is a set in the ambient universe. The construction of the formulas for the interpretation, as well as the induction on formulas in §4 and the argument for the axiom schemes, is uniform in syntax in ambient ZFC. It yields a model of ZFC without claiming external well-foundedness.

## 7. The skipped point is ineffable in this model

Put $\theta=\bar k$ in $M_J$. The ordinals below $\theta$ correspond exactly to the points of $I$. We use the list formulation of ineffability. For every list $\langle D_\alpha\subseteq\alpha:\alpha<\theta\rangle$ there is $X\subseteq\theta$ such that $\{\alpha<\theta:D_\alpha=X\cap\alpha\}$ is stationary.

### 7.1 Pulling predicates back

A relation on finitely many ordinals below $\theta$ in $M_J$ gives a definable relation of $J$ on the corresponding labels below $k$, by the interpretation and the definable assignment $x\mapsto\bar x$. Conversely any $J$-definable subset of $[0,k)$ gives a subset of $\theta$ in $M_J$ by taking a root over the selected children of the ordinal graph. This holds with parameters from $J$.

For a $J$-definable relation on $I^m$, code tuples by $\pi^J$. The codes are below $k$ because $I\prec J$ and $\pi^I$ is total. Its set of codes has a mask $g$ on $k$ in $J$ by §5, and hence also in $B$. It satisfies $g\sqsubseteq r[p]$ for the same constant row $p$ as in §5. By (D), $g=r[h]$ for an old row $h$. Thus the relation on $I$ can be read from $h$ in $A$. Read $s(h)$ on tuple codes in $J$ for a predicate extending it. By §4 we obtain
$$
              (I,R_1,\ldots,R_m)\prec
              (J,\widehat R_1,\ldots,\widehat R_m)                 \tag{*}
$$
for any finite family pulled back in this way. Here the number of predicates and their arities are arbitrary fixed finite numbers. The formula defining $\pi$ is interpreted in the respective cut. The extension of a previously chosen predicate is kept unchanged when we add more predicates. No uniform choice inside $M_J$ of all these extensions is asserted.

### 7.2 Regularity

We have $\theta>\omega^{M_J}$. A cofinal function in $M_J$ from any $\bar a<\theta$ to $\theta$ would give a binary relation on $I$ to which (*) applies. The extended relation would be a function on the same initial interval $[0,a)$ cofinal in $J$. It already has its unique values below $k$ for all of these inputs. This is impossible. In particular $\theta$ is a regular uncountable cardinal in $M_J$, since a bijection with a smaller ordinal would also be cofinal.

### 7.3 The list and the club

Take any list in $M_J$ as above. Let $D(\alpha,\xi)$ mean $\xi\in D_\alpha$ in label coordinates, and extend it by (*). Define on $I$
$$
                      X(\xi)\quad\Longleftrightarrow\quad
                      \widehat D(k,\xi).
$$

There is a small but important issue here. The parameter $s(h_D)$ reading $\widehat D$ in $B$ might lie outside $J$. We cannot simply assume that $X$ is definable over $J$. Instead form the mask on $k$ of this predicate by §4 in $B$, using that outside parameter and bounding quantifiers defining the pairing by $s(k)$. This mask is a restriction of $r[p]$. By (D) it equals $r[h_X]$ and its name is at most $r<s(k)$. It is therefore in $J$, gives a set $X$ of $M_J$, and supplies an old row for (*) at once.

Now let $C$ be any club in $\theta$ in $M_J$. Pull back its unary predicate too. In $(I,D,X,C)$ and its extension use (*) with these three fixed choices. The predicate $\widehat C$ is closed unbounded in $J$ in the order sense. In particular $k$ belongs to it, since $k$ is a nonzero limit and $C$ is unbounded below $k$. The extension satisfies
$$
 \exists\alpha\ \bigl(\widehat C(\alpha)\ \land\
      \forall\xi<\alpha\ (\widehat D(\alpha,\xi)
                           \leftrightarrow \widehat X(\xi))\bigr)
$$
with witness $k$. Elementarity gives a witness in $I$. This works for every club with the **same** $X$. Translating back proves stationarity in $M_J$, as desired. The order definition of a club here uses closure at nonzero limits with cofinal intersection below them, a first-order condition on the predicate and the order.

Thus $M_J$ satisfies ZFC with an ineffable cardinal. Formalizing the constructions on sets in ZFC and applying soundness gives the claimed consistency implication. In particular, if ZFC is consistent, it cannot prove ClosedReplay, by the second incompleteness theorem.

## 8. A stronger lower bound via small models

The point of continuing is to check how close the downward closure rule gets to an actual measure. We can collect its decisions on any family of size $\theta$ in the interpreted universe. This suffices for Gitman's super Ramsey criterion. I give the details because the interpreted universe can have nonstandard natural numbers and an external construction of a chain alone would leave a gap.

In this section write $W=M_J$. Phrases such as "of size $\theta$" and "$H_{\theta^+}$" refer to $W$. We will distinguish a predicate on this universe from a set existing in it.

### 8.1 Bounded calculations in the target

A fixed first-order assertion about $W$ translates into a bounded calculation in $B$ by §6 and relativization to $J$, with bound $s(k)$. We can allow additional bounded formulas of $B$ as predicates on the relevant codes, even with parameters from outside $J$, provided the predicates are invariant under changing representatives.

**Collection of bits.** Any such bounded $B$ test on labels below $k$ gives a subset of $\theta$ belonging to $W$. Tabulate its mask on $k$ in $B$. Condition (D) on $r[p]$ puts its name below $s(k)$, so it is available in $J$. Apply §7.1. Likewise for a fixed finite number of coordinates below $k$, by coding with $\pi$ in $J$. To form the mask of the codes, existentially quantify the coordinates below $k$ and evaluate the pairing definition in $J$. All those quantifiers are bounded in $B$.

**Collection of short sequences.** Set $H=H_{\theta^+}^W$. Suppose a bounded $B$ test as above uniquely specifies an element of $H$ for each index below some $\gamma\le\theta$ of $W$. Then the entire sequence belongs to $W$, and even to $H$. In $W$ fix a surjection $P(\theta)\to H$ and a well-order of $P(\theta)$. These exist since each element of $H$ can be coded by a well-founded pointed relation of size at most $\theta$. For each index take the first subset coding the specified object. The relation giving all bits of all these subsets is again a bounded $B$ test, with quantification over $W$ interpreted by codes in $J$. Collect the binary relation by the preceding paragraph. In $W$ decode the sequence. Its transitive closure has size at most $\theta$, so it belongs to $H$. Uniqueness of the objects here and below is up to equality in $W$.

### 8.2 The measure predicate

For a subset $X$ of $\theta$ in $W$ let $z$ be its unique mask in $J$ on $k$. Let $h$ be the unique old row with $r[h]=z$. Define
$$
                            U(X)\quad\Longleftrightarrow\quad s(h)[k]=1 .
$$
The empty set has the old name zero. For all other sets we have $0<h<r$, and $r[h]\ne0$ detects an old positive name by (R), including its outer blank padding. This is therefore a bounded $B$ test on $W$ codes. It is exactly the test $k\in\widehat X$ from (*). We have not asserted that $U$ belongs to $W$.

The following properties hold for all relevant objects of $W$.

* $U$ is a proper ultrafilter predicate. Complement, intersections and inclusions transport by (*) and can be tested at $k$. Singletons fail and tails pass.
* Intersections of sequences of $U$-sets of length $\bar a<\theta$ belong to $U$. Extend the binary incidence relation of the sequence and the intersection predicate together. Each fixed index $i<a$ has the same extended section as the separately extended subset at $i$, by (*) applied to their equality. There are no new indices below $a$, so $k$ lies in the extended intersection.
* For a $\theta$-sequence of $U$-sets the diagonal intersection belongs to $U$. The same calculation at $k$ now requires membership in exactly the sections indexed by $i<k$, again all old indices. This is normality.
* For every $\theta$-sequence of subsets of $\theta$, the set of indices on which $U$ holds belongs to $W$, by collection of bits.

In particular $\theta$ is strongly inaccessible in $W$. For clarity, if $W$ had an injection $\theta\to P(\beta)$ for $\beta<\theta$, consider its $\beta$ coordinate tests on $\theta$. Collect the decisions of $U$ on them as a set of bits in $W$. Intersect the $\beta$ many chosen sides. This is a $U$-set, yet has at most one point. Regularity was proved in §7. Hence $\theta^{<\theta}=\theta$ in $W$.

### 8.3 Closing a small model under these decisions

Fix $T\subseteq\theta$ in $W$. We want a transitive $N\prec H$ of size $\theta$ in $W$, containing $T$ and all ordinals through $\theta$, closed under sequences of length less than $\theta$ in $W$, with a weakly amenable $N$-ultrafilter on $\theta$.

In $W$ fix Skolem functions for the set structure $(H,\in)$ using its satisfaction relation and a well-order. Use the entire internally indexed family of these functions. For a set $Y\in H$ of elements of $H$, define an enlargement $F(Y)$ by taking the union of the following collections.

1. $Y$, the elements of $\theta+1$, and the single element $T$.
2. All outputs of the Skolem functions on tuples from $Y$, and all sequences in $W$ of length less than $\theta$ from $Y$.
3. For each $\theta$-sequence of subsets of $\theta$ belonging to $Y$, its set of indices selected by $U$.

The first two collections are in $H$ and have size at most $\theta$ by the cardinal arithmetic just proved. For the third, enumerate the relevant members of $Y$ in $W$ by at most $\theta$ indices. Their decision sets exist individually by §8.2 and the list belongs to $H$ by §8.1. Thus $F(Y)$ exists in $H$, and its graph on such $Y$ is a bounded $B$ test. All functions fixed in $W$ can be used as parameters via their codes, even if the functions themselves are too large to lie in $H$.

**The chain exists in $W$.** Start with the empty set, use $F$ at successors and union at limits, for length $\theta$. The predicate on a history saying it obeys these instructions is a fixed bounded $B$ calculation on codes in $J$. For histories of lengths at most $\theta$, two such histories agree on their common part. A first disagreement would contradict the recursion rule. Least disagreements exist by bounded minimization in $B$, including at lengths not externally well-founded.

If some length at most $\theta$ admitted no history in $H$, take the least such length by the same minimization, representing indices by points through $k$. The empty and successor cases are immediate from the construction (at a limit index the preceding history has a union in $H$). At a limit length $\gamma$ each entry at $\xi<\gamma$ is uniquely specified by the existence of a history of length $\xi+1$ with that entry. This is a bounded $B$ test. Collect the entire sequence by §8.1. It is in $H$ and agrees with all the shorter histories, a contradiction. This argument avoids any assumption that ordinary external recursion works along the order of the model.

Let $N$ be the union of the stages, in $W$. Closure under the internal Skolem functions gives $N\prec H$ in $W$. Regularity of $\theta$ puts the range of each shorter sequence of members in one stage, so the sequence itself is in the next stage. Also $N$ has size $\theta$ and is transitive. Indeed a nonempty $x\in N$ is the image of $\theta$ by a surjection in $H$, hence by one in $N$, and all indices are present. The empty set poses no issue. These facts give a $\theta$-model in the usual sense, since $H$ satisfies ZFC without Power Set with Collection.

The restriction $U_N=\{X\in N:X\subseteq\theta\text{ and }U(X)\}$ is a **set in $W$**. Enumerate the relevant members of $N$ in $W$ and apply collection of bits. It is an $N$-ultrafilter by §8.2. For every $\theta$-sequence of subsets in $N$ which is itself in $N$, its set of accepted indices belongs to $N$ by step 3. Equivalently for each $Y\in N$ of size $\theta$ in $N$, $Y\cap U_N\in N$, using an enumeration in $N$ and discarding non-subsets. This is weak amenability.

Gitman's Proposition 2.8(5), a theorem of ZFC applied **inside $W$**, now gives that $\theta$ is super Ramsey there. The construction works for every $T\subseteq\theta$ of $W$. Using the internal Skolem functions and collecting the chain inside $W$ are important for this application. A proof that produced only an externally elementary submodel for standard formulas would be insufficient.

## 9. What the result isolates

* The same $K,S$ rows, order observations, moving copy and exact replay at a skipped input occur in the ZFC example. The separating clause is closure under restrictions.
* In the lower proof one needs (D) only for restrictions of the replay of the constant one map of length $k$. Its name is $K_b[1][k]$ for any $b>k$ in $A$. Thus one may weaken step 3 to this one map, for example seeding $b>k$ and its required intermediate names in both versions. The general lower-set formulation avoids distinguishing this test map.
* The lower proof would still work if $r$ were supplied separately with (R), (D) and $r<s(k)$. It does not show that producing $r$ at the skipped point is independently strong. That equation connects the finite phenomenon directly to anticipation by an embedding.
* The algebra has substantial expressive power. Names are extensional, blanks are observable, $K$ builds prefixes, and $S$ supplies bounded abstraction. The same operations alone do not account for the separation. No finite witness includes a satisfaction predicate, a list of logical axioms, or a scoring rule. This remains more complicated than a one-product Laver table.
* The remaining calibration question is why decisions on $\theta$ many sets can be collected while the full measure might be missing. The latter is indexed by $P(\theta)$ rather than by $\theta$. The argument supplies no such collection and proves no measurable lower bound, much less a supercompact one.

### One-round test

The companion program [check-replay-restrictions.py](check-replay-restrictions.py) implements the rounds and constructs a positive one-round example. It uses labels $k=3$, $L=4$, $r=100$, $s(k)=200$, $s(L)=201$ and $s=1000$. In the target the only nonzero values of $r$ are $1,5,4$. The map $r[4]=4$ has entries $1\mapsto1$ and $2\mapsto1$. Target row $3$ has the sole entry $2\mapsto2$.

Change just that last entry to $2\mapsto1$. Now row $3$ is a restriction of row $4$ and has no replay preimage. Both examples pass the one-round plain test, including 8,704 column equations each. Only the original passes the one-round closed test. The program checks the finite convention and this distinction. Neither example is claimed to continue to all depths.

### References and scope

The finite formulation and the reductions above are the content of this draft. These references supply background results. The reductions require separate verification.

* Joel David Hamkins, [A class of strong diamond principles](https://arxiv.org/pdf/math/0211419), pp. 1–2, for Laver anticipation.
* Andrew Marks, [Set Theory](https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf), discussion of Jensen's diamond and constructibility.
* Thomas Jech, [Iterated Ultrapowers and L[U]](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/19-iterated_ultrapowers_and_LU.pdf), Chapter 19, especially Theorem 19.3 on GCH.
* [Combinatory Logic](https://plato.stanford.edu/entries/logic-combinatory/), Stanford Encyclopedia of Philosophy, for classical bracket abstraction. The cutoff and blank conventions in §4 are specific to this construction.
* Peter Holy, presenting joint work with Philipp Lücke, [Small embedding characterizations of large cardinals, and internal large cardinals](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf), for the list formulation of ineffability.
* Victoria Gitman, [Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723), Definition 1.5, Proposition 2.8(5) and Theorem 3.16. The proof of Theorem 3.16 uses a related small-model argument starting from an actual normal measure.
