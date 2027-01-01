> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/two-jumps.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Two jumps from one missed point

Supercompact project · 26 December 2026 · Research proof draft

**Proposed bounds.** For the finite principle below I get, over ZFC,

$$
   \exists\text{ a supercompact}\ \Rightarrow\ \exists\text{ a measurable}
   \ \Longrightarrow\ \mathsf{TwoJumps}
   \ \Longrightarrow\ \operatorname{Con}(\mathsf{ZFC}).
$$

Both arguments are proof drafts for independent scrutiny. The upper bound uses a normal ultrapower twice. One measurable cardinal suffices. There is no scoring rule, input predicate, recursion on tests, or system of set-theory axioms in a witness. The price is a richer algebra than the single product in Path. I have no such result for pure left distributivity.

The main change is that a missing input of a copied map supplies **the old application table**, including the old copying map. The two copies start at the same point and have separate jobs. One moves a proposed unbounded family of different short restrictions across the gap. The other makes the first occurrence of any such restriction impossible on the far side of the gap.

## 1. A finite game of building maps

Use a finite linear order of labels. A table on an initial segment assigns each label $f$ a partial map $x\mapsto f[x]$ on that segment. Require

$$
             f[x]=y\quad\Rightarrow\quad x,y<f.
$$

There can be repeated maps. The labels themselves are available as arguments and values.

### The operations

The notation below is a specification for working with finite tables for a bounded number of steps. A symbol producing a map returns a label. Constructors are deterministic within each table. Write $\simeq$ for equality including simultaneous undefinedness, with strict evaluation of expressions containing undefined subexpressions.

| Constructor | Law on the indicated arguments |
|---|---|
| Single arrow $a\to b$ | The row with only $a\mapsto b$. This particular name is common to all tables in which $a,b$ occur. Order these names by the lexicographic order of $(\max(a,b),a,b)$. |
| Constant $K_t(a)$ | $K_t(a)[x]=a$ for $x<t$, undefined otherwise. |
| Prefixes $T_t$ | $T_t[x]$ is a name for the identity below $x$ if $x<t$, undefined otherwise. |
| Sources $P_t$ | On single-arrow names $u=(a\to b)<t$ return $a$. Undefined elsewhere. |
| Parallel application $f*g$ | $(f*g)[x]\simeq f[x][g[x]]$. |
| Subtraction $f-g$ | Keep $f[x]$ precisely at the inputs where $g[x]$ is undefined. |
| Inversion $f^\dagger$ | Reverse the arrows, retaining the first preimage if several arrows end at the same place. |

In particular $f*g$ opens the map returned by $f$ and applies it to the result of $g$. Ordinary composition on any bounded interval is $(K_t(f)*g)[x]=f[g[x]]$ for $x<t$ wherever defined. Inversion is the usual first partial inverse on an ordered domain. It acts on one map. There is no choice of a rule for evaluating earlier rows.

### Exactly what a finite check means

For clarity, the laws are local identities. There is no demand for a finite order closed under pairing on *every* label. Use the following convention throughout.

Start with the named labels below. In one round retain all available labels and adjoin every result of applying any constructor or evaluating any row on available labels, in any table on which the inputs live. An output label is now usable in any table containing it. The constructor columns are partial tables of labels too. For $n$ rounds require all the laws on the labels available at the **start** of the round. Constructors on those inputs must exist, in the same table. A displayed identity is checked on its free input labels, including any nested evaluations it displays. For instance the parallel application rule is tested on triples $f,g,x$, and the outside evaluation on the right must actually work if the left side is defined.

Here are the precise local readings of the potentially ambiguous entries.

* $a\to b$ is defined in each applicable table, is greater than $a,b$, and has the stated value at $a$ and no value at any other tested input. Compare every two tested pairs, also across tables. Require the same label for the same pair.
* $T_t[x]$ is defined exactly when $x<t$. In that case $T_t[x][y]$ equals $y$ for $y<x$ and is undefined for $y\ge x$.
* $P_t[a\to b]\simeq a$ if $a\to b<t$ and is undefined otherwise. Conversely if $P_t[u]=a$ then $u<t$, $u[a]$ exists and the single-arrow constructor on $a,u[a]$ exists and gives $u$.
* If $f[x]=y$, require $f^\dagger[y]$ defined and $f^\dagger[y]\le x$. Whenever $f^\dagger[y]$ is defined require $f[f^\dagger[y]]=y$. These are the two local inverse laws. They do not quantify over the unused part of a proposed table.

A **copy** from one table to another is an increasing map from source labels to target labels that commutes with the constructors, and preserves and reflects application including undefinedness. On tested inputs require the copy defined and strictly increasing. For a constructor $F$ require $h(F(\bar x))=F(h\bar x)$ with both sides defined. For application require $h(f)[h(x)]$ defined exactly when $f[x]$ is defined, in which case $h(f[x])$ must exist and equal it. This definition applies to maps stored as rows even when the source, target and storage table differ.

### The jump

Take three tables $A,B,C$ on nested initial segments of the common order, in that order. Name $k\in A$, $p,L\in B$, $s\in C$. Read $s$ in $C$ and put

$$
                        r=s[L][k] \qquad\text{in }C.
$$

Seed the rounds with $k,L,s,p,s[L],r$ and two distinct labels below $k$. Require the displayed evaluations defined. The row $p$ in $B$ and the row $s$ in $C$ must be copies

$$
               A\xrightarrow{\ p\ } B\xrightarrow{\ s\ } C.
$$

Both fix every tested label below $k$ and take $k$ strictly upward. In $B$, $L$ is defined precisely below $k$ and takes values below $k$ on tested inputs. All these requirements, like the laws above, are checked on available inputs. In particular both copies are tested on $k$.

The one additional law is **replay**. For tested $f,x$ in $B$ require
$$
       r[f]\text{ defined},\qquad r[f][x]\simeq f[x],
       \qquad r[f]<s[k].
$$
The left evaluations are in $C$. The right evaluation is in $B$. The bound is redundant in a full table. It follows from $L$ taking values below $k$, the copying of that fact, and regression. It is written explicitly to avoid a depth convention in the finite version.

**TwoJumps.** For every positive $n$ one can play $n$ rounds.

Thus $s$ sends a row to a transported copy, whereas the skipped input $k$ of $s[L]$ returns an arrow sending every row to an exact replay on the **old inputs**. In particular $r[p][k]=p[k]>k$. In the limiting calculation $s[p][k]=k$, because $p$ fixes everything below $k$ and this fact transports to all inputs below $s[k]$. The same old arrow acts differently at the gap depending on how it was copied.

A witness consists entirely of finite arrays, segment lengths and distinguished indices. Number the labels consecutively from zero. Bounded loops on the witness and $n$ check the conditions, so this is a $\Pi^0_2$ statement. The rounds measure closure under actual products.

## 2. The upper bound

I first build infinite tables. A finite calculation in them uses only finitely many names.

### 2.1 An ordinary table

Let $\lambda>\kappa$ be a strong limit cardinal, for example the supremum of the finite beth iterates starting at $\kappa$. On ordinals below $\lambda$ name every partial function with domain and range bounded below $\lambda$, giving it a label strictly above a bound for both. Some labels may be unused, in which case give them the empty row. Choose one designated name for each distinct graph, using it whenever a constructor produces that graph. Arrange also that functions bounded below $\kappa$ have names below $\kappa$, and functions supported on a common bounded segment have names bounded together. This last property is needed for the prefix rows.

Here is an explicit arrangement. Reserve a definable cofinal class of labels for single arrows. For example let $r(x,y)$ be the ordinal index of the pair in the max-then-lex order, starting at zero, and use $\omega\cdot(r(x,y)+1)+1$. These labels exceed both coordinates and remain below every uncountable initial ordinal containing the coordinates. For the other maps group by least ordinal $\beta$ bounding all arguments and values strictly. Put each group in a fresh interval of limit ordinals above $\beta$ and all earlier groups. Below any infinite cardinal $\mu<\lambda$ the total number of graphs on segments of size at most $\mu$ with bound at most $\mu$ is at most $2^\mu$. The ordinal lengths needed through such a stage have cardinality at most $2^\mu$. This proves the boundedness assertions at $\lambda$ and at the inaccessible $\kappa$. Give singleton maps their reserved labels. All operations have bounded graphs, including $T_t$ by the common bound on names and $P_t$ by regression. Choose the designated name of the resulting graph each time. Call this table $D$.

### 2.2 A first construction from supercompactness

Let $\kappa$ be supercompact. For this construction take $\lambda$ strong limit of cofinality greater than $\kappa$, for example the supremum of a strictly increasing continuous beth sequence of length $\kappa^+$ starting above $\kappa$. Put $A=D$. Choose $j:V\to M$ by a supercompact measure with critical point $\kappa$, $j(\kappa)>\lambda$ and at least $\lambda$-sequence closure. Put $B=j(D)$ and $\nu=j(\lambda)$. The reserved pair labels are absolute between transitive models because the ordinal indexing of the well-order of pairs is absolute.

Let $p_0=j\upharpoonright\lambda$. It copies $A$ to $B$. The graph is in $M$ by closure. Its range is bounded below $\nu$, since $M$ computes $\operatorname{cf}(\nu)=j(\operatorname{cf}(\lambda))>j(\kappa)>\lambda$. Thus it has a label $p$ in $B$.

For a table $B$ on $\nu$ write $F_B=(\nu,E_B)$, where $E_B(f,x)=f[x]$ in $B$ with the given partial domain. Choose a second supercompactness embedding $i:V\to N$ with critical point $\kappa$, $i(\kappa)>\nu$, and
$$
                            i(\ell)(\kappa)=F_B
$$
for a supercompact Laver function $\ell:\kappa\to V_\kappa$. The ability to anticipate an arbitrary set with the closure target as high as desired is Laver's theorem.

Here is how to turn anticipation of graphs into anticipation of rows. In $B$, every partial function with domain and values bounded below $\kappa$ has a name below $\kappa$, since those graphs and their designated names in $D$ are fixed by $j$. For any table $(t,E)$ with $t<\kappa$ and $E:t^2\rightharpoonup t$, choose for each $f<t$ the first name below $\kappa$ having exactly the graph $x\mapsto E(f,x)$ in $B$, with no other entries. Choose the first name below $\kappa$ for the map on $t$ sending $f$ to that name. It exists by regularity of $\kappa$. Denote the result by $q_B(t,E)$, with a default empty name for invalid inputs. The choice of first name is only for making a definite function in the proof.

Form the sequence $d(\alpha)=q_B(\ell(\alpha))$ for $\alpha<\kappa$. This sequence belongs to $M$ by closure and is a bounded graph on $\nu$. Hence there is a $B$ row $L$ with exactly that sequence as graph. Apply $i$ in $V$ to the definition of the sequence. The statement about the availability of names below $\kappa$ was true in $V$, so in $N$ the image rule works for every table of length below $i(\kappa)$ there. It works in particular for $F_B$ at the missed position. Therefore in $i(B)$ the value $r=i(L)[\kappa]$ is below $i(\kappa)$ and
$$
                 r[f][x]\simeq E_B(f,x)\qquad(f,x<\nu).
$$
Every $r[f]$ is defined even for an empty row. This is the whole application table at one missed input. No arbitrary filling of omitted entries was used.

### 2.3 Storing the outside copy

The last map $s_0=i\upharpoonright\nu$ copies $B$ to $i(B)$. It need not have a name there. Extend $i(B)$ above its field $\eta=i(\nu)$ by putting $s_0$ at label $\eta$ and continuing the naming construction to a strong limit cardinal of $V$ above $\eta$. The ordinal $\eta$ is a limit, closed under the reserved pairing function, even if its cardinal properties change outside $N$. Every entry in the new row uses arguments and values strictly below $\eta$.

To see that this extension is legitimate, first keep every old row and put no additional entries in it. Reserve the single-arrow labels of all new pairs, which exceed all old labels. Give all other bounded graphs needing a name fresh limit labels above $\eta$ using the construction in §2.1, in $V$. Retain all old constructor answers on old arguments. New prefix rows can use the existing identity rows for old cutoffs and fresh names for new ones. The naming bound in §2.1 still holds above $\eta$. Hence all remaining operations on new arguments can be supplied by actual graph operations. The old inverse and difference equations persist, since no old row has gained an entry. Old source lists have the same single-arrow names below their cutoff as before. Call the extension $C$ and the new outside label $s$. The diagonal equation is now literally $r=s[L][\kappa]$ in $C$.

To obtain the finite calculation, take the seeds and perform $n$ rounds in the three actual tables. Include the finitely many intermediate values occurring in the checks of equations, including the copies of constructor values. Keep the induced suborders and all entries used in the tests, numbering the union in increasing order. Additional labels used solely to verify a test are not extra seeds. By induction the labels generated in each of the first $n$ rounds are unchanged. This proves the supercompact upper bound.

### 2.4 Reducing the assumption to one measurable cardinal

This refinement bears particularly close checking. The point is to make the table to be replayed small **inside** the ultrapower before choosing its representing function. The first copy must still be an actual row of that small table.

Let $i:V\to N$ be the ultrapower by one normal measure on $\kappa$. Use the usual transitive collapse. Then $N$ is closed under $\kappa$-sequences from $V$, $i(\kappa)$ is inaccessible in $N$, and every member of $N$ is $i(g)(\kappa)$ for a function $g$ on $\kappa$. Build $D$ on $\lambda$ as in §2.2.

* In $V$ choose an elementary substructure $H$ of a sufficiently large $H_\chi$ of size $\kappa$ containing $D,\lambda,\kappa$ and all ordinals below $\kappa$. Let $A$ be the collapse of $D$ in the transitive collapse of $H$. Its field is the order type $\alpha$ of $H\cap\lambda$, of size $\kappa$, with $\kappa<\alpha$. The $\kappa$-sequence enumerating the images $i(\xi)$ for $\xi\in H\cap\lambda$ belongs to $N$ by closure.
* Inside $N$ take an elementary substructure $K$ of a sufficiently large $H_\psi^N$ containing $i(D),i(\lambda),i(\kappa)$, all ordinals through $\kappa$ and all those enumerated images. Take $K$ closed under $\kappa$-sequences in $N$ and of size less than $i(\kappa)$ there. This is possible by taking a chain of hulls of length $\kappa^+$ in $N$, adjoining all $\kappa$-sequences from each preceding hull. Inaccessibility bounds the sizes. Take $\psi$ regular large enough to contain all objects and sequences in question.
* Let $B$ be the collapsed $i(D)$ in the transitive collapse of $K$. Its field $\nu$ is the order type of $K\cap i(\lambda)$, less than $i(\kappa)$ in $N$. Its cofinality in $N$ is greater than $\kappa$. Indeed a list of at most $\kappa$ labels can be pulled back to $K$ and bounded there by closure, elementarity and $\operatorname{cf}^N(i(\lambda))>\kappa$. In particular $\alpha<\nu$. Both collapses retain the common pair labels. The definition by ordinal rank in a specific well-order of pairs is absolute for the transitive collapses containing all ordinals up to the relevant arguments.
* Map the label corresponding to $\xi\in H\cap\lambda$ to the label corresponding to $i(\xi)\in K\cap i(\lambda)$. This is a copy $p_0:A\to B$ by the two collapses and elementarity of $i$. It fixes the ordinals below $\kappa$ and moves $\kappa$, because $K$ contains $\kappa$ itself strictly below $i(\kappa)$. Its graph belongs to $N$ by the enumeration above and is bounded in $\nu$.

Why are the necessary names available in $B$? Every partial function in $N$ of size at most $\kappa$ on the collapsed labels lifts, entry by entry, to a set of pairs in $K$ by closure. Its lifted arguments and values are bounded below $i(\lambda)$, and $i(D)$ has a name for the lifted graph. Elementarity supplies one in $K$. Its collapse has exactly the desired graph. In particular this gives the name $p$. Moreover every graph bounded below $\kappa$ in $V$ already has a name below $\kappa$ in $D$ fixed by $i$ and by the second collapse.

Now $F_B\in N$ has rank below $i(\kappa)$. Choose a representative $\ell:\kappa\to V_\kappa$ such that $i(\ell)(\kappa)=F_B$, replacing invalid values on a measure-zero set. Form the sequence $d$ as in §2.2. Since it is a $\kappa$-sequence of ordinals below $\kappa$, it belongs to $N$, and the preceding lifting argument supplies $L$ in $B$. Apply $i$ to $B$ and use §2.3 unchanged. This time no universal Laver function has been used. A representative for this specific table suffices.

## 3. From finite calculations to an algebra

This section and the rest of the proof take place in ZFC. Take a nonprincipal ultraproduct of one successful finite diagram for each depth. Treat every partial operation as undefined off its graph. Restrict to labels obtained from the seeds by actual finite expressions in the operations of all three tables, including application. A result in one table is admitted in all tables containing its label.

Every fixed finite list of such labels is available after a fixed finite number of rounds on an ultrafilter-large set of indices. This follows by induction on the expressions, using only finite intersections. Hence every local law holds on **all** inputs of the resulting generated structure. For a nested expression witnessing a requirement its intermediate values are in the generated structure as well. For instance a preimage needed for inversion is obtained by applying the inverse row. For $P_t$ the converse clause explicitly produces the pair coordinates. The three fields are still nested initial segments of the common generated order. We have genuine total copies $p:A\to B$, $s:B\to C$ on their respective source fields.

The generated order need not be externally well-founded. Any use of least elements below will be justified internally. Write $I=\{x:x<k\}$, with its order, pair operation and application inherited from $A$. On small arguments the atomic application facts agree across the three tables by copying and regression. For $x,y<k$ the pair $x\to y$ is fixed by $p$ since the single-arrow constructor is shared. Hence $x\to y<k$, as every label of $A$ at least $k$ moves under $p$. Since $x\to x>x$, $I$ has no last element and has at least two elements.

## 4. How much can one calculate with the operations?

Use the language of order, the ternary graph $f[x]=y$, the definedness predicate $f[x]{\downarrow}$ and the ternary graph $u=x\to y$. A bounded quantifier here ranges below a given parameter or variable. No assertion of elementarity occurs in the game.

**Calculation lemma.** In each infinite table obtained in §3, a bounded formula on a bounded box of inputs has a partial identity on its satisfying tuple codes as a row. Every copy preserves and reflects these formulas. Nonempty bounded definable sets of single labels have least elements.

Here and below one can uniformly bound all variables of each particular bounded calculation by one label $b$, leaving variable upper bounds as order tests. A larger label always exists by single-arrow formation. Bound nested tuple codes by iterating $u\mapsto u\to u$ from $b$, using the order rule. Use a larger bound for scratch arguments when necessary. When copying this calculation use the images of these same bounds. All the required interval inclusions persist.

Here are details of the proof.

1. Identity on $[0,t)$ is $T_u[t]$ for $u>t$. Composition on such a domain is bounded parallel application as in §1. On a bounded domain, a map $f$ gives a partial identity on its domain by subtracting $f$ from the identity and subtracting the result from the identity. The domain of $f^\dagger$ is the range of $f$, by the two inverse laws. Restrict any range test to the desired box.
2. Code tuples by right-nesting the single-arrow constructor. The first projection from pair codes below $t$ is $P_t$. The second is $\mathrm{id}_{<t}*P_t$. These are defined exactly on pair codes by the converse law. Iterated bounded composition yields every coordinate. Intersect the respective domains and test the coordinate bounds. This last test uses composition with the identity on $[0,b)$. This gives a partial identity exactly on the valid codes. One coordinate needs no pairing.
3. For variable columns $F,G$ on these codes, pointwise application gives the column $F[x][G[x]]$. Order $F[x]<G[x]$ is tested by applying $T_b\circ G$ pointwise to $F$, for a sufficiently large $b$. Equality of bounded outputs is mutual failure of strict comparison, restricted to inputs where both exist. The graph of pairing is tested by its projections. Regression bounds outputs of application by the input row label. This deals with all atoms.
4. Subtraction on partial identities gives relative complement and intersection, hence Boolean operations. For an existential quantifier, put the bound variable first in the tuple. Restrict the second projection to the satisfying codes and take the identity on its range. The output consists of exactly the tuples having a witness. One may carry an unused free coordinate throughout for sentences. For a quantified subformula with a shorter list of actual free variables, keep every ambient free variable as a dummy column if necessary. Thus each Boolean combination is made on a common box.
5. This is a construction from the displayed operations. It is uniform in the parameters and the chosen bounds. On copying, every intermediate label goes to a label carrying out the corresponding calculation in the target, including taking ranges there. For the final tuple use preservation of definedness. The target calculation really does consider all its inputs below the transported bounds, even those missed by the copy. This proves bounded preservation and reflection.
6. If a single-coordinate identity has nonempty domain, restrict a constant to that domain by composition. Apply its inverse to the constant value. By the inverse laws this is the least member. No external well-order has been used.

In item 2, an intersection for a tuple of length greater than two includes the tests that every required nested second coordinate is itself a valid shorter code. Different tuple orderings require only reassigning the variable columns in the construction, so item 4 does not presume an extra permutation operation.

## 5. The two uses of the jump

All references to definability in $I$ allow parameters from $I$ in the small language of §4. Every such formula becomes bounded in $A$ on restricting all quantifiers to labels below $k$. The same calculation is available for every formula, with no fixed complexity bound in the limiting argument.

**Least elements and bounded images.** Every nonempty definable subset of $I$ has a least element by §4. Every definable function into $I$ on a definable subset of an interval $[0,a)$ with $a<k$ has bounded image in $I$. For suppose the image were cofinal. Copy the relativized assertion by $p$. In $B$ the function now takes values cofinal in $p(k)$, but the entire input interval below $a$ is fixed and the same in both tables. Its domain and each individual output on that interval are unchanged, by preservation with those parameters. Thus it has no value at least $k$, a contradiction. The same proof works on bounded finite powers by pairing. Throughout, $p(x)$ and $s(x)$ also denote the row values $p[x]$ and $s[x]$.

For $a<k$ write $D_a(f)$ for the restriction of the domain of $f$ to $[0,a)$. Call a label **first at $a$** when no earlier row has the same $D_a$. This is a bounded condition on that label and $a$.


**No new first label in $B$.** Suppose $z\ge k$ in $B$ were first at $a$. Then $s[z]$ would be first at $a$ in $C$, by §4. Yet $r[z]<s[k]\le s[z]$, and on each $x<a$,
$$
     r[z][x]{\downarrow}
      \quad\Longleftrightarrow\quad z[x]{\downarrow}
      \quad\Longleftrightarrow\quad s[z][x]{\downarrow}.
$$
The first equivalence is replay. The second uses $s[x]=x$ and reflection of application. This contradicts firstness. Notice that simply reusing the **number** $z$ in $C$ would not work. A label above the gap can mean something entirely different in the next table. The new row $r[z]$ gives exactly the missing comparison.

**Every bounded definable subset of $I$ is named inside $I$.** For such a subset of $[0,a)$, §4 supplies a row in $A$ with the desired trace. Choose its first representative in $A$ by bounded minimization up through that row, permitted by §4. If this label were at least $k$, its $p$-image would be first at $a$ in $B$ and at least $p[k]>k$, which was just ruled out. So a representative lies below $k$.

**One common bound for all first representatives.** Let $F_a$ consist of the labels of $I$ first at $a$. This is definable in $I$. If $F_a$ were cofinal in $I$, the bounded assertion of cofinality below $k$ in $A$ would give cofinality of the first representatives below $p[k]$ in $B$. In particular there would be one at least $k$. Again this is impossible. Thus
$$
              \text{for each }a<k,\quad F_a\subseteq [0,b)
              \quad\text{for some }b<k.
$$

These are different uses of the two arrows. The first takes a cofinality statement across a gap. The second supplies two realizations of one old row in the same target, with different bounds on their labels. The use of the first inverse for choosing a least element occurs in the proof of §4. No operation listing the first representatives or collecting an entire family of domain patterns was assumed.

## 6. Building a model from the bounds

For completeness, the following gives the model argument rather than assuming that the preceding closure properties automatically imply consistency. It uses definability inside the one ordered structure $I$. In particular none of the graphs in this section are part of a finite witness specification.

### 6.1 Small sets and coding

Call a definable subset of $I$ **small** if bounded, allowing parameters throughout. Finite tuples are coded by nesting the injection $x\to y$. A product of small sets is small by the bound on pair labels. Finite tagged unions are small too. Images of small sets by definable functions are small by §5. If for each element of a small index set a definable family gives a small set, its union is small. Indeed choose for each member the least strict bound for that member and use the image bound. This applies to uniformly defined families and is all that will be needed.

Every small set $D$ has a small definable parameter space for its definable subsets, with a definable incidence relation giving each such subset exactly once. Take $a$ strictly bounding $D$. Use the elements of $F_a$ whose traces are contained in $D$, with incidence $x<a$ and $f[x]{\downarrow}$. Section 5 proves both completeness for definable subsets and smallness. In particular all definable relations on a fixed small set can be quantified over by single labels. For arbitrary small sets one can use a pair consisting of a bound and a row. Checking equality of decoded sets is first-order in $I$. Codes for bounded relations, pointed graphs, functions and families can be combined by the same pairing. We do not need a truth predicate for definability. Every quantified code describes a definable relation, and each bounded definable relation has a code.

### 6.2 Pointed graphs

Use as objects small directed graphs with a distinguished root. Write $v\prec u$ for a child of $u$. Require **internal well-foundedness**, meaning that each nonempty definable subset of the vertex set has a vertex with no child in that subset. This is a first-order test in $I$ by §6.1. External well-foundedness is neither assumed nor needed. For a vertex $u$ write $G_u$ for the same graph with $u$ as root. Unreachable vertices cause no problem.

Identify two objects when there is a bisimulation relating their roots. A bisimulation is a relation for which every child on either side has a related child on the other. Quantify only over coded relations, which is possible on the small product. Identity, reversal and relational composition prove equivalence. Composition is definable and small. Put $H\in G$ if $H$ is equivalent to some $G_v$ with $v$ a child of the root. Bisimulation makes this independent of representatives. For extensionality, if two roots have the same children up to equivalence, the relation of equivalence between their vertices is definable and is itself a bisimulation on the pairs it contains. Adjoining the pair of roots works, since all their children match. This proves extensionality.

Every particular first-order formula about these objects translates to a formula of $I$ by quantifying over valid codes, using bisimulation for equality and the preceding definition for membership. Parameters can be represented by any codes. In particular definable selections of vertices used below count as definable in $I$.

**Assembly.** From a small definable family of coded objects form a new root over disjoint tagged copies of their graphs, linked to the corresponding roots. Section 6.1 bounds the disjoint union. The result is internally well-founded. A nonempty definable subset hitting a component has a minimal vertex there, and otherwise consists just of the new root. The same argument allows adjoining a fresh root over any definable selection of vertices of one graph. No global collapse on an externally ill-founded order is involved.

### 6.3 The axioms

* **Empty set, pairing and union.** Use a childless root, assembly of two objects, and a root over all grandchildren, respectively.
* **Foundation.** In an object with children, consider the definable subset of its vertices equivalent as rooted graphs to some child of the root. A minimal vertex in this subset represents a member disjoint from the object.
* **Separation.** A formula selects a definable subset of the child vertices. Adjoin a root over this subset.
* **Power set.** Use the small parameter space of §6.1 for subsets of the set of child vertices. For each parameter adjoin a root over its selected children, then assemble the resulting objects. Every internal subset is represented. Given an object $Y$ all of whose members are in $G$, select the children $v$ of the root of $G$ with $G_v\in Y$. This selection is definable using a code for $Y$. The corresponding object equals $Y$ by extensionality. Conversely each assembled object is a subset.
* **Replacement.** Given a functional formula on the members of a set, choose the least witness code in $I$ for each child vertex. Such a code exists by definable minimization in §5. The image of this small family is bounded and definable, so assembly gives the range. This works for every standard formula, including formulas quantifying over all graph codes.
* **Choice.** For a set of nonempty sets, represent each distinct member by the least child vertex in its equivalence class. For each of those vertices take its least child. Use the pairing operation on objects to build the usual ordered pairs, and assemble the resulting graph of a choice function. All choices of vertices are definable and the indexing set is small.

**Infinity requires an extra argument.** An externally infinite order alone would not suffice. The order on $I$ has a least element $0_I$, least strict successors, and no last element. It has a nonzero limit element. Indeed if $k$ had an immediate predecessor $b$ in $A$, then $b<k$ would be fixed and would also be the immediate predecessor of $p[k]$ in $B$, impossible since $b<k<p[k]$. The existence of a nonzero element with no immediate predecessor at or below $k$ therefore holds in $A$, witnessed by $k$. If none existed below $k$, the assertion that $k$ is the **first** such element would transport to $p[k]$ in $B$. But $k$ still has the same set of predecessors in $B$ since $A$ is an initial segment. This is a contradiction.

Take the first such limit $w$ in $I$. Use the small graph on $[0,w]$ in which the children of a vertex are all its strict predecessors. It is internally well-founded by minimization. The root represents an inductive set. It contains the empty set, and the successor of every vertex below $w$ is still below $w$ and has the preceding children plus that vertex. This proves Infinity.

Consequently the quotient of these coded rooted graphs is a set model of ZFC. The argument can be made uniformly in the formula codes for Separation and Replacement in the ambient ZFC, by the ordinary recursive translation into the language of the set-sized structure $I$ and induction for the calculation lemma. There is no claim of an externally transitive model. This proves the asserted consistency implication over ZFC. If ZFC is consistent, Gödel's second incompleteness theorem then rules out a ZFC proof of TwoJumps.

## 7. Testing which hypotheses do work

### Two jumps and exact replay without the seven constructors

There is a single finite example working at all depths. Write $[m]=\{0,\ldots,m-1\}$. Take $A=[3]$, $B=[6]$, $C=[18]$, $k=2$, and leave unmentioned rows empty. In $B$ take
$$
 p=4:(0,1,2)\mapsto(0,1,3),\qquad L=5:(0,1)\mapsto(0,0).
$$
In $C$ take
$$
\begin{aligned}
 s&=17:(0,1,2,3,4,5)\mapsto(0,1,13,14,15,16),\\
 r&=12:f\mapsto f+6\quad(f<6),\\
 15&:(0,1,2,13)\mapsto(0,1,2,14),\\
 16&:(0,1,2)\mapsto(0,0,12).
\end{aligned}
$$
Row $6+f$ of $C$ is exactly row $f$ of $B$. This meets both copy equations for application and the entire replay equation. Already the two answers to the same skipped-input question are different. Thus an isolated difference of answers, even with all these copy equations, explains very little strength.

### All the operations without the jump requirements

An ordinary table on the naturals suffices from any fixed finite seed set. Give each pair the odd label $2r(x,y)+3$, where $r$ starts at zero in the prescribed order. For other finite partial maps encode each edge by its pair rank and take the sum of the corresponding distinct powers of two. Twice that sum plus two is an even label strictly above all arguments and values. Use empty rows at other labels. Implement all seven operations by their actual finite graphs. Prefix and source rows are finite too. Forming the finite restriction after $n$ rounds is primitive recursive in the seeds and $n$ by ordinary finite loops and primitive recursion. No unavailable graph needs to be postulated. This tests the operation laws by themselves.

### What is still open

The lower argument needs the combination of rich partial-map calculations, transport and short copies of old rows. It also reveals two losses.

1. It uses only the domain agreement of $r[f]$ with $f$ on the fixed part and the early bound on its label. It would work with a separately supplied $r$ meeting just those requirements. It does not prove that the particular origin $r=s[L][k]$ raises the strength. The stronger equation was chosen to retain the direct supercompact construction and to force actual action at a skipped point.
2. The operators permit bounded quantification in the proof. In particular inversion gives both projection and least elements. They are substantial extra structure compared with the original one-operation question. Dropping all seven has the simple counterexample above. This does not prove all seven necessary. I would next try deleting inversion or replacing it by the inverse of injective rows only. That directly tests how much of the argument depends on collapsing a many-to-one map to its range.

The reduction constructs a model only in the lower proof. Nonetheless the statement asks for a finite portion of a fairly expressive algebra of named partial maps. This is a limitation if the target is a phenomenon as elementary to state as unbounded row periods. The proof gives no equivalence to any specific large-cardinal consistency statement.

### Checks and background

[check-two-jumps.py](check-two-jumps.py) checks all inputs of the 18-label control, inverse and domain operations on all 625 partial self-maps of four points, and the projection step on all 65,536 binary relations on four points. These are component checks. They neither search for witnesses satisfying the full seven-operation jump system nor verify the metamathematical argument.

* Joel David Hamkins, [*A class of strong diamond principles*](https://arxiv.org/pdf/math/0211419), pp. 1–2, for the precise Laver anticipation theorem used in §2.2.
* Itay Neeman, [*Ultrafilters and large cardinals*](https://www.math.ucla.edu/~ineeman/uflc.pdf), §1, for the normal measure and supercompactness background. For the normal ultrapower by $U$, $[\mathrm{id}]_U=\kappa$ by normality. Thus $[g]_U=i(g)(\kappa)$. Given $\kappa$ representatives $g_\xi$, the image of the sequence of representatives restricted to the first $\kappa$ entries, evaluated there at $\kappa$, supplies the sequence of represented values in the ultrapower.
* Harvey Friedman, [*Finite functions and the necessary use of large cardinals*](https://arxiv.org/pdf/math/9811187), especially Lemmas 5.74–5.76, for a related use of first representatives of sections. Sections 4–6 above give a separate argument using the two copies. No numerical lower bound for another principle is imported.
