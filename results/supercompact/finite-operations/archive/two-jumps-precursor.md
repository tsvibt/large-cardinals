> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/archive/two-jumps-precursor.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: retracted. Changes at import: none. Not peer reviewed.

# The earlier two-copy proposal

> [!WARNING]
> Superseded, incomplete proof attempt. The consistency claim in the original opening below is **unsupported for this version**. The draft ends at the missing comparison in §5. Use [Two jumps from one missed point](../two-jumps.md) for the revised statement and argument. Only the original text below the divider is archival.

In the original proposal $p=s[L][k]$ itself copies $A$ into $B$. To contradict firstness of an old row $z$, the proposed proof needs an earlier target row with the same short trace. The ordinal label $z$ need not denote the same partial function in two tables. The revised version therefore stores $p$ in $B$ and uses a separate $r=s[L][k]$ to replay each old row in $C$. The new hypothesis explicitly provides the short copy that the old proof needed. This records the change of problem and leaves the original lower bound open.

---

# Two jumps from one missed point

Supercompact project · 26 December 2026 · Research proof draft

**Proposed bounds.** For the finite principle below I get, over ZFC,

$$
   \exists\text{ a supercompact cardinal}
   \ \Longrightarrow\ \mathsf{TwoJumps}
   \ \Longrightarrow\ \operatorname{Con}(\mathsf{ZFC}).
$$

The proof of the lower bound is new work in this note and needs independent scrutiny. The upper bound uses an ordinary supercompact Laver function. There is no scoring rule, input predicate, recursion on tests, or system of set-theory axioms in a witness. The price is a richer algebra than the single product in Path. This is a proposal about partial maps closed under a few operations, not a claim that pure left distributivity reaches this strength.

The main change is that a missing input of a copied map supplies **another copy map**, starting at the very same point. The two copies have separate jobs. One moves a proposed unbounded family of different short restrictions across the gap. The other makes the first occurrence of any such restriction impossible on the far side of the gap.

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

A **copy** from one table to another is an increasing map on source labels that commutes with the constructors, and preserves and reflects application including undefinedness. On tested inputs require the copy defined and strictly increasing. For a constructor $F$ require $h(F(\bar x))=F(h\bar x)$ with both sides defined. For application require $h(f)[h(x)]$ defined exactly when $f[x]$ is defined, in which case $h(f[x])$ must exist and equal it. This definition applies to maps stored as rows even when the source, target and storage table differ.

### The jump

Take three tables $A,B,C$ on nested initial segments of the common order, in that order. Name $k\in A$, $L\in B$, $s\in C$. Read $s$ in $C$ and put

$$
                        p=s[L][k] \qquad\text{in }C.
$$

Seed the rounds with $k,L,s,p,s[L]$ and two distinct labels below $k$. Require the displayed evaluations defined. The two maps, read as rows of $C$, must be copies

$$
               A\xrightarrow{\ p\ } B\xrightarrow{\ s\ } C.
$$

Both fix every tested label below $k$ and take $k$ strictly upward. In $B$, $L$ is defined precisely below $k$ and takes values below $k$ on tested inputs. All these requirements, like the laws above, are checked on available inputs. In particular both copies are tested on $k$.

**TwoJumps.** For every positive $n$ one can play $n$ rounds.

The symbols $p,s$ denote labels as well as the maps $p[x],s[x]$ in $C$. The input $k$ is skipped by $s$. The ordinary copying equation determines $s[L][s[x]]=s[L[x]]$ on the range of $s$. Here $s[L][k]$ has to work as a copy on the preceding table. There is a further interaction. If $x\in A$ is available, $p[x]$ is an input for $s$ in the next round, including when $x\ge k$.

A witness consists entirely of finite arrays, segment lengths and distinguished indices. Number the labels consecutively from zero. Bounded loops on the witness and $n$ check the conditions, so this is a $\Pi^0_2$ statement. The rounds measure closure under actual products, not syntactic depth of formulas in a specified theory.

## 2. The upper bound

I first build infinite tables. A finite calculation in them uses only finitely many names.

### 2.1 An ordinary table

Let $\lambda>\kappa$ be a strong limit cardinal, for example the supremum of the finite beth iterates starting at $\kappa$. On ordinals below $\lambda$ name every partial function with domain and range bounded below $\lambda$, giving it a label strictly above a bound for both. Some labels may be unused, in which case give them the empty row. Use an injective choice of names for the constructors. Arrange also that functions bounded below $\kappa$ have names below $\kappa$, and functions supported on a common bounded segment have names bounded together. This last property is needed for the prefix rows.

Here is an explicit arrangement. Reserve a definable cofinal class of labels for single arrows. For example let $r(x,y)$ be the ordinal index of the pair in the max-then-lex order, starting at zero, and use $\omega\cdot(r(x,y)+1)+1$. These labels exceed both coordinates and remain below every uncountable initial ordinal containing the coordinates. For the other maps group by least ordinal $\beta$ bounding all arguments and values strictly. Put each group in a fresh interval of limit ordinals above $\beta$ and all earlier groups. Below any infinite cardinal $\mu<\lambda$ the total number of graphs on segments of size at most $\mu$ with bound at most $\mu$ is at most $2^\mu$. The ordinal lengths needed through such a stage have cardinality at most $2^\mu$. This proves the boundedness assertions at $\lambda$ and at the inaccessible $\kappa$. Give singleton maps their reserved labels. All operations have bounded graphs, including $T_t$ by the common bound on names and $P_t$ by regression. Choose the designated name of the resulting graph each time. This defines $A$.

### 2.2 Two supercompactness embeddings

Use set ultrapowers, so all restrictions in the argument are sets. Choose a supercompactness embedding $j:V\to M$ of critical point $\kappa$, with closure at least $\lambda$ and $j(\kappa)>\lambda$. Set $B=j(A)$, whose field is $\nu=j(\lambda)$. The ordinal map $p_0=j\upharpoonright\lambda$ copies $A$ into $B$ by elementarity. All the table laws, including absence of entries and the inverse inequalities, are absolute assertions about the displayed arrays. The rule for the reserved single-arrow labels is absolute between transitive models.

Let $\ell:\kappa\to V_\kappa$ be a supercompact Laver function in $V$. In $B$ let $L$ name the following sequence of length $\kappa$. At $\alpha$ use the designated $B$-name for the graph $\ell(\alpha)$ if that is a bounded partial map on ordinals below $\kappa$, otherwise use the designated name of the empty graph. Denote this sequence of names by $d$.

This definition is legitimate. Every small graph has the same designated name as in $A$ by elementarity at fixed points below $\kappa$. The sequence $d$ is in $M$ by closure, has values below $\kappa$, and is a bounded graph on $\nu$. Thus $B$ supplies $L$. Include the designated naming function as a parameter of the construction in this proof only.

Choose a second supercompactness embedding $i:V\to N$ of critical point $\kappa$ with $i(\ell)(\kappa)=p_0$, closure at least $|\nu|$, and $i(\kappa)>\nu$. The ability to choose an arbitrarily high closure target with a prescribed anticipation is the supercompact Laver theorem. Let $s_0=i\upharpoonright\nu$ and initially take the third table to be $i(B)$.

There is a subtlety about names. The designated naming function of $B$ need not name every bounded graph in $V$, since it comes from $M$. To evaluate the copied sequence on $p_0$ one needs membership in the domain of its image. The domain contains **every bounded graph below $\kappa$ in $V$**, by the closure of $M$. Apply $i$ to this last statement in $V$. Thus in $N$ the image naming function covers every graph bounded below $i(\kappa)$, including $p_0$, whose domain and values are bounded by $\nu<i(\kappa)$. Consequently

$$
      i(B)_{i(L)}[\kappa]=i(d)(\kappa)
      =\text{the designated name of }p_0\text{ in }i(B).
$$

Here $i(B)_z$ means the map in row $z$. This is an equality of the whole graph recovered at the skipped input. No modification to the image row is made.

### 2.3 Storing the outside map

We also need a name for $s_0$. Its range need not be bounded in the field of $i(B)$. Extend the third table on top by appending a fresh row for $s_0$, followed by enough rows for the operations. One can do this in $V$ without changing any old operation value on old arguments. Details follow.

Put $\eta=i(\nu)$. It is a limit ordinal, closed under the reserved naming function, even if its cardinal properties change outside $N$. The new row at $\eta$ can store $s_0$, since all arguments and values are strictly below $\eta$. Above $\eta$ take a strong limit cardinal of $V$ as final field length. Use the reserved single-arrow labels for pairs with at least one new coordinate. For all other bounded graphs needing new names, allocate fresh limit labels above $\eta$ as in §2.1. For old constructor arguments keep the old answers. On new arguments use actual operations on the extended table.

More explicitly, first name all the bounded graphs as graphs of ordinals, before computing any constructor. All old rows have their old graphs, with no new entries on higher ordinals. The required identity rows for old cutoffs already exist. For new cutoffs use the fresh names. Only after this naming step compute the prefix lists, sources, products, differences and inverses. For old arguments those laws are unchanged, since the old single-arrow names below $\eta$ are exactly the old ones and no extension adds a preimage to an old graph. The equations use only graph entries and do not require a new operation result to be the least name of a graph. This gives $C$ and its row $s$.

The copy $s_0$ takes $L$ to $i(L)$, so in $C$ the row $s[L][\kappa]$ stores $p_0$. The critical point is common to the two embeddings. This proves the infinite construction. To obtain a finite witness, take the seeds and perform the finitely many requested rounds in these actual tables. Include all intermediate values of the nested expressions in the tests, including the copies of constructor values. Keep the induced suborders, the tested constructor entries and the tested graph entries. Additional labels used solely to verify a test are not extra seeds. By induction the labels actually generated in each of the first $n$ rounds are unchanged. This proves the upper bound.

### 2.4 A substantially weaker upper bound

In fact it suffices that there are normal measures $U_0,U_1$ on one $\kappa$ with $U_0\in N=\operatorname{Ult}(V,U_1)$, using the transitive collapse. This is the standard Mitchell relation $U_0\mathrel{\triangleleft}U_1$. The following is a separate argument for this particular table principle.

Let $i:V\to N$ be the second ultrapower. **Inside $N$**, $i(\kappa)$ is inaccessible. Perform the first construction inside $N$ using its measure $U_0$ on $\kappa$, with an uncountable strong limit $\kappa<\lambda<i(\kappa)$. Take $A$ there, let $j$ be the internal ultrapower by $U_0$, and set $B=j(A)$, $\nu=j(\lambda)$, $p_0=j\upharpoonright\lambda$. In $N$ the ordinal $\nu$ has cardinality at most $\lambda^\kappa<i(\kappa)$, by representing its members by functions to $\lambda$. Thus $\nu<i(\kappa)$. The bounded table facts about the set graphs remain true in $V$.

Normality gives $p_0=i(\ell)(\kappa)$ for some $\ell:\kappa\to V_\kappa$ in $V$, since $p_0\in V_{i(\kappa)}^N$ and the identity function represents $\kappa$. The sequence $\ell$ belongs to $N$ by closure under $\kappa$-sequences. The internal ultrapower in $N$ is again closed there under $\kappa$-sequences. Consequently the sequence $d$ of §2.2 belongs to it, and its $B$-name $L$ exists. The $B$ naming function covers every graph bounded below $\kappa$ in $V$, since $V_\kappa$ is common to both ultrapowers and $V$. Now apply $i$ in $V$ to $B$ and the naming function as in §2.2. The test at $\kappa$ succeeds because $p_0$ is bounded below $i(\kappa)$. Section 2.3 required no closure of $N$ to store $s_0$ externally. This proves the weaker upper bound.

In particular the proof has retained an interaction between two measures. It supplies no evidence for a reversal to supercompactness itself, or even to the existence of one measurable.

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
4. Subtraction on partial identities gives relative complement and intersection, hence Boolean operations. For an existential quantifier, put the bound variable first in the tuple. Restrict the second projection to the satisfying codes and take the identity on its range. The output consists of exactly the tuples having a witness. One may carry an unused free coordinate throughout for sentences.
5. This is a construction from the displayed operations. It is uniform in the parameters and the chosen bounds. On copying, every intermediate label goes to a label carrying out the corresponding calculation in the target, including taking ranges there. For the final tuple use preservation of definedness. The target calculation really does consider all its inputs below the transported bounds, even those missed by the copy. This proves bounded preservation and reflection.
6. If a single-coordinate identity has nonempty domain, restrict a constant to that domain by composition. Apply its inverse to the constant value. By the inverse laws this is the least member. No external well-order has been used.

In item 2, an intersection for a tuple of length greater than two includes the tests that every required nested second coordinate is itself a valid shorter code. Different tuple orderings require only reassigning the variable columns in the construction, so item 4 does not presume an extra permutation operation.

## 5. The two uses of the jump

All references to definability in $I$ allow parameters from $I$ in the small language of §4. Every such formula becomes bounded in $A$ on restricting all quantifiers to labels below $k$. The same calculation is available for every formula, with no fixed complexity bound in the limiting argument.

**Least elements and bounded images.** Every nonempty definable subset of $I$ has a least element by §4. Every definable function into $I$ on a definable subset of an interval $[0,a)$ with $a<k$ has bounded image in $I$. For suppose the image were cofinal. Copy the relativized assertion by $p$. In $B$ the function now takes values cofinal in $p(k)$, but the entire input interval below $a$ is fixed and the same in both tables. Its domain and each individual output on that interval are unchanged, by preservation with those parameters. Thus it has no value at least $k$, a contradiction. The same proof works on bounded finite powers by pairing.

For $a<k$ write $D_a(f)$ for the restriction of the domain of $f$ to $[0,a)$. Call a label **first at $a$** when no earlier row has the same $D_a$. This is a bounded condition on that label and $a$.

**No new first label.** Suppose $h$ is either copy and $a<k$. Every label first at $a$ in its source lies below $k$. Indeed, for a putative first label $z\ge k$, the row $h(z)$ would be first at $a$ in the target by §4. But if $h(z)>z$, the target already has the label $z$, and one must know that its trace in the target agrees with its trace in the source. For arbitrary $z\ge k$ such agreement is **not** automatic. The proof below specifies how to obtain the needed comparison.
