> **Provenance.** Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/reports/F-upper-bound-audit.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for three claims. The tree algebra (U1, with the size bounds in U2), and the statement that ZFC with one 2-huge cardinal proves Q and hence F (U2 to U4), are checked by a second reader (two reports, both by Claude, claude-opus-5-6). The comparison with LT (section "LT comparison and limits": LT implies F over PA, and PA does not prove the converse if ZFC with one 2-huge cardinal is consistent) is checked by a second reader (two reports, both by Claude, claude-opus-5-6), assuming Theorem A of Hu's preprint, which is not checked here. Changes at import: 6 links remapped; one link label restated. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-f-tree-algebra-summary.md](../../../../reviews/2026-12-31-claude-f-tree-algebra-summary.md), for the first two claims only.
>
> Report: [reviews/2026-12-31-claude-f-variants-and-growth-summary.md](../../../../reviews/2026-12-31-claude-f-variants-and-growth-summary.md), for the comparison with LT only.

# Upper referee report on full-domain triples

**Verdict — checked on paper.** With Hu's set-coded $H(2)$, I obtain

$$
S=\mathrm{ZFC}+H(2)\ \vdash\ Q,\qquad
\mathrm{PA}\ \vdash\ Q\Rightarrow F.
$$

Here $Q$ and $F$ each quantify over **all** requested numbers of marks. I found no failed inference in U1–U4 after reconstructing the distributive filter hierarchy. The hardest implicit steps are the induction making every prefix of the new row legal inside the target and the proof that the entire graph of its rule belongs there. Both work. The stronger finite route $Q\Rightarrow C\Rightarrow F$ also survives, but is dispensable. The derivation uses no lower bound on $F$.

There are concrete failures of two tempting simplifications. At width four, equality of lists **even through one level of children** can miss different future products. In a four-mark example a cut changes a label strictly below the cut. The proof needs actual equality of trees in the first situation and only equality of levels in the second. Neither failure refutes the proposed bound.

## Scope and sources

I read [the project criteria](../../../../method/criteria.md) before the audit. The object under review stays the finite table. Trees, ultrapowers and interpretations play no part in its witness test.

- The [problem statement][R], [audit U1–U4][A] and [variants draft][U] are at **c2129ecf646ee5253ff182962773ee0eeb037daa**. I use U for the variants draft. Its §6, lines 205–245, is the main target, together with §3, lines 114–120, and §4, lines 122–160.
- D denotes [*Finite generation for simultaneous filtering*][D] at **c822a51c71ccd15b3ae6b6682940ba4baef8d982**. I checked §§1–3, Lemmas 1–3, from the definitions and compared the prefix argument in §4, equations (6)–(7). No external final row from D §5 is used. I compared the [one-huge prototype §2][P] at **0f2a46f07eda446e6526bc2ea443de27ebe7b202**. Its three-point conclusion is unnecessary here.
- For the hypothesis and arithmetic comparison I checked [Hu, v1, Theorem A][H], §§2.2–2.3, [Definition 14.1 and the ultrapower calculation on pp. 39–40][H14]. I also inspected the [measure formula][HM] and [reflection theorem declaration][HR] in the companion source at **90b46bfe40481994ea73a3d79de9dd3b9ff8423b**. I import Hu's LT implication for the comparison only. I did not reprove that implication or rebuild the Lean project. This report supplies no kernel verification.

## The precise finite statements

For $r=3,4$, require a finite algebra with a constant $e$ and $e*x=x,\ x*e=e,\ x*(y*z)=(x*y)*(x*z)$. Put $L_x(y)=x*y$. Require $x\le y$ iff $L_x^r(y)=e$ to define a total preorder. The levels are its equivalence classes, denoted by $\delta(x)$, with $\infty=\delta(e)$. Mark $k$ distinct ordinary levels. A trajectory of length $m$ lists the levels of $x,L_x(x),\ldots,L_x^{m-1}(x)$.

- $Q(k)$ uses $r=4$ and realizes every increasing quadruple of marks as a trajectory.
- $F(k)$ uses $r=3$ and realizes every increasing triple. For each increasing marked $a<b<c<d$ some row realizing $a,b,c$ must also satisfy $\delta(x*y)<d$ for every label $y$ with $\delta(y)<c$. Unmarked levels count.

A small example is classical $A_5$ on residues modulo 32 with row 1 witnessing $0,1,2,4$ at order four. Delete 1. The four triples in lexicographic order have witnesses $17,13,3,2$ at order three, and row 17 passes the extra test.

## U1. Can the hierarchy actually be constructed?

### The recursion behind D §2

For width $s$ use marker $s$. A mask $A\subseteq s$ of order type $r$ acts by its increasing enumeration $a$ below $r$ and by $s$ on the remaining inputs through $s$. The enumeration is extensive. Write $d(a)$ for the first moved point, defaulting to $s$. A proper mask must cross, meaning that a finite iterate sends $d(a)$ to $s$. Hence $r<s$, and no ordinary point at or above $d(a)$ is fixed, since such a point would bound the orbit.

Use the same symbol $e$ at all widths, with full mask. A proper label $x$ is a well-founded tree with mask $A$ and children $C_x(b)$ indexed by all $b\in F_r$. These are raw trees without an ambient-width tag. Write $R_t$ for restriction. For a child $c=C_x(b)$, read $b$ at width $r$ and $c$ at width $s$, using the same letters for their actions when evaluated on ordinals. Require

$$
 c(a(i))=a(b(i))\ (i\le r),\qquad
 d(c)=a(d(b)),\qquad A_c\cap A=a\,'' A_b .
$$

Require $C_x(e)=e$, and for $A=[0,r)$ require $C_x(b)=b$ as raw trees. At $t<s$ let $q=\operatorname{otp}(A\cap t)$.

- If $A\cap t=t$, set $R_t x=e$ and require $R_t C_x(b)=R_t b$.
- Otherwise the rule $R_q b\mapsto R_t C_x(b)$ must be single-valued on labels and, with mask $A\cap t$, give a legal label in $F_t$. That label is $R_t x$.

Finally require $C_x(b*c)=C_x(b)*C_x(c)$. Define $x*y=C_x(R_r y)$ for proper $x$, and $e*y=y$. Restriction at the ambient width is the identity.

There is no circular existence requirement hiding in the notation $C_x:F_r\to F_s$. Induct on $s$. The candidate trees at $s$ form a set, using finite paths over the set $\bigcup_{u<s}F_u$ as nodes, and masks and a separate identity tag as node data. Evaluate legality and restrictions up the well-founded child relation. The domain $F_r$ is already built. The rule at a shorter prefix has its whole domain, since $R_q:F_r\to F_q$ is onto by the smaller-width induction, including $q=r$ by convention. The product in the distributivity test only needs the rules and restrictions of two previously checked children. With left child $e$ it just returns the right child. This defines the tests by set recursion.

### Restriction, padding and cuts

For $u<t<s$, compare $R_u R_t x$ with $R_u x$. If the mask is full at $u$ both labels are $e$, including whenever it is full at $t$. Otherwise both intermediate and final prefixes are proper. Put $q_v=\operatorname{otp}(A\cap v)$. At an arbitrary input $b_0\in F_{q_u}$ lift to $b\in F_r$. The indirect computation uses $R_{q_t}b$ at the first prefix and gives the child $R_u R_t C_x(b)$. The direct one gives $R_u C_x(b)$. They are equal by child induction. On the input side $R_{q_u}R_{q_t}b=R_{q_u}b$ by smaller widths. This compares **the entire rules**. When the prefix is full, the separate identity-prefix test still determines every product restriction.

Pad an old proper root at width $v<s$ by leaving its tree unchanged. Pad its children first by tree induction. Its length $r<v$ stays unchanged. The old marker becomes the new one at every saturated evaluation and the identity child remains the identity. The equations, exact intersection and crossing persist. For $t<v$ the old tests apply. For $v\le t<s$ the prefix rule returns the same raw tree at $t$, legal by the width induction. For the product check on padded children $p,h$, if $p\ne e$, its length is below $v$ and the restriction of padded $h$ there equals the old restriction. Thus the product returns exactly the old child. The case $p=e$ is immediate. This proves legality without presupposing padding is a homomorphism on unconstructed roots. The same calculation now proves that homomorphism property in general. Padding $e$ gives $e$. Restricting padded labels back proves surjectivity.

The canonical cut $P_r$ at $s>r$ can therefore be formed with children the padded labels of $F_r$. Its prefixes through $r$ are identity prefixes and those strictly above $r$ are the smaller-width canonical cuts. It preserves products by padding. At width zero there is only $e$.

For a proper prefix, $R_t(x*y)$ uses $R_{q_t}R_r y=R_{q_t}R_t y$. At a full prefix it equals $R_t R_r y=R_t y$ since $t\le r$. This proves restriction is a homomorphism. Consequently left translations are endomorphisms, giving left distributivity. Clipping the right input to $r$ has no effect after applying $a$, since $a$ saturates there. In particular, for the actions at width $s$,

$$
 (x*y)\circ x=x\circ y,\qquad d(x*y)=x(d(y)).
 \tag{1}
$$

For inputs $\ge r$, both sides of the first equation are the marker by extensivity. The exact intersection equation follows by the same clipping. None of these arguments equates trees from their lists. The appendix exhibits the obstruction at width four.

### Finiteness without circularity

Let $G$ be the set of values of finite terms in a finite set of generators and $e$. For a fixed proper node $x$ with length $r$, $R_r[G]$ is generated by the projected generators and $e$, hence finite by induction on $r<s$, even if $G$ itself is so far unbounded. Every edge $x\to x*b,\ b\in G$, leads to a child indexed by that finite set. Follow these edges from the generators, stopping at $e$. Original tree rank decreases at every edge. A finitely branching well-founded tree is finite, also seen by induction on its rank. Every term value occurs here or is $e$. For a product whose evaluated left factor is proper, follow the corresponding edge. If the left factor is $e$, use the induction hypothesis for the right subterm. This proves D Lemmas 1 and 2 in the needed version.

## U2. Does the target see all the inputs and the new row?

### Exact first-order assumption

Take uncountable cardinals $\kappa<\lambda<\nu$ and a proper fine normal $\kappa$-complete ultrafilter $U$ on $I=\mathcal P(\nu)$ concentrating on

$$
 \{X\subseteq\nu:\operatorname{otp}(X\cap\lambda)=\kappa,\quad \operatorname{otp}(X)=\lambda\}.
$$

Fineness means $\{X:\alpha\in X\}\in U$ for every $\alpha<\nu$. Normality here is closure under the diagonal intersection of $\nu$ many measure-one sets, testing indices in $X$. Completeness concerns lengths below $\kappa$. This is exactly Hu Definition 14.1 at $n=2$.

Use the collapsed ultrapower of $V$ by this set. In ZFC one can use least-rank representatives as sets of representatives (Scott's trick). Predecessors below $[f]$ can be represented by functions with values in the transitive closures of $\{f(X)\}$, after modifying on null sets. Thus the relation is set-like and its local collapses agree. Countable completeness precludes a descending sequence by intersecting the countably many measure-one membership tests. Łoś's argument for each needed fixed formula uses Collection and Choice at existential steps. This gives a definable $j:V\to M$ with transitive target, available on any set by Replacement. We need the fixed formulas for ordinals, the hierarchy including all its operations, and the single formula for windows below. This use of a definable ultrapower requires no global truth predicate.

Completeness makes every function into $\beta<\kappa$ constant almost everywhere, so $j$ fixes ordinals below $\kappa$. Let $s_*=[X\mapsto X]$. Fineness gives $j\,''\nu\subseteq s_*$. If $[f]\in s_*$ differs from every $j(\alpha)$, diagonally intersect the sets $\{X:f(X)\ne\alpha\}$ and intersect with $\{X:f(X)\in X\}$, a contradiction. Hence $s_*=j\,''\nu$. The two order-type conditions now give $j(\kappa)=\lambda$ and $j(\lambda)=\nu$, since $s_*\cap j(\lambda)=j\,''\lambda$. Set $\xi=j(\nu)>\nu$.

For a $\nu$-sequence of members of $M$, choose representatives $f_\alpha$ simultaneously. The function sending $X$ to $\langle f_\alpha(X):\alpha\in X\rangle$ represents a function on $s_*$ taking the prescribed values at $j(\alpha)$. Compose in $M$ with the increasing enumeration of $s_*$, whose order type is $\nu$. This proves ${}^\nu M\subseteq M$. In particular every set of at most $\nu$ members of $M$ lies in $M$, by enumerating with repetitions and taking the range, treating the empty set separately.

The critical point $\kappa$ is regular since a shorter cofinal map would still have range bounded by $\kappa$ after applying $j$. It is a strong limit since every subset of $\beta<\kappa$ is fixed, so a surjection $\mathcal P(\beta)\to\kappa$ would similarly fail to reach $\lambda$ after applying $j$. Transfer inaccessibility first to $\lambda$ in $M$. Short cofinal maps, cardinal collapses and missing subsets of smaller ordinals are ruled out by closure, so $\lambda$ is inaccessible in $V$. Repeat for $\nu$. The proof needs no inaccessibility of $\xi$ in $V$.

### Bounding complete trees

Let $\mu$ be strongly inaccessible. At $t<\mu$ all smaller edge alphabets together have hereditary size $<\mu$ by regularity and induction. The finite paths and possible mask data have size $<\mu$. Taking their power sets to bound all tree codes still costs $<\mu$ by strong limit. The graphs of the operations and restrictions are correspondingly small.

At $\mu$, a proper mask has length $r<\mu$, hence is bounded. By child induction each child belongs to some $F_v$ for $v<\mu$. There are $<\mu$ children since $|F_r|<\mu$. Choose a common $u<\mu$ above $r$, every mask entry and the required child widths. Restriction of the root to $u$ has the same proper mask and the same whole rule, since all children restrict back unchanged and $q_u=r$. Thus

$$
 F_\mu=\bigcup_{u<\mu}F_u\subseteq V_\mu .
$$

This excludes the proposed counterexample with bounded root and unbounded descendant widths. At $\kappa$ every **individual** label is fixed by $j$. The set $j(F_\kappa)=F_\lambda^M$ contains the additional cut $P_\kappa$.

At $\nu+1$, a proper mask of length $\nu$ cannot contain the last possible value $\nu$, since that would give its enumeration a last index. At width $\nu$ the same mask would have length $\nu$, so it must be full there. The canonical cut rule therefore determines this entire tree $P_\nu$, including all its children. In counting codes, replace each occurrence of $P_\nu$ by a distinct leaf symbol, separate from $e$. Every other branching has size $<\nu$. Each finite depth has $<\nu$ nodes by regularity and the countable union still has $<\nu$. Every other mask has $<\nu$ entries in $\nu+1$. All edge indices outside the stopped trees come from $F_\nu$, of size $\le\nu$. Encoding the paths, masks and tags thus takes $<\nu$ choices from an alphabet of size $\nu$ per code. Since $\nu^{<\nu}=\nu$ by regularity and strong limit, $|F_{\nu+1}|\le\nu$. The cuts themselves show equality. This compression is lossless because expansion of $P_\nu$ is unique.

### Agreement and the closure budget

For clarity $H_{\nu^+}$ means the sets of hereditary size at most $\nu$, as computed in $V$. Closure gives $H_{\nu^+}\subseteq M$ by induction on membership. Even an **uncompressed** candidate tree through width $\nu+1$ has hereditary size at most $\nu$, using finite paths of indices from the already bounded lower families, with ordinal masks. Thus no candidate tree through that width is missing from $M$. Conversely a tree declared well-founded in $M$ has an ordinal rank function there and stays well-founded in $V$. For a well-founded tree from $V$, failure of well-foundedness in $M$ would give an actual counterexample in $V$. Induct on width and then on children to compare all legality, restriction and product tests. They use identical smaller domains, actual children, ordinal calculations and the same finite crossing test. This proves agreement, a separate point from the cardinal bound.

| Object used inside $M$ | Reason it is available |
|---|---|
| Families below $\nu$, at $\nu$, and at $\nu+1$, including operations and restriction graphs | The preceding hereditary bounds and absolute tests. All the graphs through $\nu+1$ together have size at most $\nu$. |
| The old list of marks and witnesses | A finite tuple of elements of $M$, by agreement and transitivity. |
| $j\,''(\nu+1)$, including the endpoint $\xi$ | $s_*\cup\{\xi\}$. Its inherited order has type $\nu+1$, of cardinality $\nu$. |
| $G_*=\{(b,j(b)):b\in F_{\nu+1}\}$ | A set in $V$ by Replacement. Every pair lies in $M$, and there are exactly $\nu$ of them. Closure puts the whole graph in $M$. |
| Families and restrictions at larger widths up to $\xi+1$ | Internal set recursion in $M$. No assertion of agreement with external algebras at those widths. |
| New rule, prefixes and root | Constructed from the image set, $G_*$ and internal restrictions. Images $j(b)$ can be very large. The bound on the number of pairs suffices. |

The length-$\nu$ closure step for the graph is essential to this argument as given. Merely verifying its individual pairs, or building an external answer algebra as in D §5, does not justify reflection. I make no claim that this hypothesis is optimal.

### Every prefix of the new root

For $t\le\xi+1$ put $X_t=j\,''(\nu+1)\cap t$, $q_t=\operatorname{otp}(X_t)$. Then $X_t=j\,''q_t$ and $t\le j(q_t)$. For a strict prefix the first omitted image has index $q_t\le\nu$. At the full width $q_t=\nu+1$ and $j(\nu+1)=\xi+1$. This works at a gap even if $t>\sup j\,''q_t$.

For $t\le\kappa$ take $x_t=e$. For $t>\kappa$ the image misses $\kappa$, and in fact $q_t<t$. At a strict prefix, $q_t=t$ would force $j\,''t\subseteq t$, hence successively $\lambda,\nu,\xi<t$, impossible for $t\le\xi$. At full width use $\nu+1<\xi+1$. The first moved point is $\kappa$. The orbit follows $\kappa,\lambda,\nu,\xi$ up to the first point $\ge t$, which is replaced by $t$, and at the full width the next input $\xi$ is past the list and reaches $\xi+1$. This verifies crossing also when $t$ is exactly an image ordinal.

Induct on $t$ to show that in $M$ the proper root with mask $X_t$ and rule

$$
 C_t(c)= R_t j(c)\quad(c\in F_{q_t})
 \tag{2}
$$

is legal. Use $G_*$ restricted to $F_{q_t}$, a subfamily by raw padding. The width $j(q_t)$ is the next point in the ordered image set when there is one, and $\xi+1$ at full width. This description uses only objects of $M$. By elementarity $j(c)\in F_{j(q_t)}^M$, so the displayed restriction is legitimate. These children are already well-founded labels. A root over a set of well-founded children is well-founded by taking a rank above their ranks. Equation (2) preserves products by elementarity and internal restriction. It sends $e$ to $e$.

For $i<q_t$, evaluation at $j(i)$ gives $j(c(i))$ clipped at $t$, exactly the required value of the list $X_t$ on $c(i)$. At $i=q_t$ both sides give $t$. First moves are $j(d(c))$ clipped at $t$, including the identity case $d(c)=q_t$. For intersection, an image point $j(i)<t$ belongs to the child mask exactly when $i$ belongs to the mask of $c$. These are all the points of $X_t$.

For $v<t$ set $p=q_v\le q_t$. As labels, in $M$,

$$
 R_v C_t(c)=R_v j(c)=R_v R_{j(p)}j(c)=R_v j(R_p c).
 \tag{3}
$$

The middle insertion uses $v\le j(p)$. The last equality is elementarity for the raw **restriction operation**, with its width parameters. Thus for a proper prefix the induced rule is precisely the previously admitted $C_v$, on its full domain by surjectivity. For $v\le\kappa$ one has $p=v$. Every $R_v c$ lies in $V_\kappa$, including $v=\kappa$ by the union lemma. Its image is the same raw tree padded to $j(v)$, so (3) equals $R_v c$ as the identity-prefix clause requires. The only proper initial cuts are $\kappa<t\le\lambda$, with $q_t=\kappa$. There (2) is raw padding of $c$, as required. In particular $t=\lambda$ omits the image $\lambda$, while $t=\lambda+1$ includes it. At $t=\xi$ one uses all of $F_\nu$, and at $t=\xi+1$ all of $F_{\nu+1}$.

This proves the new label $z=x_{\xi+1}$ belongs to $F_{\xi+1}^M$. Its rule is exactly $b\mapsto j(b)$. No pointwise equality test on masks could replace (3).

## U3. Reflection and extraction

Write $W(n;\alpha,\beta,\gamma)$ for the fixed first-order formula saying that $n\ge3$ is natural, $\alpha<\beta<\gamma$ are ordinals, and there are

- an increasing sequence $(a_i)_{i<n}$ in $\gamma+1$ with last three entries $\alpha,\beta,\gamma$, and
- labels $w_i\in F_{\gamma+1}$ for $i+3<n$ with $d(w_i)=a_i$ and $w_i(a_{i+h})=a_{i+h+1}$ for $0\le h<3$.

This formula contains no embedding, external row or reference to a choice of witnesses in another model. At $n=3$ there is no row requirement. Even if labels at all positions are required separately, the cuts $P_{a_i}$ provide them.

Assume $W(n;\kappa,\lambda,\nu)$. In $M$ take the **old** sequence and labels themselves, and pad from $\nu+1$ to $\xi+1$ in $M$. Old ordinary values are unchanged. Append $\xi$, using $z$ for the sole new window $(\kappa,\lambda,\nu,\xi)$. The assertion now witnessed in $M$ is $W(n+1;\lambda,\nu,\xi)$. Since $j(n+1)=n+1$, elementarity gives $W(n+1;\kappa,\lambda,\nu)$ in $V$. This is an induction in ZFC with one fixed ultrapower. It never asks $M$ to perform the next extension or to see a 2-huge cardinal.

For $n\ge4$, restrict each window row to $a_{i+3}+1$, then pad to $\nu+1$. Its first four trajectory points survive. The next output reaches the new marker before padding, since the old row strictly raises its fourth point or is already saturated there. Padding a proper label takes that output to $s=\nu+1$. Cutting **at** the fourth point instead would erase a required point.

Generate with these rows and $e$. This algebra is finite by U1. From (1), by induction on $h$,

$$
 (p*q)^h(d(p*q))=p\big(q^h(d(q))\big).
$$

Here powers are iterates of ordinal actions. All generators have $x^4(d(x))=s$, including $e$. The equation preserves the bound under products, even at the marker. For each generated row, extensivity and the fixed initial segment give

$$
 L_x^4(y)=e
 \iff x^4(d(y))=s
 \iff d(x)\le d(y).
$$

The first equivalence uses that the only label with first move $s$ is $e$. The second uses monotonicity and the orbit bound. Every displayed point occurs as the first move of a generated label $L_{w_i}^h(w_i)$ using the clipped row for $w_i$. The first and last windows cover the two endpoints. Thus there are no fictitious levels among the marks.

### From consecutive to arbitrary windows

For any finite table of either order $r$ put $U_x=L_x^r$. An $e$-preserving endomorphism $T$ satisfies $T L_x=L_{T(x)}T$, hence respects order and ties. The top is a singleton since $L_e$ is identity. Reflexivity gives $U_x(x)=e$, so $U_x L_x=U_x$ and $U_x^2=U_x$. Also $a\le b$ iff $U_a U_b=U_a$, by transport forward and evaluation at $b$ backward.

If $a<b$, then $w=U_b(a)\ne e$ and $U_b(w)=w$, forcing $w<b$ by comparability. Consequently $U_w=U_w U_b=U_b U_a$. Applying this to $a$ gives $w\le a$, while $U_a(w)=U_a U_b(a)=e$ gives $a\le w$. Thus $U_b$ fixes lower levels and cuts the rest. If $T(a)\ne e$, then $U_{T(b)}T(a)=T(w)\ne e$ since $w$ ties with $a$. This proves strict increase until saturation. On a finite chain such an action is extensive. Since its $r$-th power is a cut for $T=L_x$, $L_x$ fixes levels below $\delta(x)$ and raises every ordinary level from $\delta(x)$ on. In particular the predecessor test for F uses the previous **realized level**, which need not be marked.

Transport acts on all points of a trajectory if its last image is ordinary. For five increasing marks $p,a,b,c,d$, suppose the first and last windows are witnessed by $w,y$. On the trajectory of $w$, translations by $y,\ y*y,\ y*(y*y)$ give respectively

$$
 (p,b,c,d),\qquad(p,a,c,d),\qquad(p,a,b,d).
$$

For the row $y*y$, transport just the prefix $(a,b,c)$ by $y$ to get $(b,c,d)$. For $y*(y*y)$, transport the resulting prefix $(b,c)$ to get $(c,d)$. Each translating row fixes points below its first move. For any desired quadruple of span greater than three, insert one omitted interior mark. The first and last windows of the resulting five have strictly shorter span, and the desired quadruple omits one of the three interior marks. This induction never needs a mark outside the proposed endpoints. Thus $S\vdash Q$, with smaller requests obtained by thinning.

## U4. The direct cut works on tied labels

Take $Q(\max(4,k+1))$, and set $B=\{t:L_t^3(t)=e\}$. Every $e$-preserving endomorphism preserves $B$ by transport, so $e\in B$ and $B$ is closed. For $t\in B$,

$$
 L_t^4=L_t^3 L_t=L_{L_t^3(t)}L_t^3=L_t^3
$$

on the entire old algebra. Thus the comparison induced by three powers on $B$ is exactly the inherited comparison, with every surviving tie intact.

For any marked trajectory $z:a\to b\to c\to d$, let $v$ be any label at $d$, $U=L_v^4$, $x=U(z)$. Then $L_x^h(x)=U(L_z^h(z))$, so the first three levels survive and $L_x^3(x)=e$. For $y\in B$ of level $i<c$ one has $U(y)\sim y$ in the old algebra. Hence

$$
 \delta(L_x y)=\delta(L_x U(y))=\delta(U L_z(y))=z(i)<d ,
$$

using strict increase below the ordinary output $z(c)=d$. The first equality uses preservation of ties. In the $A_5$ example take $v=16$, $y=3\in B$. Then $L_{16}^4(3)=19\ne3$, although both have level 0 below 4. The stronger equality of inputs would be false even in this very application.

Retain the first $k$ marks. Use a quadruple's own fourth mark for its interval test and some later original mark for any required triple, including one ending at the last retained mark. For $k\ge3$ each retained mark occurs in a retained triple and therefore in $B$. For $k<3$ thin the three-mark output. All these finite implications are by bounded table checks and induction on finite lists, formalizable in PA.

### Optional check of U §4

The stronger continuation route also works. To make cuts canonical, compare outputs of all unary terms with parameters by level. This defines a congruence, since parameters allow one input of a product to be changed at a time. It refines equality of level and keeps $e$ a singleton. To check that $U_v(y)$ and $U_{v'}(y)$ are equivalent for tied $v,v'$ at $d$, consider this whole family of pairs together with identical pairs. Left multiplication takes a pair to another in the family by transport. If both members are $e$, right multiplication gives identical outputs. Otherwise let $p=U_v(y)$. On levels below $d$, its action is $y$'s action cut at $d$ by the tie argument above. If there were no saturation there, it would be a strictly increasing self-map of that finite initial segment, hence the identity, contrary to $\delta(p)<d$. Thus $p(d)=\infty$. From $p*v=e$ we get $L_p L_v=L_p$, so $L_p=L_p U_v=U_v L_y$. The other member satisfies the analogous formula. Right multiplication therefore also gives a pair in the family. Applying this to each occurrence proves equality in the quotient. The quotient retains comparison because the class of $e$ is a singleton.

There $U_d$ is well-defined and $L_y U_d=U_d$ whenever $\delta(y)=d$. The subalgebra $B$ above contains a label at every level by cutting any ordinary label at the very next level, using $e$ if it is the top. That cut makes its self-product $e$. Begin here with $\max(4,k+2)$ marks and retain the first $k$. For a retained triple $a<b<c$, use the next original mark $d_0$ above $c$, a row $z:a\to b\to c\to d_0$, and $x=U_{d_0}(z)$. For $d=d_0$ take $T=L_z|_B$. For a later retained mark $d$, two extra original marks after $d$ supply $y$ starting $d_0\to d$. Take $T=L_y L_z|_B$. By transport $U_d L_y=L_y U_{d_0}=U_{d_0}$, so in both cases $U_d T=L_x|_B$. For $v\in B$ at $d$, $U_d=L_v^3$. This gives C with a single $x$ for all continuations, and C gives F by strict increase. No canonical quotient is needed for the direct U4 proof.

## LT comparison and limits

Let $T_H$ be ZFC with one separate axiom $H(\bar n)$ for each positive numeral. Hu's Theorem A as stated yields $\mathrm{PA}\vdash \mathrm{LT}\to\mathrm{RFN}^{\rm arith}_{\Sigma^0_1}(T_H)$. This is an imported result. I checked that the scheme, measure convention, base theory and numeral-instance reflection in §2.3, equation (2.2), match this use.

Give the finite verifier an accepting computation record, so that the existence of a witness for input $k$ is a fixed $\Sigma^0_1$ formula $\theta(k)$ with a bounded matrix. PA proves equivalence with the finite search assertion by the elementary correctness of the verifier. The set-theory proof above gives a **fixed proof** in $T_H$ of the arithmetic translation of $\forall k\,\theta(k)$. PA can append instantiation at each numerical input, using the proof of membership in $\omega$ and the evaluation of the numeral under the translation. This is a primitive recursive proof operation whose correctness follows by induction on the numeral. Apply (2.2) to that fixed formula and those variable proof codes. Partial truth for this fixed formula agrees with $\theta$ in PA. Therefore $\mathrm{PA}\vdash\mathrm{LT}\to F$.

For strictness the weaker consistency premise **$\mathrm{Con}(S)$** suffices. In PA, the same reflection gives $\mathrm{Con}(T_H)$ by considering a fixed false bounded sentence, and proof inclusion gives $\mathrm{Con}(S)$. If PA proved $F\to\mathrm{LT}$, then $S$, which interprets PA on its naturals and proves $F$, would prove its own consistency. Gödel's second incompleteness theorem applies to this recursively axiomatized extension of ZFC with its ordinary proof predicate. This excludes the reverse implication assuming $\mathrm{Con}(S)$ and the imported LT theorem. The originally proposed consistency of $T_H$ suffices as well.

No implication from F to arithmetic reflection for any lower theory is inferred here. The upper bound alone leaves a ZFC construction open. I did not audit the separate growth argument in U §5, the lower drafts, priority claims or the sufficiency of almost 2-hugeness.

## Appendix. Reproducible attempts to break equality

The following independent certificate checks the distributive definitions on a family of actual trees. Use labels $0,\ldots,15$ at width four. At smaller widths the positive labels are named by their raw paddings at width four, so $F_2$ here is $0,13,14,15$. In the code $0=e$, $A$ gives masks, and $C[i]$ lists the children at width equal to the length of $A[i]$, ordered as in the code's function F. The function R computes the proposed prefixes. On the smaller input domains it composes by reduction modulo powers of two, so the last product check compares each restricted child with the rule at the projected input, including a full prefix. Every child of a proper row has a strictly larger positive number or is $e$, witnessing well-foundedness. The certificate needs no facts about classical Laver tables.

Through width three these are the entire algebras. There is exactly one proposed tree for each mask, and at each nonidentity right input the visible equations already force the proposed child among the available trees. To see exhaustiveness, induct first on width and then on the tree of any rival. The smaller domain is complete by the width induction and every possible child already occurs by the tree induction. The child at $e$ is prescribed. Hence a rival with the same mask has the same rule. At width four exhaustiveness is unnecessary, since only smaller widths supply the input domains.

Rows 1 and 9 now have the same mask $(1,2)$ and corresponding children have identical masks. At input 13, the children 2 and 10 have mask $(0,2)$. A second multiplication on the right by 13 yields $3$ versus $11$, with masks $(2,3)$ versus $(2)$. This is a failure at the first possible width. It specifically rules out replacing equation (3) by agreement of child lists.

```python
A = [(),(1,2),(0,2),(2,3),(0,1,3),(1,3),(0,3),(3,),
     (0,1,2),(1,2),(0,2),(2,),(0,1),(1,),(0,),()]
C = [(),(0,2,12,14),(0,3,12,15),(0,4,8,12),(0,5,6,7,8,13,14,15),
     (0,6,8,14),(0,7,8,15),(0,8),(0,9,10,11,12,13,14,15),
     (0,10,12,14),(0,11,12,15),(0,12),(0,13,14,15),(0,14),(0,15),(0,)]
def F(t): return (0,*range(17-2**t,16))
def R(i,t): return F(t)[i%2**t]
def M(i,t): return A[i] if i else tuple(range(t))
def prod(i,b): return C[i][b%2**len(A[i])] if i else b
def val(i,t,k): return M(i,t)[k] if k<len(M(i,t)) else t
def d(i,t): return next((k for k in range(t) if val(i,t,k)!=k),t)
def visible(i,b,c,t):
    r = len(A[i])
    def f(k): return val(i,t,k)
    return (all(val(c,t,f(k))==f(val(b,r,k)) for k in range(r+1))
        and d(c,t)==f(d(b,r))
        and set(M(c,t))&set(A[i])=={f(k) for k in M(b,r)})
for t in range(5):
    if t<4: assert len({M(i,t) for i in F(t)})==2**t
    for i in F(t)[1:]:
        r = len(A[i])
        assert r<t and list(A[i])==sorted(set(A[i])) and all(x<t for x in A[i])
        assert len(C[i])==2**r and C[i][0]==0
        k = d(i,t)
        for _ in range(t): k = val(i,t,k)
        assert k==t
        if A[i]==tuple(range(r)): assert C[i]==F(r)
        for b in F(r):
            c = prod(i,b)
            assert c in F(t) and (c==0 or c>i)
            assert visible(i,b,c,t)
            if t<4 and b: assert [w for w in F(t) if visible(i,b,w,t)]==[c]
            for y in F(r):
                assert prod(i,prod(b,y))==prod(c,prod(i,y))
            for s in range(t):
                assert M(R(i,s),s)==tuple(k for k in A[i] if k<s)
                assert R(c,s)==prod(R(i,s),R(b,s))
assert A[1]==A[9] and all(M(prod(1,b),4)==M(prod(9,b),4) for b in F(2))
assert (prod(1,13),prod(9,13))==(2,10)
assert (prod(2,13),prod(10,13))==(3,11) and A[3]!=A[11]
print("checked")
```

**Computed.** The certificate above ran successfully with assertions enabled. I also ran the pinned scripts `check-direct-cut.py` and `drafts/check-huge-variants.py` without the optional older checkout. The direct cuts gave $32\to31,\ 64\to61,\ 128\to121,\ 46\to45$ labels, with $1,5,21,1$ tested pairs respectively. The examples and obstruction in the variants script passed. Its 1,090-label example relies on inherited distributivity. These are finite regression checks.

**Decision — continue.** The finite question has no mechanism for naming models. The whole-interval test has a concrete origin in retaining the fourth trajectory point before clipping, and the upper proof uses a fixed order of hugeness. The remaining strength question is the separate lower implication. Novelty and exclusion of an elementary construction still require independent evidence.

[R]: ../README.md
[A]: ../proof-audit.md
[U]: ../drafts/huge-P-variants.md
[D]: ../../../delayed-deletion/upper-bound-attempts/DD-generated-filters.md
[P]: ../../../huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md#2-why-one-huge-cardinal-is-a-natural-source
[H]: https://hexagonmath.org/pdf/2612.03816v1#page=2
[H14]: https://hexagonmath.org/pdf/2612.03816v1#page=39
[HM]: https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/HUGE/Measure.lean
[HR]: https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/Transfer/Equivalence.lean
