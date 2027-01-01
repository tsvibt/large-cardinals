> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-interpolation.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Interpolation at two-hugeness

Research note · 25 December 2026

**Results.** In the two-huge case there is exactly one new value to prescribe. It is the image of the fourth generated critical point, counting the starting point as first. In a variant of the recursive families, even this prescribed value can be removed from the problem. It suffices to continue the old filter to the requisite length at any width below the next target. The last bit can then be made to land at precisely the required place.

The main advances are in §§7–8. Write $\lambda=\kappa_2$, $D=\kappa_3$ and let $\theta$ be the first inaccessible above $\lambda$ in the target used for interpolation. A single two-huge measure gives a coherent continuation on **every input below $\theta$**, with all outputs below $D+D$. This crosses $\lambda^+$, where copying the original enumeration becomes impossible for the usual measure. For each fixed finite $n$ I can then add $n$ further inputs starting at $\theta$. The needed length $q$ is still larger than $\theta+n$. I have not obtained four passes by this route or arbitrary lengths from fixed-order hugeness.

The reason a longer continuation is possible is that different challenges need different parts of the tail. A single challenge can be compressed, together with its response tree, by renumbering fewer than $\lambda$ positions. I use the original embedding on those short descriptions. A direct limit of their index orders puts the separate answers on the same well-order and preserves their common prefixes.

The distinction between versions matters. Section 2 applies to the original basic hierarchy as well. For the positive results in §§3–8 I use a variant with three additional restrictions on the old response rules. It has its own domains of challenges. If the continuation reaches the required length, the new top algebra will still use only the weaker recursive rules.

## 1. The problem

Use [the generated filters note](DD-generated-filters.md), §§1–4, and [the extra pass note](DD-extra-pass.md), §§2–4. Here is the setup in brief.

At width $s$ enumerate a mask $A\subseteq s$ increasingly on its length $\ell a=\operatorname{otp}(A)$, then saturate at the marker $s$. Write $d(a)$ for the first moved point, with default $s$. A label carries such an action and a well-founded tree of future responses. There is a single identity $e$. For a proper label $a$ the orbit from $d(a)$ reaches the marker in finitely many steps. Its children $L_a(b)$ are indexed by all labels at width $\ell a$. Products are $e*y=y$ and $a*y=L_a(y|\ell a)$, where $|t$ denotes restriction to width $t$. For $c=a*y$ require

$$
         ca=ay,\qquad d(c)=a(d(y)),\qquad
         \operatorname{ran}(c)\cap\operatorname{ran}(a)
                        =\operatorname{ran}(ay).                      \tag{1}
$$

Ranges here omit the marker and juxtaposition means composition. Require $a*e=e$. The cut $P_t$ fixes inputs below $t$ and saturates from $t$. Its left action returns the restriction to $t$ padded back up, taking identity to identity. A proper label pads by keeping the identical tree and mask. Restrictions preserve products as labels, including the child rules. In particular the restricted child at width $v$ depends only on the restriction of the challenge to the number of mask points below $v$. These are the basic rules. Ordinary DD retains just the first two equations in (1).

Take a two-huge ultrapower $j:V\to M$ by a set measure $U$, and write

$$
 \kappa=\kappa_0=\operatorname{crit}(j),\quad \kappa_{a+1}=j(\kappa_a),
 \quad \lambda=\kappa_2,\quad D=\kappa_3,\quad T=\kappa_4 .
$$

The target $M$ is closed under $\lambda$-sequences in $V$. Use also $i:M\to N$, the internal ultrapower by $j(U)$. Thus $N$ is closed under $D$-sequences in $M$. The map $j\upharpoonright M:M\to N$ is elementary by relativizing to the ultrapowers definable from their measures. It is different from $i$. The calculations of the families agree through $\lambda+1$ between $V,M$ and through $D+1$ between $M,N$.

At width $D+1$ the old starter $P$ has enumeration $j$ through input $\lambda$, including $\lambda$ itself, and response rule

$$
                   P*y=j(y|(\lambda+1)).
$$

Write $B=\langle P,e\rangle$, $C=\{d(b):b\in B,\ d(b)<D\}$. The extra pass theorem asks for an old label $Q$ at width $T$ in $N$ satisfying

$$
 Q|(D+1)=P,\qquad Q(t)=j(t)\ (t\in C),\qquad Q(D)=T.                 \tag{2}
$$

The prefix is an equality of entire labels. If we have (2), on $C\cup[D,T]$ the new starter $H$ acts by $j$ through $D$ and then saturates. On the left use $H*y=j(y|(D+1))$. On the right old proper left factors can use $Q$ since they kill $T$. A separate label for the restriction of $H$ below $T$ handles the final cut and makes both projections homomorphisms. Rank descent and factorization through locally finite algebras then give a finite DD board. This is why (2) suffices.

## 2. The exact number of interpolation conditions

**Proposition 1.** Even in the basic hierarchy, the algebra $B$ is the 32-element classical Laver table on labels. Its visible first moves in order are
$$
                       \kappa,\quad\kappa_1,\quad\lambda,\quad q,\quad D,
 \qquad q=((P*P)*P)(\kappa_1).                                      \tag{3}
$$
Thus the sole value in (2) not given by the prefix is $Q(q)=j(q)$.

### Why left distributivity is available just here

Within the basic family mark some labels as follows, by induction on width and then tree rank. Mark $e$. For a proper root require that all smaller restrictions be marked, that its responses to marked labels in its shorter domain be marked, and that its child map preserve products on those marked labels. Marking uses the original raw trees and products throughout.

The marked elements form a subalgebra by the definition and the restriction law. Their products are left distributive. The construction is absolute across the two agreements just stated, by the same width and rank induction. The image seed is marked at every prefix. Indeed the child map at a proper prefix of width $v$ is $b\mapsto j(b)|v$, which preserves products and sends marked inputs to marked outputs by elementarity and restriction. Smaller seed prefixes are marked by induction. This applies to $P$ and the variant in §3. It makes no claim that all basic labels are marked.

The left-associated powers $x_1=P$, $x_{m+1}=x_m*P$ reach $e$ by tree descent. By [Hu, Lemma 3.1 and §3.1](https://hexagonmath.org/pdf/2612.03816v1#page=6) they form a classical table of size $2^n$. Their restrictions to any width $v$ similarly form a table of size $2^{n_v}$. The map is reduction of the indices modulo $2^{n_v}$, since it sends the generator to the generator.

### Counting the first moves without assuming they are distinct

The numbers $n_v$ start at zero, are nondecreasing and cannot jump at a limit. The identity test for each power is just whether its mask fixes all points below the width. At a limit all these tests are determined below it, and there are only finitely many powers.

At a successor $v+1$ an increase from $a=n_v$ is at most one. Otherwise in the new table the power $x_{2^a}$ starts at $v$. Its self-answer must start at the marker and be $e$. But in the quotient of size $4m$ with $m=2^a$ the entry $m*m$ is $2m$. To see this, for $1\le b<m$ the period of row $m+b$ at size $2m$ is at most $m-b$ and is a power of two. At size $4m$ its period therefore divides $m$. The row recursion gives $m*b=m+b$ successively for $1\le b\le m$, including the case $m=1$ by the first column. This is a contradiction.

It follows that the distinct visible first moves are indexed in order by $0,\ldots,n-1$, and that the index of $d(x_m)$ is the two-adic valuation of $m$ truncated at $n$, with $n$ the marker. Indeed $x_m|v=e$ exactly when $2^{n_v}$ divides $m$. The first-move equation in (1) now gives exactly the classical row actions on this ordered set.

The first row sends indices $0,1,2$ respectively to $1,2,4$ when the outputs are visible. This is the calculation at size 32, preserved at every higher level by reduction. For a smaller level the same calculation clips the outputs. The three steps of $P$ are visible and the third lands at the last visible point $D$. Hence $n=5$. If $A=P*P$ and $Z=A*P$, then $Z(\kappa)=\lambda$ and $Z(\lambda)=D$ by (1). Thus $Z(\kappa_1)$ is strictly between them and is a generated first move since $d(A)=\kappa_1$. This proves (3).

### The reflection available at this one point

Put $p=P|(\lambda+1)$ and $J=j(q)$. We will use
$$
        V_q^M\prec V_D^M,\qquad V_J^N\prec V_T^N.                    \tag{4}
$$
Here $q$ is strongly inaccessible in $M,N$ and $J$ is strongly inaccessible in $N$.

Indeed $p$ is the label with mask $j\,''(\kappa_1+1)$, defined from $U$ in $V$. Hence $A=j(p)$ is the seed for $i$ through $\lambda$, and $Z=i(p)$ by the seed rule. We have $V_\kappa\prec V_{\kappa_1}$ by restriction of the embedding fixing $V_\kappa$ pointwise. Applying $j$ and using agreement gives $V_{\kappa_1}\prec V_\lambda$ in $M$ and $N$. For all $\alpha<\kappa_1$ with $V_\alpha\prec V_{\kappa_1}$, we have $V_{p(\alpha)}^M\prec V_\lambda^M$, by applying $j$ to the inclusion assertion in $V$. This universal statement holds in $M$ by agreement below $\lambda$. Transfer it with $i$ and take the new argument $\kappa_1<\lambda$. It gives $V_{Z(\kappa_1)}^N\prec V_D^N$. The same argument with inaccessibility gives inaccessibility at $q$. Agreement through $D$ transfers these facts to $M$, and $j\upharpoonright M$ gives (4).

For the usual measure with index set of size $\lambda$, $q$ cannot be inaccessible in $V$, since $|D|^V\le 2^\lambda$. In particular $j\,''q\notin M$. Otherwise evaluating representatives along these image indices would give closure under $q$-sequences, making inaccessibility at $q$ absolute. The distinction between an entire literal image and the single prescribed value is therefore essential.

## 3. Three restrictions on the old families

Use $G_s$ for a hierarchy built from the basic rules with the following three additional requirements, using $G$ itself for all domains.

1. For a proper root $a$, whenever $u<\ell a$ and $b\in G_u$ is read by padding, require
$$
                  L_a(b)\in G_{a(u)}                                \tag{5}
$$
as a raw tree, padded up. Equivalently the answer is already its own restriction at $a(u)$. The restriction law by itself would only identify that restriction.
2. A proper mask other than a cut must have a strongly inaccessible first move $d$, and there must be a strongly inaccessible cardinal in $(d,a(d)]$.
3. For every strongly inaccessible $\mu$ with $\mu\le s$ and no strongly inaccessible cardinal strictly between $\mu$ and $s$, a proper root moving a point below $\mu$ must have length less than $\mu$.

As with the basic rules, impose these conditions at every prefix. The canonical cuts satisfy all three. Padding a proper root preserves its length, its first move and its visible outputs. If the larger width first enters the interval from $\mu$ through the next inaccessible, a padded root from below $\mu$ already has length less than $\mu$. This verifies padding for the two size conditions. For (5) the tree and the input domain are unchanged. The construction by well-founded trees and the restriction and padding homomorphisms therefore follow by the width and tree inductions of the generated filters note.

The small-code and agreement arguments at an inaccessible $\theta$ are unchanged. Through $\theta+1$ all relevant tests of inaccessibility are absolute under the corresponding closure. A noncut with first move $\theta$ cannot occur at width $\theta+1$. The unique exceptional proper root of length $\theta$ at that width remains the cut $P_\theta$. In particular $G_\theta=\bigcup_{u<\theta}G_u$ and each shorter family has size less than $\theta$.

The ordinary image seeds still work, as checked in §5. Proposition 1 and the extra pass theorem thus apply to this version. We impose no general left distributive law.

The first rule is also automatic in the fully distributive hierarchy. In fact $a*P_u=P_{a(u)}$ for $u<\ell a$, by (1) at the first move. Apply left distributivity to $a*(P_u*b)$.

## 4. Removing the endpoint condition

**Proposition 2.** For $G$ at two-hugeness, (2) is equivalent to the following statement in $N$.
$$
 \exists s<T\ \exists x\in G_s\quad
        s\ge D+1,\quad x|(D+1)=P,\quad \ell x\ge q.                 \tag{6}
$$
In particular no prescribed value above the old prefix occurs in (6). The input $q$ itself need not yet have a visible image.

We give details about changing the last position, since changing a mask by itself need not preserve its future responses.

### Moving a last position

Suppose a label $b$ at width $u+1$ has proper prefix $b|u$ that is already a raw label at width $l\le u$. Subject to the two cases below, for $v\ge l$ change the last position $u$ to $v$, retain the prefix by padding from $l$, and copy the last bit. The entire tree can be moved when $v\ge u$. In moving downward we use only the following case. The old last position $u$ is inaccessible and a limit of inaccessibles, and $l<u$ bounds the supports and lengths of the stopped tree described below, with $v$ sufficiently large below $u$.

Here is the recursion. Identity stays identity and $P_u$ becomes $P_v$. At a node with proper prefix having length $m<l$, the full length is $m$ or $m+1$, hence at most $l$. Keep the same input labels and move each child by the same rule. Its prefix at $u$ is the old prefix root acting on the restricted input, so it belongs to $G_l$ by padding and the product law. If the child prefix is identity, only the two special cases are possible. The construction is by tree rank.

The new prefix at $v$ is the prescribed old prefix, including the whole rule. This verifies all smaller projections by transitivity. For (1), mask entries in the proper prefix are below $l$. The parts of every child mask below the old last position are either supported below $l$ or form the entire prefix. At an input equal to the last position, any proper child saturates and identity fixes it. These facts verify the two equations and the intersection test after moving the last point. The orbit still crosses. A proper cut below the last position has its original padded children. In (5) a required bound below $l$ is unchanged because the relevant child was already padded there. A bound equal to $u$ is replaced by $v$ with the child padded from its prefix. For the second rule a changed first output only increases under an upward move. For the third rule, if the new width first enters the interval from $\mu$ through its next inaccessible then the old width was below $\mu$ and the length is unchanged. In the other case the old length bound still applies.

For the downward case used here $u$ is a limit of inaccessibles. Stop at $e,P_u$. Every other node has length less than $u$ by inaccessibility. The stopped tree has fewer than $u$ nodes, since branching is less than $u$ and paths are finite. Their projected raw labels occur below a common $l<u$ by regularity and the boundedness lemma at an inaccessible. Enlarge $l$ to bound the lengths as well. Choose an inaccessible $\rho$ with $l<\rho<u$ and take $\rho<v<u$. Any changed first output is large enough for the second rule, witnessed by $\rho$. For the third, any relevant $\mu$ must exceed $l$ since otherwise $\rho$ would lie strictly between $\mu$ and the new width. The lengths at proper-prefix nodes are at most $l$, as required. The same recursion works. This proves the two forms of the move.

### Adding the endpoint at a limit of inputs

Suppose $x\in G_s$ has length exactly $q$, with $q$ inaccessible and $s<J$. Pad to $J$, then add one last bit at $J$, producing an enumeration $a$ of length $q+1$ with $a(q)=J$. In our application the first move is $\kappa$ with first value $\kappa_1$, and the length $q+1$ is below $J$, so both size rules hold. Its orbit crosses since $x(\lambda)=D>q$.

For a right challenge $b\in G_{q+1}$ use identity for $e$, and $P_J$ for $P_q$. If $b$ is padded from $G_q$, use $L_x(b)$ padded. Recall that $q$ is a limit of inaccessibles by (4), since $D$ is one. For every other $b$ its prefix $b_0=b|q$ is proper. Move its last position down to a sufficiently large $u<q$ as above, obtaining $b^u$ at width $u+1$ with prefix $b_0$ padded from below $u$. Put
$$
                     c=L_x(b^u)|(x(u)+1).
$$
By (5) and the restriction law,
$$
                         c|x(u)=L_x(b_0)
$$
as raw trees. This prefix is proper because $d(b_0)<u$ and $x(d(b_0))<x(u)$. Move the last position of $c$ from $x(u)$ up to $J$. Use the result as the new child at $b$.

To check the prescription, on inputs $t<u$ the old relation at $x(t)$ is unchanged except for the replacement of the last output $x(u)$ by $J$. On $u\le t\le q$, the challenge $b$ is already saturated, and the new child has length at most $x(u)$, so its value at $a(t)$ is the marker as required. The same argument with ranges proves exact intersection, since the prefix range lies below $x(u)$ and the copied last bit is exactly the hit required by $b$. The first move is preserved. Every child restricts at $J$ to the old child for $b|q$. This gives all projections. The choices for padded inputs give (5), including at $q$. The children are already well-founded and a root can be placed above them.

### Proof of Proposition 2

Given (2), restriction to $J$ gives length exactly $q$, since $Q(q)=J$. Conversely if (6) holds, the existential assertion with $s$ ranging over the ordinals of $V_T^N$ holds there by the small-code calculation at $T$. All its parameters are in $V_J^N$, including $P$. By (4) it holds with $s<J$. If the length exceeds $q$, restrict at $x(q)$ to get length exactly $q$ without changing $P$. Add the endpoint by the preceding construction and pad to $T$. Since $q<D$, the resulting label has saturated by $D$. Proposition 1 supplies all the other conditions in (2). This proves the equivalence.

There is a related limit fact. In $N$ it suffices to have a coherent increasing chain of prefixes at widths below $J$ with lengths cofinal in $q$ from below, all extending $P$. Take a cofinal subchain of size $q$ and its union, at width the supremum of those widths, still below $J$. Every input label from $G_q$ is padded from some $G_u$, $u<q$. Its response is frozen at the first stage of length greater than $u$ by (5) and hence is already a well-founded tree. These responses give the union root, with the prescribed earlier restrictions. The first move is unchanged, and any inaccessible whose size interval contains the union width is at least $D$ since the width exceeds $D$. The length $q$ is less than $D$. Thus separate witnesses at unbounded lengths would suffice if they could be chosen along one branch.

## 5. Reaching every input below the successor cardinal

Write $L=\lambda^+$. The three computations of $L$ in $V,M,N$ agree. For example, closure under $\lambda$-sequences puts into $M$ the enumerations witnessing that every ordinal below $L$ has cardinality at most $\lambda$. Use the stronger closure of $N$ in $M$ for the other comparison.

**Lemma 3.** For strongly inaccessible $\mu$ and $\mu\le s<\mu^+$,
$$
                              |G_s|\le\mu.                           \tag{7}
$$

Indeed, at width $s$ a proper label fixing all of $\mu$ must be a cut. Otherwise its first move $a\ge\mu$ would have first value at least $a^+\ge\mu^+$ by the second rule, outside the width. A proper label moving a point below $\mu$ has length less than $\mu$ by the third rule. Stop the tree at the identity and at cuts. All remaining nodes have masks of size less than $\mu$ and fewer than $\mu$ children. For the latter assertion the domains are at widths below $\mu$, where the small-code calculation applies. Finite paths and regularity give fewer than $\mu$ nodes in the stopped tree. The edge labels come from $G_\mu$, of size at most $\mu$, the terminal cuts are specified by ordinals at most $s$, and there are at most $\mu^{<\mu}=\mu$ codes for all such trees.

### Checking that the actual image seeds survive the size rules

We need this check both for the original $P$ constructed in $M$ from $V$, and for the new prefixes constructed in $N$ from $M$. In either case use the actual map $j$, with the indicated source and target. Its first move $\kappa$ and its first new value $\kappa_1$ are inaccessible there. Any proper initial segment before this output is just a cut. We check the length rule for every inaccessible $\mu>\kappa$ in the target.

For $\mu\le\lambda$ the source and target agree on inaccessibility there. There is a $\beta<\mu$ with $j(\beta)>\mu$ inaccessible in the target. If $\kappa<\mu<\kappa_1$ take $\beta=\kappa$, and if $\kappa_1<\mu<\lambda$ take $\beta=\kappa_1$. At $\mu=\kappa_1$ take a source inaccessible strictly between $\kappa$ and $\kappa_1$, and at $\mu=\lambda$ take one strictly between $\kappa_1$ and $\lambda$. These choices exist because the critical point is a limit of inaccessibles and the assertion transfers to $\kappa_1,\lambda$ by elementarity and agreement on the lower ranks. Thus below every width in the third rule for $\mu$, the image enumeration has length at most $\beta<\mu$, also if its domain stops earlier.

For $\mu>\lambda$ the original domain has length $\lambda+1<\mu$. The new literal domains considered below have length less than $L$, also less than $\mu$ since $L$ is the correct successor in $N$. These arguments apply at every prefix. The child rules preserve (5) by elementarity. The rank, child and restriction checks then proceed as for the ordinary seed.

### The simultaneous lift

**Theorem 4.** For each $r$ with $\lambda\le r<L$, there exists in $N$ a label $X_r\in G_{j(r)+1}^N$ with mask $j\,''(r+1)$ and lower prefix $P$. The labels can be specified externally so that
$$
                 X_{r'}|(j(r)+1)=X_r\quad(\lambda\le r<r'<L).       \tag{8}
$$

Fix $r<L$. The set
$$
                  E_r=\bigcup_{u\le r+1}G_u^M
$$
has size at most $\lambda$ in $M$ by (7), applied at $\lambda$, and the small-code calculation below $\lambda$. All its elements belong to $N$ by agreement through $D+1$. The graph of $j\upharpoonright E_r$ belongs to $N$. To see this, enumerate $E_r$ in $M$ by a list of length at most $\lambda$. Every image of an entry is in $N$ by elementarity of $j\upharpoonright M$. The list of pairs belongs first to $M$ by its sequence closure in $V$, and then to $N$ by its sequence closure in $M$. The same argument gives the graph of $j$ on $r+1$. This uses the original, fixed two-huge measure.

At every width $v\le j(r)+1$ take the mask of the image points below $v$. If its length is $u$ and the prefix is proper, use the children
$$
                         b\longmapsto j(b)|v,\qquad b\in G_u^N .
$$
Here $G_u^N=G_u^M$ and $v\le j(u)$. The entire list belongs to $N$ by the preceding graph argument. Each child is an existing well-founded tree there. The two equations of (1) and the intersection test follow by evaluation and membership on the image points. At $w<v$ with corresponding length $t$, the equality $j(b)|w=j(b|t)|w$ gives the lower rule, including the future responses. Identity prefixes and the first cut work by pointwise fixation through the small labels in $G_\kappa$. The orbit crosses since $r<D$ and the orbit reaches $D$ before needing any input above it. Together with the preceding check this gives $X_r$ by width induction. The prescription at every earlier width is independent of $r$, proving (8).

For example, this gives the whole literal mask through any input of the form $\lambda\cdot\lambda+\alpha$ for $\alpha<L$, and much longer ones. The proof uses no global left distributive law. The count works by ruling out two sources of large trees in the interval from an inaccessible to its successor.

### Varying the enumeration

At every $\lambda<r<L$ we can change the final output of $X_r$ to any $v$ with $j(r)\le v<J$, retaining the entire label below $j(r)$ and padding that prefix up to $v$. Use the upward move from §4. At the new input $r$ we can thus force a large jump even beyond the supremum of the literal outputs below $L$, while leaving the old response tree intact. This changes an actual value of the enumeration. The construction supplies no internal rule extending an arbitrarily chosen such jump through all later inputs.

## 6. An exact obstruction at the boundary

**Proposition 5.** For the usual two-huge ultrapower with index set of size $\lambda$, no label in $M$ or $N$ can agree with $j$ on every input below $L$. In fact a label in $M$ defined through those inputs cannot agree with $j$ on any unbounded subset of $L$ if all its values there are below $j(L)$.

Since $\operatorname{cf}^V L=L>\lambda$, every representative into $L$ is bounded. Hence $j\,''L$ is cofinal in $j(L)$. Inside $M$, $j(L)=D^+$ is regular and greater than $L$. If an increasing enumeration in $M$ agreed with $j$ on an externally unbounded subset of $L$, its range below $L$ would be cofinal in $j(L)$. Strict increase and unbounded agreement already force all its outputs below $L$ to be below $j(L)$. Cofinality here is absolute for the given set of ordinals. This contradicts regularity in $M$. The same exclusion applies to $N\subseteq M$.

Thus (8) is an external family of compatible internal labels. An internal collection of all of them would give the forbidden graph by union. Theorem 4 and Proposition 5 together locate the exact first failure for literal copying in this hierarchy. The obstruction itself applies independently of the choice of hierarchy.

There is also a timing constraint on any successful interpolation. In $M$ an increasing $Q$ visible through $L$ must take its first $L$ inputs either into a bounded subset of $j(L)$ or eventually to values at least $j(L)$. In the former case $Q(t)<j(t)$ eventually for $t<L$, by external cofinality. In the latter case $Q(t)>j(t)$ eventually there. The change therefore has a definite direction on a final segment. Sparse corrections to the literal graph which leave unboundedly many exact hits cannot work.

The next section crosses $L$ by the bounded alternative, retaining the old response rule below $D+1$.

## 7. A nonliteral continuation across the successor cardinal

There is a way to cross the boundary from §6. It uses the small number of tail positions mentioned by any **one** challenge. We embed the orders of these small supports in a single larger order, retaining all the extra positions introduced by taking their images. This gives a simultaneous lift without putting the whole literal image into $N$.

Let $\theta$ be the first strongly inaccessible above $\lambda$ in $N$. Then
$$
                       \lambda^+<\theta<q<D.
$$
Indeed $D$ is a limit of inaccessibles and (4) makes $q$ a limit of inaccessibles in the same rank calculation. The value of $\theta$ agrees in $M$ and $N$.

**Theorem 6.** In $N$ there is an $x\in G_s$ extending $P$, with
$$
                  \ell x=\theta,\qquad D<s<D+D.
$$
In particular $x$ has a visible value at $\lambda^+$, and $x(t)<j(t)$ eventually below $\lambda^+$. The length is still strictly below $q$.

### 7.1. Changing the numbering above an inaccessible

Work first in one model. Let $\mu$ be inaccessible and $\nu$ the next inaccessible. Use a width $w$ in $[\mu,\nu]$. Every label is identity, a cut, or has first move and length both below $\mu$. Indeed a noncut starting at or above $\mu$ would need to reach at least $\nu$ at its first move, and the third rule bounds the length of all the remaining proper labels.

Call the noncuts other than identity at these widths low. For a label $b$ stop its tree at all cuts and identities. Record the tail positions in $[\mu,w)$ that appear in masks at the remaining nodes. At terminal cuts $P_t$ record the height $t$ if $t\ge\mu$. Call the resulting set the support. It has size less than $\mu$ by the branching and length bounds. A cut contributes just its height, even if it fixes a very large interval.

Suppose $S$ contains the support, $S\subseteq[\mu,w)$, and $f:S\to[\mu,w')$ is strictly increasing, with $w'$ also in $[\mu,\nu]$. Leave positions below $\mu$ fixed. Move all recorded entries by $f$, send a recorded cut to the cut at its new height, and interpret identity at the new width. At every other node keep the same child indices. This is possible since all such lengths are below $\mu$. Denote the result by $f_*b$.

Here are the details that make this a transformation of full labels.

* Work by tree induction, stopping at the canonical cuts. For a noncut root, the challenge domain has not changed. At a mask point below $\mu$, the value of a child is moved just as its visible output is moved. At a mask point at least $\mu$, an ordinary low child is already saturated. A cut child tests the order of that point relative to its cut height, which is preserved. Identity fixes it. This proves the two equations of (1), and the same observations on membership prove exact intersection.
* The first move of a noncut is below $\mu$. If its first output is moved in the tail, $\mu$ itself still witnesses the required inaccessible between the first move and the output. A point entering the tail saturates on the next step. The length rule is preserved since all noncut lengths are below $\mu$ and the part below $\mu$ is unchanged.
* For a prefix $v'\ge\mu$ use the old cut in the support that corresponds to it. More precisely take $v$ to be the first element of $S$ whose image is at least $v'$, or $w$ if there is none. Restricting the new label to $v'$ amounts to moving the old restriction to $v$ using the retained part of $S$. A cut height discarded by restriction gives identity. At a noncut root the restricted child domains have the same length on both sides and the assertion holds child by child. If the restricted root has become a cut below $\mu$, its padded children are unchanged there. Prefixes below $\mu$ are unchanged. This proves the prefix assertion by induction on the new width, with the tree induction supplying the individual children. In the same argument a child already padded from the width given by a mask entry remains padded from the corresponding new width. This verifies (5). A terminal cut uses its own canonical rule throughout.

These moves compose and ignore extra positions included in $S$ but unused by the tree. Both facts follow directly on the recorded data. In particular one can compress all the used tail positions to a short consecutive interval and recover the label by moving them back.

### 7.2. A common order for every small support

From now on work in $N$ and take
$$
                  I=[\lambda,\theta),\qquad
                  \mathcal S=[I]^{<\lambda}.
$$
For $S\in\mathcal S$ put $\delta_S=\operatorname{otp}(S)$. For an inclusion $S\subseteq R$, let $e_{SR}:\delta_S\to\delta_R$ be the increasing map of indices for that inclusion. Use the directed system
$$
                 j(\delta_S),\qquad j(e_{SR}).
$$
All its data are in $N$. The order types and the inclusion maps belong to $V_\lambda$ before taking images. The graph of $j$ on $V_\lambda$ belongs to $N$ by the two sequence closures and $|V_\lambda|=\lambda$. In particular this definition does not require a list of the $j(S)$.

The direct limit of these linear orders is well ordered. Any countable decreasing sequence would have representatives in countably many supports. Their union has size less than $\lambda$, putting the alleged descent in one ordinal. Write $\eta$ for the order type and $k_S:j(\delta_S)\to\eta$ for the limit maps. There are fewer than $D$ supports by inaccessibility of $D$ in $N$, and each component has size less than $D$. Hence $\eta<D$.

There is a canonical strictly increasing map $g:I\to\eta$. For $t\in S$ set
$$
                      g(t)=k_S(j(\operatorname{index}_S(t))).
$$
Coherence gives independence of $S$. In particular $g(\lambda)=0$, since adjoining the least element $\lambda$ to any support puts its index first. The range of $g$ is cofinal, since every support is bounded in $\theta$ and one can adjoin a larger position. The order $\eta$ can have extra positions between points of $g$.

At width $s=D+\eta$ use the enumeration
$$
                x(t)=
                \begin{cases}
                  j(t) & t<\lambda,\\
                  D+g(t)&\lambda\le t<\theta .
                \end{cases}                                         \tag{9}
$$
It has the old mask through $D$ and crosses after the orbit reaches $D$. The length rule at its prefixes up through $D$ is the one already verified for the seed. At the larger widths used here any relevant inaccessible is at least $D$, and the length is at most $\theta<D$.

### 7.3. Lifting a challenge

For $b\in G_\theta^N$ choose a support $S$ containing every recorded tail position of $b$. Use §7.1 to compress it to $b_S$ at width $\lambda+\delta_S$, by taking each tail position to $\lambda$ plus its index in $S$. Now take $j(b_S)$ at width $D+j(\delta_S)$, and move its tail by
$$
                       D+i\longmapsto D+k_S(i).
$$
Let $L(b)$ be the resulting label of width $D+\eta$. All these target widths lie between $D$ and the next inaccessible, so §7.1 applies there too.

This is a single construction in $N$. The input computations agree with $M$ through $D+1$. There are at most $\lambda$ labels altogether in the compressed widths $\lambda+\delta$ for $\delta<\lambda$, by (7). Thus the graph of $j$ on their union is in $N$ by the same argument as in Theorem 4. No graph on all of $G_\theta$ is needed.

If $S\subseteq R$, the compressed $b_R$ is obtained from $b_S$ by the move on tail indices $e_{SR}$. The operation on the stopped trees is definable in $M$ as well as in $N$. Apply $j\upharpoonright M$ to the equality. The corresponding move after the image is $j(e_{SR})$. Since $k_R j(e_{SR})=k_S$, the final answer is the same. Passing to unions proves independence for any two supports.

### 7.4. Checks at the root and every prefix

If $b$ is identity use identity. If $b=P_t$, the construction gives $P_{x(t)}$. In the remaining cases the input length is below $\lambda$ and the output length below $D$. For $t<\lambda$, evaluate $j(b_S)$ at $j(t)$. An output below $\lambda$ before taking images goes to its $j$-value. A recorded tail output goes to $D+g(b(t))$ after the last move. Saturation remains saturation. Thus $L(b)(x(t))=x(b(t))$. For $t\ge\lambda$ both sides saturate. The first move is transported since it is below $\lambda$. For exact intersection below $D$ use membership at $j(t)$. For $t\ge\lambda$ enlarge the support to include $t$ first. The point $D+g(t)$ then comes from its actual index, and membership is again precisely membership in the original mask. Injectivity of the movement on the full component is important here.

For $t\in I$ include $t$ in the support and put $\beta=\operatorname{index}_S(t)$. In the compressed source the restriction at $\lambda+\beta$ is the compression of $b|t$ using $S\cap t$. After taking images the corresponding boundary is $D+j(\beta)$. In the final order it is $D+g(t)$. By §7.1, restriction there moves exactly the earlier component via $k_{S\cap t}$, because the inclusion of the initial segment is the initial-segment map and remains so after applying $j$. Consequently $L(b)|x(t)$ depends only on $b|t$, including its response rule. If $b$ is padded from that width, its response is already padded from $x(t)$. For $t<\lambda$ both assertions follow from the unchanged lower part and ordinary elementarity. In particular (5) holds.

For an intervening width $v<s$, let $t$ be the first input with $x(t)\ge v$, which exists by cofinality. Clip the preceding calculation at $v$. This gives the required dependence on $b|t$ at every gap, not just at image positions. The projected root rules now follow by width induction, using the existing well-founded children in the target family. At identity prefixes and the first cut the pointwise fixed lower labels give the canonical rule. At width $D+1$ the result is exactly $P$. For instance include $\lambda$ and $\lambda+1$ in the support. They have successive indices 0 and 1 in every enlargement, so $x(\lambda+1)=D+1$, and the compressed rule through $\lambda+1$ gives the original $j(b|(\lambda+1))$ there.

This proves Theorem 6. The construction works because a single low challenge, with its full stopped response tree, has small support, even though the family of all those challenges is too large for the original graph argument.

## 8. Crossing the first inaccessible

The argument can go further without changing the rules of §3. Write $\Theta=j(\theta)$, the first inaccessible above $D$ in $N$. Fix a natural number $n$.

**Theorem 7.** The label $x$ of Theorem 6 admits an extension in $N$ with
$$
                 x(\theta+a)=\Theta+a\qquad(0\le a<n).
$$
Its width is $\Theta+n$ and its length is $\theta+n$. At $n=0$ take the padding of $x$ to width $\Theta$. The construction is for each finite horizon. The choices beyond $\theta$ are not asserted to agree for different horizons.

### 8.1. The new challenges

For $0\le m\le n$ consider $G_{\theta+m}$. In addition to cuts and identity there are just two possible forms.

* A label with first move below $\lambda$ has length less than $\lambda$, by restricting first to $\theta$ and then counting at most $m$ further hits. Call it low.
* A noncut with first move at least $\lambda$ has first move exactly $\lambda$. Its mask is $[0,\lambda)$ followed by a nonempty subset of $[\theta,\theta+m)$. Call it high. These assertions follow from the second rule of §3 and the absence of intervening inaccessibles.

The new high labels can have complicated response trees. Their masks alone do not specify those trees. What matters for lifting them as right inputs is their prefix relation, including padding.

For each level $m$ form the tree of high labels together with the single base cut $P_\lambda$. Use restriction for the predecessor and distinguish the one edge at each parent that pads it unchanged to the next level. The initial level has only the cut. Color each vertex by its finite list of hits at or above $\theta$. Give a vertex at the last level just that type. Inductively downward, give a vertex its color, the type of its padded child, and the set of types of its other children. There are only finitely many types at every level. Multiplicities play no role.

Map this tree to itself starting with its root. At a vertex already mapped to one of the same type, send the padded child to the padded child. For each other child type choose one child of that type at the image vertex and use it for every child of that type. This defines maps $R_m$ with finite image preserving masks, restriction and padding. They fix the base cut. The construction can be performed in $N$.

For a low label stop its tree at cuts, identity and high nodes. Replace each high terminal by its $R_m$-image, leaving the low nodes and child indices unchanged. For a high root simply use $R_m$. Cuts and identity are unchanged. This operation preserves membership and all the masks. At a low node the equations depend only on its children's masks. The projection conditions below $\theta$ are unchanged since a high terminal has the same restrictions there as before. At levels $\theta+a$ they hold by commutation of $R_m$ with restriction. A high child previously padded from some such level stays padded from that level, so (5) is preserved too. These checks are a tree induction at each of the successive widths. A low node that becomes a cut on restriction has its original canonical children there, since a cut below $\lambda$ takes its children from below $\lambda$. This also proves that the replacement on whole labels commutes with restriction and padding. We never use it as a product homomorphism.

### 8.2. Compression with a fixed final interval

Record the support of the stopped tree only in $[\lambda,\theta)$, using the cut-height convention of §7.1. Keep the last $m$ positions fixed, and keep high terminals as entire labels. Include $\lambda,\ldots,\lambda+n-1$ in every chosen support, whether used or not. The required supports still have size less than $\lambda$.

The moves of §7.1 work with these conventions for increasing maps of supports into $[\lambda,\theta)$ fixing those first $n$ positions. Here the overall width stays $\theta+m$. The only additional evaluation to check at a low node is the case of a high child. It fixes inputs below $\lambda$, can have new visible values only at $\lambda,\ldots,\lambda+m-1$, and those values belong to the fixed final interval. Thus every such evaluation commutes with the move. Its membership test also commutes since its mask has no points in $[\lambda,\theta)$. Cut heights in the final interval stay fixed. For the low nodes no first-move witness is lost, and the length bound holds as before. Prefixes at or below $\theta$ use §7.1, and the later prefixes follow by keeping the finite final interval in its original order. The same argument works with $D,\Theta$ in the target. Here $D$ is a limit of inaccessibles, so the size rules below $D$ are unaffected by moving positions above it.

Compress each normalized label using the indices of its support as before, this time at the unchanged width $\theta+m$. The low recorded entries in the middle interval now all lie below $\lambda+\lambda$. There are only $\lambda$ possible symbols for low node data and edges, the high terminals come from the finite image of $R_m$, and fewer than $\lambda$ nodes occur in the stopped tree. Terminal cuts are either at the compressed heights, below $\lambda$, or among the finitely many final positions. Thus the whole family of these compressed labels has size at most $\lambda$.

For the use of closure this last bound is available in $M$. The finite lists of actual high representatives in $N$ are also in $M$. In $M$ count **all** stopped codes with these representatives, the indicated bounds on entries and fewer than $\lambda$ nodes, without requiring them to be selected by any particular normalization. The families below $D$ agree. As in Theorem 4 the graph of $j$ on the resulting set of labels belongs to $N$. There is no need to collect the images of unnormalized high labels.

### 8.3. The response rules above the boundary

For an input at level $m$ first normalize and compress as in §8.2. Take the actual $j$-image of the compressed label, at width $\Theta+m$. Move the recorded middle positions by $D+a\mapsto D+k_S(a)$, leaving the final interval and the image high terminals fixed. This last move is legal. The indices $0,\ldots,n-1$ are fixed by $k_S$ because they represent the first $n$ points of the whole interval, and no earlier positions can be inserted in an enlargement of the support.

Support independence follows exactly from the inclusion maps of §7.3. One can work with the cofinal collection of supports containing the first $n$ positions. The normalized high terminals stay the same when the support is enlarged. At adjacent levels the choices commute with restriction and padding by construction, using a common support. At width $\Theta$ the answer is the padding of the answer in §7.3. Indeed the restriction of the compressed source to $\theta$ is the padding of the earlier short compression. On the target side all recorded middle positions move into $[D,D+\eta)$, giving precisely the padded old tree. This verifies the entire intervening gap as well.

For a low challenge the two composition checks at inputs below $\lambda$ and at or above $\lambda$ are as in §7.4. For the final points the extra membership test is literal membership at $\Theta+a=j(\theta+a)$. A high challenge fixes everything below $\lambda$. Its normalized image fixes everything below $D$ and copies its finite list of final hits at $\Theta$. Since the enumeration sends $\lambda+a$ to $D+a$ for $a<n$ and $\theta+a$ to $\Theta+a$ for $a<m$, the equations and exact intersection follow also in this case. Cuts and identity have their usual answers. The right hand sides of these checks involve the original challenge, since normalization has preserved its mask.

This gives the entire rule one width at a time, always over existing well-founded children. The new roots still cross at $D$, and the third size rule holds at the added widths since $\theta+n<D<\Theta$. This proves Theorem 7.

The next limit presents a specific difficulty. At a finite horizon the downward calculation in §8.1 produces finitely many types. A choice that preserves all tests up to one horizon need not preserve the tests at a larger horizon. Even compatible finite choices would require checking the existence of a well-founded response for any new challenge first completed at the limit. There is still no branch reaching $q$.

## 9. Finite check of the index calculation

This Python check computes the table only at size 32. The proof that this is the correct size for $B$ is in §2.

```python
from itertools import product

def table(n):
    size = 1 << n
    rows = {0: list(range(1, size)) + [0]}
    for a in range(size - 1, 0, -1):
        row = [(a + 1) % size]
        while row[-1]:
            prev = rows[row[-1]]
            row.append(prev[a % len(prev)])
        rows[a] = row
    def star(a, b):
        row = rows[a]
        return row[(b - 1) % len(row)]
    return star

star = table(5)
def val(x):
    return (x & -x).bit_length() - 1 if x else 5
def act(x, t):
    return val(star(x, 1 << t))

assert [act(1, t) for t in range(6)] == [1, 2, 4, 5, 5, 5]
A = star(1, 1)
Z = star(A, 1)
assert [act(Z, t) for t in range(3)] == [2, 3, 4]
assert val(star(Z, A)) == 3
for a, b in product(range(32), repeat=2):
    c = star(a, b)
    assert val(c) == act(a, val(b))
    for t in range(6):
        assert act(c, act(a, t)) == act(a, act(b, t))
print("32 rows, 1024 pairs, interpolation index 3")
```
