> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-two-source-obstruction.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# What has to enter the reserved DD copy

26 December 2026

**Result.** The two-width construction cannot be repeated with a rule that later answers must jump over the two source intervals. Even one fixed right first move forces many distinct answers that enter both intervals. This is a finite obstruction, independent of the optional choices that could produce arbitrary countable orders in the previous example.

On the positive side, there is a precise, weaker selection problem. Look only at the first $\omega$ generated points, if there are that many before the requested last pass. It suffices to make the projected choices of answer depend on the projected operands there, with finitely many exceptional answer masks. There is a weaker criterion using least ranks in §5. Both criteria concern the actual histories of the labels. A separate calculation identifies the only place the first possible open gap can get started.

I have not established either selection criterion from 2-hugeness. The implication $H(2)\Rightarrow\mathrm{DD}$ and the comparison with LT remain open in this investigation.

## 1. Setting

The inputs here are the [ranked selection](DD-selection.md), [copying calculation](DD-generated-order.md) and [two-width preparation](DD-reserving-a-copy.md). I spell out the hypotheses used.

A mask is a strictly increasing visible list on a well-order, followed by a constant marker $s$, which it fixes. Write $\delta A$ for the first move, default $s$, and $AB$ for $A$ after $B$. A proper mask crosses if a finite iterate takes $\delta A$ to $s$. Such a mask has no fixed visible point at or beyond $\delta A$. An answer $D=A\triangleright B$ satisfies
$$
 \delta D=A(\delta B),\qquad D(A(x))=A(B(x)).
$$
In $\mathrm{DD}(k)$ a finite family answers every pair at all inputs and includes $h$ with $h(0)>0$ and $h^k(0)$ visible.

Here the intermediate family consists of labels for crossing masks and the identity. Every pair has an answer on every specified finite list of inputs, one answer for the whole list. For a proper left label it can be chosen of strictly lower ordinal rank. Every label can be used on either side. Labels have finite histories from $h$ and the identity. Each new label has two earlier parents and satisfies the first-move rule exactly. Its **birth square** refers to these parents and need only hold on the tests at birth. In §4 require those tests to include the first three orbit points, as we may throughout the construction.

Let $C$ be the visible first moves, $o=\delta h$, and $u_i=h^i(o)$. Then $o=\min C$, and $C$ is invariant up to the marker by the first-move rule. Work on this restricted order. A visible output is counted only if its input belongs to this order. For a prefix, projection means clipping all outputs after it to a fresh marker. It commutes with products by extensivity, and with first moves by clipping. A finite prefix through $u_k$ suffices for $\mathrm{DD}(k)$ by requesting that whole list, then projecting.

### Realizing words by individual labels

For every finite word of labels and finite test set, there is a single label agreeing with the word there and with first move the minimum of the factors' first moves.

For $AB$, replace the pair by $(D,A)$ using the answer on the same test set. This preserves the product on the tests. It preserves the minimum first move because $A$ fixes $\delta B$ if $\delta B<\delta A$, and $A(\delta B)\ge\delta A$ otherwise. Stop when either factor is identity. This happens after finitely many replacements by descent of the left rank. Induct on word length, retaining the intermediate values needed by the next factor.

By induction on the births, every $y\in C$ is a word evaluated at $o$. For the induction step use $\delta D=A(\delta B)$, and use the empty word for $o$. Therefore
$$
                  C=\{F(o):F\text{ a label}\}\setminus\{s\}.
                  \tag{1}
$$
Every representative of $y>o$ in (1) has first move $o$. Equation (1) does not require that the initial birth squares were correct on all of $C$.

## 2. The two source intervals and a single test

Take $k\ge3$, with $k+1$ visible passes. Use
$$
 (a,b,c,d,e)=(u_{k-3},u_{k-2},u_{k-1},u_k,u_{k+1}),
 \qquad c<v<d<f<w<e.
$$
The two-width preparation supplies the following labels.
$$
\begin{aligned}
 j &: a\to b\to c\to d\to e, & j([b,c))&\subseteq[c,v),\\
 q &: c\to v\to d\to e, & \delta q&=c,\\
 R(a)&=v,\quad R(b)=d,\quad R(c)=w,\quad R(v)=e,\\
 M(v)&=w,\quad M(d)=e, &\delta M&=v .
\end{aligned}
$$
The extra bound for $j$ uses the actual preparation. Below $c$ the only relevant factors are $J_{ab}J_{bc}$. Each fixes the inaccessible $v$ above its target. The lift changing $f$ to $e$ leaves these values alone. Thus $j(x)<v$ for $x<c$. An arbitrary shifted starter need not have this bound.

Write $I=[w,e)$. Its preimages under $R$ and $M$ are respectively $[c,v)$ and $[v,d)$. The small left operands in the two-width construction can keep their active descendants out of $I$ after preparation. This leaves, among others, the actions of $R,M$.

For each right label $B$ with $\delta B=o$ choose just one answer $D_B=M\triangleright B$ tested at $o$. Then
$$
 Y:=\{D_B(o):\delta B=o\}\cap I
   = M\,''(C\cap[v,d)).
 \tag{2}
$$
Indeed $M(o)=o$, so $D_B(o)=M(B(o))$, and (1) supplies all the required right labels. Even $\delta D_B=o$ throughout this test.

Thus **finiteness of $Y$ is equivalent to finiteness of the whole generated prefix through $d$**. The map $M$ is injective on $[v,d)$, $q$ embeds $[c,v)$ into $[v,d)$, and $h$ embeds each preceding orbit gap into its successor. In particular this one test suffices for the desired extraction. It does not exhaust all possible sources of points in $I$.

## 3. Forced entries at one common first move

Put $L_2=L_3=1$ and $L_i=2^{L_{i-2}}$ for $i\ge4$. Let $k\ge5$ and $N=L_{k-1}-1$.

**Theorem.** There are $N$ right labels $B_i$ of the same first move $\beta\in(a,b)$ with pairwise distinct $B_i(b)\in(b,c)$. Fix $p=j(\beta)\in(b,c)$. Request the following answers, each on the one displayed input of its square. In every row, the displayed outputs are pairwise distinct as $i$ varies.

| Answer | Test | First move | Forced output |
|---|---|---|---|
| $D_i=j\triangleright B_i$ | $b$ | $p$ | $D_i(c)=j(B_i(b))\in(c,v)$ |
| $E_i=q\triangleright D_i$ | $c$ | $p$ | $E_i(v)=q(D_i(c))\in(v,d)$ |
| $F_i=R\triangleright D_i$ | $c$ | $R(p)\in(d,w)$ | $F_i(w)=R(D_i(c))\in(w,e)$ |
| $G_i=M\triangleright E_i$ | $v$ | $p$ | $G_i(w)=M(E_i(v))\in(w,e)$ |

In particular at least $2N$ distinct masks must serve in the last two rows, even if the two sets of outputs overlap. The two first moves distinguish the rows. A label already available may serve as an answer. The count is of distinct actions, without any requirement to give them new names.

### Proof of the common first move assertion

Call $[x,y)$ a link based at $z$ when a label has critical path $z\to x\to y$. To transport a link, ask the square at the two path inputs. Its new endpoints and base are their images under the left label, provided they stay visible.

Here is the part of the copying calculation we need. For every $i\ge2$ the gap $[u_{i-1},u_i)$ contains $L_i$ ordered disjoint links based at $u_{i-2}$. In addition, for $i\ge4$ put $(a',b',c',d',e')=(u_{i-4},\ldots,u_i)$. Then there are $m=L_{i-2}$ ordered disjoint links in $[d',w')$, based at a common $\beta\in(c',d')$, for some $w'\in(d',e')$.

For the induction, a shifted starter on any tail is obtained by transporting the previous tail through $h$. This handles $i=2,3$. At the five displayed points let $J$ be the shifted starter and take
$$
 r'=J\triangleright J,\quad g'=r'\triangleright J,\quad
 Q=g'\triangleright J,\quad T=Q\triangleright g',\quad U=T\triangleright g'.
$$
Ask the squares on the paths being used. Then $g'(a')=c'$, $g'(c')=d'$, $g'(d')=e'$, and $\beta=g'(b')\in(c',d')$. The path of $Q$ is $c'\to\beta\to d'\to e'$. Also
$$
 T(a')=\beta,\quad T(b')=d',\quad T(c')=w',\quad T(\beta)=e',
 \qquad \delta U=\beta,\quad U(\beta)=w',\quad U(d')=e'.
$$
Transport the $m$ earlier $a'$-links in $[b',c')$ by $T$. This proves the additional assertion. Write $P_j$ for the witnesses of those transported links, with paths $\beta\to x_j\to y_j$.

Starting with $[\beta,d')$, process the $P_j$ from left to right. Keep all the current intervals and also take the intervals bounded by the images of their endpoints under $P_j$. Before each step the old intervals end at or below $x_j$. The new intervals lie in $[x_j,y_j)$ and stay disjoint. Each is a $c'$-link by transport, since $P_j$ fixes $c'$. After doubling $m$ times remove the original interval and add its image by $U$, namely $[w',e')$. This proves the induction.

Now use $i=k-1$, so $c'=a,d'=b,e'=c$. **Before** adding the last image by $U$, the $2^m-1$ new intervals are precisely the successive copies with endpoints
$$
                       W(\beta),\ W(b)
$$
for the nonempty subwords of the ordered $P_j$ (increasing indices in order of application). Their right endpoints are distinct and lie in $(b,w']$. Each word has first move $\beta$. Realize each word by one label on $\beta,b$ using §1. This gives the asserted $B_i$.

The table now follows by the squares, the extra bound on $j$, and strict increase. In particular $q$ and $M$ fix $p$, and $R(b)<R(p)<R(c)$. This proves the theorem.

### Scope

The values of $N$ at $k=5,7,9,11,13$ are $1,3,15,65535,2^{65536}-1$. They also give $|Y|\ge N+1$ by (2), counting the $E_i(v)$ and $v$ itself. The $E_i$ have first move $p$, whereas the right labels used in (2) have first move $o$.

Consequently even the rule “a later answer starting before $t$ must take $t$ to at least $u$” fails for all three intervals $[t,u)=[c,v),[v,d),[w,e)$. This uses no optional repeat choices from the earlier example. It persists with arbitrarily many additional tests as long as the preparation and finite-list property survive. The lower bound is finite for each $k$, so a strategy allowing finitely many exceptions depending on $k$ remains possible.

## 4. Where the first open gap comes from

For this section set
$$
                  o=u_0 < l=u_1 < m=u_2 < n=u_3 .
$$
These are marks, without any assumption about distances between them. At every birth ask for the square at $o,l,m$. This is compatible with the preparation. We can just as well ask for the whole coarse orbit.

**Theorem.** The first two open gaps contain no generated first moves. The third has the following exact description.
$$
 C\cap(m,n)=\{F(l): F(o)=m\}\cap(m,n).
 \tag{3}
$$
In fact every value on the right comes from a birth $P\triangleright Q$ with $\delta P=l$, $P(l)=m$, $Q(o)=l$, by taking its value at $l$, then applying a finite sequence of labels fixing $m$. In this birth $l$ is absent from the range of $P$. Conversely all such values that land in $(m,n)$ are in $C$.

### Low orbit calculations

For every label $A$ we have
$$
\begin{gathered}
 \delta A\in\{o,l\}\cup[m,s],\quad A(o)\in\{o,l\}\cup[m,s],
 \qquad A(l)=l\ \text{or}\ A(l)\ge m,\\
 A(l)=m\ \text{or}\ A(o)=m \quad\Longrightarrow\quad A(m)\ge n .
 \tag{4}
\end{gathered}
$$
Prove these simultaneously by induction on births. The starter and identity satisfy them. Suppose $D=A\triangleright B$. For the first line, $A(\delta B)$ is in the indicated set. If $\delta D=o$, then $A(o)=o$ and $D(o)=A(B(o))$, giving the bound on $D(o)$. When this value is $l$, $A$ fixes $l$ and $B(o)=l$, so $D(l)=A(B(l))\ge m$. When this value is at least $m$, monotonicity suffices. If $\delta D=l$, either $A$ fixes $l$ and $\delta B=l$, or $A(o)=l$ and $\delta B=o$. The test at $l$ in the former case and at $o$ in the latter give $D(l)\ge m$. A later first move fixes $l$.

To check the last implication, first suppose $D(o)=m$. Then $A(o)=o$. Either $A$ fixes $m$ and $B(o)=m$, or $A(l)=m$ and $B(o)=l$. In the first case test at $m$, in the second at $l$. In the second case $D(m)=A(B(l))\ge A(m)\ge n$.

Suppose instead $D(l)=m$. If $A$ fixes $l$, then $D(l)=A(B(l))$ forces $B(l)=m$ and $A(m)=m$. The test at $m$ gives $D(m)\ge n$. If $A$ moves $l$ and fixes $o$, the only possible moved first input for $B$ giving $\delta D\le l$ is $o$. Then $D(o)=A(B(o))\ge m$, impossible since $D(l)=m$ is visible. If $A$ moves $o$, we must have $A(o)=l$, $\delta B=o$, and $A(B(o))=m$. Hence $B(o)=l$, $A(l)=m$, and $D(m)=A(B(l))\ge A(m)\ge n$. This proves (4).

### Removing the first two inputs from a representation

Every $y\in C$ with $y\ge l$ can be written $H(l)$ for a label fixing $o$. Indeed write $y=F(o)$ using (1). If $F=h$ we are done by identity. Otherwise in its birth $F=A\triangleright B$, $A$ fixes $o$ and $B$ moves $o$. Apply the same argument to $B(o)$ and use the product lemma of §1. The induction terminates at $h$.

Likewise every $y\in C$ with $y\ge m$ can be written $H(m)$ for a label fixing $l$. To see this, first note that if $A(o)=l$ then $A(l)$ is of this form whenever visible. For $h$ it is $m$. In any other birth of such an $A$, the left parent fixes $l$ and the right parent sends $o$ to $l$. This proves the assertion by induction.

Now write $y=F(l)$ with $\delta F=l$. In a birth $F=A\triangleright B$ with $A$ fixing $l$ we reduce to the earlier $B(l)$, with $\delta B=l$. Otherwise $A(o)=l$ and $\delta B=o$, so
$$
                     y=A(B(o)).
$$
Write $B(o)=G(l)$ with $G$ fixing $o$, using the first reduction. Request $K=A\triangleright G$ at $l$. Then $K(A(l))=y$ and $\delta K\ge A(l)\ge m$. We just showed that $A(l)$ is an image of $m$ by a label fixing $l$. Compose and use §1. All intermediate values used here are visible by extensivity.

### Proving (3)

For $m<y<n$ write $y=H(m)$ with $\delta H=m$. In its birth $H=A\triangleright B$ there are three possible values of $\delta B$.

* If $\delta B=m$, then $A$ fixes $m$ and $y=A(B(m))$. Reduce to the earlier label $B$, since $m<B(m)<n$. If $B(m)=G(l)$ with $G(o)=m$, an answer to $A,G$ at $o,l$ has the required two values.
* If $\delta B=l$, then $A(l)=m$ and $B(l)\ge m$. Thus $y=A(B(l))\ge A(m)\ge n$, impossible.
* If $\delta B=o$, then $A(o)=m$ and $y=A(B(o))$. By (4) the only possibility is $B(o)=l$, giving $y=A(l)$ as desired.

The reverse inclusion uses invariance. Finally trace any $F(o)=m$ with $F(l)\in(m,n)$ through its birth $F=P\triangleright Q$. We have $P(o)=o$. If $P$ fixes $m$, then $Q(o)=m$ and $F(l)=P(Q(l))$, reducing to the earlier $Q$. Otherwise $P(l)=m$ and $Q(o)=l$, as claimed. The square prescribes $F(o)=m$ and $F(m)\ge n$ but skips input $l$. This proves the description.

One consequence is that if the first infinite gap is the third, there must already be infinitely many different values at **input $l$** among labels sending $o$ to $m$. The primitive interpolations might themselves be finite in number. Their images under the labels fixing $m$ still have to be controlled.

**Finite verification.** The companion script is [`check-DD-two-source.py`](check-DD-two-source.py). For widths $4$ through $8$ I checked all 70 placements $0=o<l<m<n<s$. At each placement I enumerated all subset masks $A,B$ satisfying (4) and every subset mask $D$ with the right first move and squares at $o,l,m$. Of the 900,402 triples, all satisfy (4) for $D$. The two case analyses in the preceding proof were also checked on the 37,088 triples with $\delta D=m$ and $m<D(m)<n$, and the 14,600 with $D(o)=m$ and $m<D(l)<n$. These checks test the local inductions. The reductions using ranks and the large-cardinal preparation are mathematical arguments.

### Testing whether a point can be moved again inside the gap

Assume $J=(m,n)\cap C$ is nonempty and let $z_0=\min J$. Require every birth to test at the right parent's first move as well. This is available, since that point is known already. The following two assertions are equivalent.

1. Some label starting in $J$ has a moved output in $J$.
2. Some label $A$ sends **both members** of one of the three pairs
$$
                          (o,l),\qquad(l,m),\qquad(m,z_0)
$$
into $J$.

Indeed, in assertion 1 take the earliest such label $D=A\triangleright B$. Its value at its own first move lies in $J$, by monotonicity. With $x=\delta B$ we have
$$
                     A(x)=\delta D\in J,\qquad A(B(x))=D(\delta D)\in J.
$$
If $x>m$, extensivity shows that $B$ was an earlier witness. Hence $x=o,l$ or $m$, and $B(x)$ reaches at least the next member of the corresponding pair. This proves assertion 2. Conversely, each pair is the first step of a critical path. For the first use $h$, for the second transport $h$ through itself, and for the third use the representation $z_0=H(m)$ with $\delta H=m$ proved above. Transport the appropriate step through $A$.

If the three tests never succeed, (3) has no further movement after the initial interpolation. Every label fixing $m$ either fixes a given point in $J$ or moves it out of $J$. Thus in this case the primitive interpolation values in $J$ are **exactly** the points of $J$.

There is a caution for using inverse tests to enforce this particularly strong condition. Already with $k=3$ in the prepared diagram we have $a=o,b=l,c=m,d=n$. Reuse the inverse test from §5 of the two-width note on a replay $D=r\triangleright j$. There $r$ is the suffix starting at $b$, $p_*=J_{ab}(b)\in(b,c)$, $j^-(p_*)=b$, and $r(p_*)<v$. The forward test at $a$ and the inverse test at $p_*$ give
$$
            D(a)=c,\qquad D^-(r(p_*))=r(b)=c,
            \qquad c<D(b)<r(p_*)<v.
$$
Here $F^-(t)$ denotes the least input where $F$ reaches or exceeds $t$. Thus $z_0<v$ and $q$ sends both $m,z_0$ into $J$. The test that excluded the optional high interpolations also **forces** movement inside this gap if we retain the prepared $q$. In fact $D(b),v,q(D(b))$ are three distinct generated points there. This is compatible with finiteness.

## 5. A weaker way to keep the source finite

Here is a selection criterion that allows the forced multiplicities of §3. It is useful to distinguish the ancestry of the actual answers from a tree of **projected** masks. Decreasing ranks in the first tree need not decrease in the second.

Take the first $\omega$ points of $C$ strictly below $d$, or all of them if there are fewer. Call this initial segment $T$. Clip the actions to $T$ and renumber it. Write $P_A$ for the resulting mask of $A$ and $1$ for the projected identity. Each $P_A\ne 1$ is a **finite list**, even when $T$ has order type $\omega$. Indeed $\delta A$ then lies in $T$ and its finite crossing orbit must leave $T$. An input still in $T$ already leaves on the next application.

For a proper projected mask $P$, let $r(P)$ be its list length. The projected right challenge seen by $P$ is just $P_B$ clipped at width $r(P)$. There are at most $2^{r(P)}$ such challenges. For any fixed $P$ put
$$
            \rho(P)=\min\{\operatorname{rank}(A):P_A=P\}.
$$

**Criterion.** The prefix through $d$ is finite if all three conditions below hold for the birth history. One may put aside any fixed finite set of exceptional **projected answer masks**. All rules apply to births whose projected answers are proper and outside that set.

1. If $P_A=1$, then $P_D=P_B$.
2. For $P_A=P\ne1$, one fixed $P$ and one fixed right challenge clipped at $r(P)$ give only finitely many possible $P_D$.
3. When $P_A\ne1$, $\rho(P_D)<\rho(P_A)$.

**Proof.** Start a tree at each proper exceptional projection and at the proper starter projection, if present. Follow the edges from $P_A$ to $P_D$ covered by rules 2 and 3. The branching is finite by rule 2 and the finite number of right challenges. There is no infinite path by rule 3. Thus there are finitely many vertices by König's lemma. Every proper projection occurs in the trees by induction on birth, using rule 1 to pass through a projected identity on the left. Every point of $T$ is the first move of one of these projections. Hence $T$ is finite, proving the criterion.

**A simpler sufficient condition.** At each proper $P$, require a single projected answer for each clipped right challenge, across all labels with that projection, and require rule 1. This condition can be imposed just on the ordinary, repeatable part of the schedule, with finitely many exceptional births and the initial preparation set aside. To see that the rank condition then follows, take a representative of $P$ of minimum rank. Replay it against the given right label, testing all $r(P)$ inputs in $T$ where $P$ is visible. Such a replay is available after the finitely many exceptional births, by the repeated selection schedule. Its projected answer is the stipulated one, and its rank is below $\rho(P)$. For this deduction the common answer rule applies to all ordinary replays, including any that happen to have the same output as a preparation mask.

This gives a precise diagnostic for an infinite prefix. Either projected identities on the left give infinitely many distinct discrepant answer masks, or some single projected left and single finite right challenge give infinitely many answer masks, or there are infinitely many distinct answers where the **minimum** rank fails to decrease. In the last case the original left ranks can still decrease on every proper edge. Merely noticing that there are finitely many right challenges per left projection misses this case.

## 6. Which values an infinite prefix needs

A complementary diagnostic does not use ranks. For a birth $D=A\triangleright B$ call a moved value $D(y)\in T$ **explained by its square** if some $x\in T$ satisfies $A(x)=y$ and $A(B(x))=D(y)$. An unexplained value may come from a skipped input or from a failure of an old square at a later input.

**Lemma.** If $T$ is infinite, the unexplained moved values are unbounded in $T$.

Suppose instead they are contained in a finite initial segment $J\subset T$ containing $o$. Let $S$ consist of all iterates of $J$ by $h$ that stay in $T$. This is finite by crossing. For every $x$ with $h(x)\in T$ we have $x\in S$ if and only if $h(x)\in S$. For the reverse direction use injectivity for a positive iterate, and downward closure of $J$ for the zeroth.

The same equivalence holds for every label on every arrow ending in $T$. Induct on birth. Fixed arrows are immediate. For an unexplained moved arrow both endpoints lie in $J$ by extensivity. On an explained arrow use the induction hypothesis three times along
$$
            y=A(x),\qquad x\mapsto B(x),\qquad B(x)\mapsto A(B(x))=D(y).
$$
All points belong to $T$ since the output does. Now every generated first move in $T$ belongs to $S$, by the first-move rule or by the word representation of §1. This contradicts infinitude of $T$.

In particular it suffices to bound the unexplained moved outputs on this initial segment. Counting only interpolation at the original marks would miss both later skipped inputs and old squares that fail at newly generated inputs.

## 7. Decision

The original DD board and its two equations are unchanged. The obstruction in §3 rules out the uniform interval-avoidance strategy for this preparation. It gives no contradiction to a finite selection that allows many entries. The next positive target is to give the same **projected** replies for identical projected challenges as in §5, or to bound the three kinds of exceptions directly. The first $\omega$ points are defined from the completed history, so they cannot simply be inserted into the initial test set. Establishing that control from the embedding construction is the missing step.
