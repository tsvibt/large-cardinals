> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-reserving-a-copy.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Reserving one copied interval under 2-hugeness

26 December 2026

**Partial result.** With 2-hugeness I can select a specific last copy $[w,e)$ with inaccessible endpoints. Except for two explicitly constructed masks, every active mask in the preparation skips that entire interval. From each of the other labels, **follow answers through the left operand until the identity or the cut at the last point**. I can make every answer along all these paths have no moved output there, against arbitrary new right challenges. This concerns even the future inputs of an answer. The main argument uses two widths. It avoids an issue about choosing bounds for partial records.

There is a genuine choice involved. With the same initial chain, the same primary split and the same copied interval, optional alternative answers to one earlier pair can force the generated first moves in the copy to contain **any prescribed countable order type**. These alternatives can satisfy all the forward equations outside a single earlier open interval, and the inverse equations at the original orbit points. One extra inverse test excludes the whole example. I do not show that arbitrary such growth is forced on a selector using that test.

The two exceptional labels can still carry an infinite earlier set into the copy, so this does not prove $H(2)\Rightarrow\mathrm{DD}$.

## 1. Setting

A mask on a well-order with marker $s$ enumerates a strictly increasing list of visible positions and takes the value $s$ thereafter, including at $s$. Write $d(A)$ for its first move, default $s$, and $AB$ for $A$ after $B$. An answer $D=A\triangleright B$ obeys
$$
             d(D)=A(d(B)),\qquad DA(x)=AB(x).
$$
DD asks, for each finite $k$, for a finite board answering every ordered pair at all inputs, with a starter $h$ satisfying $h(0)>0$ and $h^k(0)<s$. At width two an example for one pass is all four masks $(),(0),(1),(0,1)$. A cut fixes an initial segment and saturates thereafter. For the only non-cut $(1)$, its answers to the empty mask and itself can both be $(0)$, and its answers to the other two masks can both be the identity.

I work over ZFC, using the $H(2)$ convention of the project's [selection argument](DD-selection.md). I use the following parts of that argument.

* An actual finite composition of the huge ultrapower actions, clipped at $s$, is an admissible seed if it crosses, meaning that a finite iterate sends its first move to $s$. All factors must have the common small-sequence closure used in the selection. A proper crossing action fixes no visible point at or above its first move.
* We can ask for answers on finite lists and retain observed values. A label is available on either side. If $A(u)<s$, an additional request gives
$$
              D^-(A(u))=A(B^-(u)),\qquad
              F^-(u)=\min\{x:F(x)\ge u\}.                         \tag{1}
$$
We may inspect cuts first, then ask for the forward and inverse tests we need. They hold in every later completion of the selected records.
* At countably many subsequent stages repeat all existing pairs with earlier first moves included in the tests. In the end one has answers on every finite list, with a rank decrease from each proper left label. Write $C$ for the visible first moves. Then $A(C)\subseteq C\cup\{s\}$ by the first-move law.

We can prepare a finite diagram of actual seeds before the general procedure, provided we verify each named square on its specified tests. The diagram need only involve earlier labels as parents. To retain strict ranks, assign each prepared seed a bound above its ordinary answer ranks and above the assigned bounds of its prepared children, working backwards. The same works for a countable batch at one level of a finite preparation by taking a supremum and adding one. This is a construction of the finite-list family. It does not assert that an arbitrary seed is the particular image record produced by the canonical embedding lift.

For the closest classical argument compare [Laver, Theorem 10](https://arxiv.org/pdf/math/9204204#page=11). Its reduction from arbitrary critical points to left-associated applications uses the algebra of actual embeddings. DD does not assume that application distributes over itself. Here the only added tests in the upper-bound proof concern the existing increasing maps.

## 2. A gap protected by one inverse test

Work in the ambient ordinal order. Let $I=[l,u)$, with $u<s$, and assume that $A$ misses $I$ completely. Put
$$
                  t=A^-(l)=A^-(u).
$$
For a proper right challenge $B$ there are two cases.

* If $d(B)\ge t$, then $d(D)\ge u$. Thus the answer has no moved output in $I$, though it fixes $I$.
* Suppose $d(B)<t$, put $x=B^-(t)$, and suppose that for some $p<t$ we have $B^-(p)=x$. Request (1) at $p$ and the square at $x$.

In the second case $x\le p<t$ by extensivity. The two observations say
$$
         D^-(A(p))=A(x),\qquad D(A(x))=A(B(x))\ge u.
$$
All inputs below $A(x)$ therefore go below $A(p)<l$, and all inputs at or above it go to at least $u$. We have proved the exact formula
$$
        \boxed{D^-(l)=D^-(u)=A(B^-(t)).}                         \tag{2}
$$
This argument also works when $A(t)$ is the marker. There is no inverse request at that marker. The identity challenge uses the identity answer.

**Where regularity enters.** If $t$ is an infinite regular cardinal the required $p$ always exists for a crossing $B$ starting below $t$. Some finite iterate from $d(B)$ first reaches or passes $t$, so $x<t$. The fewer than $t$ values $B(y)$ for $y<x$ are bounded strictly below $t$. Take $p=\sup_{y<x}(B(y)+1)$, using $0$ for the empty supremum. For a partial record, a realization of the record gives a candidate bound, but we must ensure an **admitted extension** records one.

### Ensuring that the bound is available

This last detail matters when $t$ exceeds the test budget. For an **actual right seed** simply use its real cut. For an arbitrary admitted right record, use the following observation if $t$ is regular and $x<t$. If the record can request a value at $x-1$ and $x$ is a successor, that suffices. If $x$ is limit of cofinality at most the budget, request a cofinal list of inputs below $x$ and bound their outputs. For larger cofinality a further argument is required. The selection game does not promise an admitted extension with every bound seen in some realization.

## 3. A permanent restriction on a whole class of answers

Here is a way around the partial-record issue for a terminal interval. Suppose $f<w<e$ are inaccessible and a huge embedding or finite composition $i$ fixes every ordinal below $f$ and takes $f$ to $e$. Assume the common test budget $\mu$ of the selection is below $f$, and that each target is closed through $\mu$. Use two widths $f+1$ and $e+1$. All the positions mentioned in this section are ambient ordinals.

A **small label** lives in the selection at width $f+1$. Its public action at width $e+1$ is denoted by $A^+$. The identity becomes the identity. For a label whose first move is below $f$, replace a last visible value $f$, if present, by $e$, keep all smaller entries, and change the marker to $e+1$. This describes the entire list in this case. Indeed a proper crossing mask at $f+1$ has length $r\le f$. Thus $r$ is fixed by $i$ if $r<f$. There is one exception to check.

**The length-$f$ exception.** A proper crossing mask of length $f$ at $f+1$ is necessarily the cut at $f$. If its first move were strictly below $f$, crossing would require an input below $f$ with output at least $f$, impossible for a strictly increasing visible list of limit length $f$. The image of this cut under $i$ is the cut at $e$. We use that image, which fixes the intervening positions. This exception needs separate treatment as a left operand.

Call a label **active** if its first move is below the last visible point. At the small width those are precisely the labels other than the identity and the cut at $f$. At the large width replace $f$ by $e$ in this definition. Both terminal labels act as the identity on positions strictly below the last one. In particular they never generate a new first move in $[w,e)$ by acting on an old first move.

**Two-width lemma.** One can run the selection with small labels and arbitrary ordinary labels at width $e+1$ together. Every answer with an active small left operand can be selected small, including against ordinary right operands. Consequently the restriction persists along every subsequent edge from an active small left operand. Terminal outcomes can be treated as ordinary labels when they are used on the left. In these statements we impose the requirement on the future choices after any specified finite preparation.

**Proof.** I use the two facts about the classes $W_s^\mu$ from §§3–4 of the selection argument. Any admitted record has an admitted projection to every shorter width. Applying the pointwise images of a huge embedding to the observations of an admitted record gives an admitted record at the image width with the image basic data. For the latter, apply elementarity to the record in the target, keep the pointwise images and reduce the sort internally, then use agreement of the two small-record calculations. Iterate the image argument through the factors of $i$. For clarity, $W_s^\mu$ is the class of admitted records of budget $\mu$ at width $s$ from the selection argument, §§2–3. A record specifies its list length, first move, entire finite crossing orbit, and at most $\mu$ observations of values and inverse cutoffs. Admission gives extensions for the next batch of observations without increasing rank, and lower-rank answers against admitted records at the left length. These facts concern individual records. The proof will not identify a pointwise image of an entire strategy with a strategy in the ground universe.

Keep active small records in their **native** width $f+1$, with native rank bounds and native extensions. A small label is never committed to an independently evolving large record.

1. **Ordinary left, active small right.** For input observations below the small list length the public values are precisely the $i$-images of the native observations, since all input indices are fixed. On the rest of the public order saturation follows from the unchanged length. The image fact therefore gives an admitted large right record carrying all the required public values and the exact public first move at this stage. Project to the ordinary left length and use the usual answer rule at the large width. This produces an ordinary answer. Only the requested observations of the right record are needed. Discard this temporary large record. On later requests the small record still supplies the public answers to every previously asked value query.
2. **Active small left, arbitrary right.** Let $r<f$ be the length of the small left mask $A$. Project the right record to $r$. For an ordinary right label do this from the large width. For an active small right label use its native record. Either way this gives the same clipped public observations, since $r<f$. Choose a native answer in the small selection. Write $p$ for the increasing map on $[0,f+1]$ that fixes ordinals below $f$ and takes $f,f+1$ to $e,e+1$. For every small answer $D$, including either terminal outcome, we have $D^+(p(y))=p(D(y))$. At each tested $x<r$ the lifted square follows by applying $p$ to the native square. At $x\ge r$ both sides saturate. The first-move calculation is the same, since the left mask cannot see beyond $r$. If the answer is terminal use the public identity or the cut at $e$, as appropriate.
3. **Terminal labels and ranks.** The cut at $e$ arising this way has an admitted large record by the image fact. Its basic data already force its entire action. Use the large selection for it on the left. A cut on the right is handled as an ordinary challenge. For ordinary pairs use the large selection. Put ordinary ranks first, then active small ranks in a separate ordinal sum, with identity at zero. Edges from an active small label to an active small answer strictly lower native rank. An edge to a terminal label also lowers rank, since the cut at $e$ was placed on the ordinary side. Ordinary proper left labels produce ordinary children with decreasing ranks. Raise the finitely many levels of preparation above the ordinary run as needed, as in §1. Only the active portion of a left path needs the small-width restriction. The cut at $e$ can transmit a right first move below $e$ unchanged. No claim is made that all its replies to ordinary challenges have small range.

At each step gather the value arguments, evaluate the right operands, and request the needed left values before taking projections. Every operation uses only the same small budget in its own width. The completion requests of §5 of the selection argument can be performed privately in each native width. Alternatively, for just the restricted order, query the values on all earlier first moves at later stages. No query for a cut strictly between $f$ and $e$ on a temporarily lifted right record is needed. Inverse queries at native arguments below $f$ do transfer, as does the inverse at $f$ to the public inverse at $e$. This proves the lemma for forward finite-list selection.

In particular the active small labels have no visible outputs in $[f,e)$ at **any** input. This is stronger than bounding their first moves. An actual ordinary label at the large width could hit that interval at untested inputs even if every query so far missed it.

## 4. Arranging a copied interval with this restriction

Fix $k\ge3$. Use the last five points $a,b,c,d,e$ of a starter orbit of $k+1$ visible passes, so $d$ is the desired $k$th pass. Choose the following finer chain of ordinary huge edges, with any required earlier edges preceding $a$,
$$
             a<b<c<v<d<f<w<e.
$$
The small width will stop just beyond $f$. All the chain vertices are inaccessible. The lifting map $i$ of §3 uses $f\to w\to e$, with the $f$ edge applied first.

We can also require that $v$ have unboundedly many ordinary huge targets below $d$. Here are details of the extra choice. Write $\kappa_0,\kappa_1,\kappa_2$ for the first three critical-sequence points of the 2-huge embedding. As in the chain argument, inclusion and the restricted embedding are elementary maps from $V_{\kappa_1}$ to $V_{\kappa_2}$. The projected huge measure from $\kappa_0$ to $\kappa_1$ belongs to $V_{\kappa_2}$. For each $\xi<\kappa_1$, reflect the existence of a huge target of $\kappa_0$ above $\xi$ by inclusion. Thus the first edge itself has unboundedly many such intermediate targets. For the inductive chain construction require this property at every edge. Transfer the shorter chain by the restricted embedding, prepend the first edge and reflect back by inclusion. All the assertions for an edge whose target lies inside the rank are absolute here, since the measures and the sets testing their axioms lie inside it. This gives each prescribed finite length. In particular it supplies the additional targets used in §5.

Use $J_{xy}$ for the indicated huge action taking $x$ to $y$. Each fixes ordinals below $x$ and every inaccessible above $y$, by the representative-count and continuity argument in the selection note. For the small preparation put
$$
 L_a=J_{ab},\quad L_b=J_{bc},\quad
 L_c=J_{vd}J_{cv},\quad L_d=J_{df}.
$$
Use the ordinary single edges for earlier indices. The starter is the product of all these factors in increasing index order, with the rightmost acting first. Its suffixes are the shifted starters on the coarse orbit ending in $f$. Lift them by §3, changing that last visible point to $e$. Denote the suffixes starting at $a,b$ by
$$
          j=(L_aL_bL_cL_d)^+,\qquad r=(L_bL_cL_d)^+ .
$$
Each successive suffix answers the starter against the preceding suffix on the coarse orbit. This assertion follows from the single-step shift there. It is not an equality of those compositions on all ordinals.

Use the following two more active small labels, with the plus sign again applied after clipping,
$$
          g=(L_bL_a J_{cv} L_bL_cL_d)^+,
          \qquad q=(J_{cv}J_{vd}L_d)^+.
$$
Their displayed values are
$$
   g(a)=c,\quad g(b)=v,\quad g(c)=d,\quad g(d)=e,
   \qquad q:c\to v\to d\to e.
$$
Here $q$ fixes everything below $c$. Thus $g$ answers $r,j$ and $q$ answers $g,j$ on the coarse orbit. For example $g(r(b))=g(c)=d=r(j(b))$ and $q(g(b))=q(v)=d=g(j(b))$. Each small seed crosses, since its first move has a displayed orbit reaching the native maximum and then the marker.

Now use two **ordinary** seeds at the large width. On the seven marks $a,b,c,v,d,w,e$, let $U$ shift all marks one place and $V$ shift starting at $v$. Realize them by the same suffix construction, using $J_{fw}J_{df}$ as the edge from $d$ to $w$. Their powers
$$
                     R=U^3,\qquad M=V^2
$$
are powers under composition. In particular
$$
  R(a)=v,\quad R(b)=d,\quad R(c)=w,\quad R(v)=e,
  \qquad M(v)=w,\quad M(d)=e,\quad d(M)=v .
$$
These give $R=q\triangleright g$ and $M=R\triangleright g$ on the required path tests. In fact both squares hold on the coarse orbit. For the first use inputs $a,b,c$ to get respectively $v,d,e$. For the second use $a,b$ to get $w,e$. Higher inputs after the last common value $e$ saturate, and lower fixed prefixes agree. Earlier orbit points are fixed as required.

So the preparation uses the starter as its only generating seed, with particular finite-test answers chosen as actual admissible actions. We choose the exceptional edge $q\triangleright g=R$ **before** imposing the permanent small-answer rule. Replays of that pair can thereafter be small. The exceptional edge could not itself obey that rule.

The interval
$$
                             I=[w,e)
$$
is the last copy in [the order argument, §2](DD-generated-order.md). Indeed $M$ fixes $c$ and transports $q$'s path $c\to v\to d$ to $c\to w\to e$. The two exceptional labels have exactly these preimages,
$$
            R^{-1}I=[c,v),\qquad M^{-1}I=[v,d).                 \tag{3}
$$
All other proper labels of the preparation are active small labels. By §3 every later response descended through active small left labels is protected, independently of its right arguments. In particular no such left label can take an old first move into $I$. The later active large labels must be accounted for separately. Their sources include $R,M$ and possible responses after passing through the terminal cut.

Equation (3) gives a limitation on any stronger protection in this diagram. On the final invariant order $C$, the two intervals on the right cover $[c,d)$. Hence if $I\cap C$ is finite, so is $[c,d)\cap C$. The starter carries every earlier gap into its successor, so the prefix through $d$ is finite and the finite-list answers there give $\mathrm{DD}(k)$. Equivalently, an infinite earlier gap will already defeat the reservation using the two original exceptional labels alone. There is no need to wait for their descendants.

## 5. Why the permanent restriction alone does not finish

Here the unbounded-target part of §4 is useful. Choose any countable ordinal $\gamma$. In the same chain choose a strictly increasing sequence of targets $z_\xi$ of $v$, for $\xi<\gamma$, all in $(v,d)$. This is possible by regularity of $d$. For each such $z$ take
$$
              Z_z=J_{vz}J_{cv},\qquad
              g_z=(L_bL_a Z_z L_b L_c L_d)^+.
$$
These are active small seeds. They fix everything below $a$ and have
$$
           g_z(a)=c,\quad g_z(b)=z,\quad g_z(c)=d,\quad g_z(d)=e.
$$
They all answer the **same** pair $r,j$ on the coarse orbit. In fact
$$
                  g_z r(x)=r j(x)\qquad (x\notin(b,c)).          \tag{4}
$$
For $x<b$ we have $r(x)=x$ and both sides are $L_bL_a(x)$, since $L_a(x)<c$. At $b$ both equal $d$, at $c$ both equal $e$, and above $c$ both saturate. The first move of each $g_z$ is $a=r(a)$.

The inverse equations (1) at the coarse orbit points with visible $r$-image hold too. At $a,b,c,d$ the common inverse values are respectively $a,a,c,d$, since $j^-(a)=a$, $j^-(b)=a$, $j^-(c)=b$, $j^-(d)=c$. For the third equality $j(x)<c$ for $x<b$, and for the fourth $j(x)<d$ for $x<c$. The corresponding hits are absent at $a$ and present at the other three. Below $a$ the relevant actions fix everything.

Allow these alternatives as an optional countable batch of repeat answers when only the coarse orbit is being tested. Keep the original $g$ and exactly the same $q,R,M,w$ as before. Finish with the mixed selection of §3. Then for every $\xi<\gamma$,
$$
      z_\xi=g_{z_\xi}(d(r))\in C,\qquad
      M(z_\xi)\in C\cap(w,e).
$$
The first inclusion uses a later answer to $g_{z_\xi},r$, and the second uses invariance under $M$. The last values are strictly increasing in $\xi$. Thus the protected class can coexist with arbitrary countable order types inside the copy. This construction does not insert arbitrary first moves by fiat. The extra $g_z$ all start at the same old point $a$.

This is an obstruction to an automatic bound on all runs. It does **not** refute a strategy that limits repetitions or uses additional tests. In particular it does not assert that these alternatives still work after the selector has asked for every earlier first move in $(b,c)$.

### A specific way to stop this entire batch

Already on the pair $r,j$ take
$$
                           p=L_a(b).
$$
Then $b<p<c$. The first inequality follows from the critical sequence of the ordinary huge embedding $L_a$ and the second from its fixing $c$. We have $j^-(p)=b$ since $j(x)=L_a(x)<p$ for $x<b$, and $j(b)=c$. Also $r(p)=L_b(p)<v$, since $L_b$ fixes the inaccessible $v$. Thus a single inverse test forces
$$
                  D^-(r(p))=r(j^-(p))=c,
                  \qquad D(b)<r(p)<v.                            \tag{5}
$$
This excludes every $g_z$ above. The very first $g$ also has $g(b)=v$, so this test must be used **after** the chosen preparation if that preparation is to be retained. It is compatible with all later replays by asking for the native inverse observation below $f$ in §3. No arbitrary-right boundedness assumption from §2 is needed for this particular pair of seeds.

More generally $r$ skips $[v,d)$ with cutoff $c$. The test (5) is the concrete instance of (2) for that earlier gap. Replays cannot now introduce intermediate points by that route. There is no assertion that the values below $r(p)$ are finite in number.

## 6. Remaining problem and project decision

The progress is a permanent restriction on an entire part of the response procedure, plus a test that removes an explicit source of arbitrarily large order in the reserved copy. The construction uses genuine embedding images to combine two widths and only forward equations on the final generated positions. It leaves the finite question unchanged.

As an [elementary check](check-DD-reserving-a-copy.py) of the algebra in §3, I enumerated the finite analogues with $2\le f\le 5$, $e=f+2$. For every small left list of length strictly below $f$, every large right mask and every small answer to the clipped challenge, I tested the lifted square and its first move. All 21,056 cases passed. This tests the calculation with $p$ only. The membership, rank and embedding arguments are mathematical proofs, without formal verification.

The unresolved step is to keep the **source** of (3) finite while continuing the two exceptional labels' response trees, or to choose a different preparation that accomplishes the same thing. Even the small class can generate points in that source. Protecting the final interval only against direct outputs of the small class cannot solve this, by §5. Counting generated labels or applying rank descent to the left operand alone also gives no such bound.

**Continue** with the simultaneous protection of the two earlier intervals in (3). A stronger rule requiring full left distributivity would import the classical comparison problem. Neither a uniform proof from $H(2)$ nor a separation from LT follows from this note.
