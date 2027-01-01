> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-late-prefix.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Delayed deletion with a change of left generators

Research note · 25 December 2026

**Result.** A new answer can take the full left-hand role after the first output, sometimes much later. There is a finite construction in which one can replace an original left generator and keep the entire computation below a chosen cutoff. It suffices to preserve the clipped action on the finitely many positions already retained there.

For the shifts from one measurable, write $u_i=h^i(u_0)$, keep the marker just above $u_k$, and take $a=R_m^r$, $b=R_j^t$ with $j<m$ and positive exponents. Put $l=r+t$. The new sufficient condition for a full left-hand answer is
$$
                         k<m+2l.
$$
This holds simultaneously for all such pairs on one finite board. At and beyond equality, even an adaptive procedure that keeps changing the original answer can be defeated by one later, freely chosen test once it has revealed the value at $u_m$. This failure uses ordinal addition. The obstruction uses freely chosen test positions. Even after restricting all tests to first moves, §7 gives shift words requiring arbitrarily many separate changes in this method. The smaller set of positions actually generated on the board is still a possible way forward.

**The weaker upper bound for DD remains open.** The positive result supplies a larger specified left monoid that works against every member of the right monoid. DD requires the same family in both roles.

## 1. Setup and the result to be used

Use $[o,s]$ with marker $s$. A mask is strictly increasing up to saturation and stays at $s$ thereafter. It fixes $s$ and is extensive. Write $d(f)$ for the first moved input, defaulting to $s$, and $\ell(f)$ for the first input sent to $s$. A nonidentity crosses if some finite power takes its first move to $s$. Such a mask moves every visible point at and above its first move. A fixed point there would bound the orbit.

We write $ab=a\circ b$. An answer to $(a,b)$ on $T$ satisfies
$$
                   d(c)=a(d(b)),\qquad c(a(x))=ab(x)\quad(x\in T). \tag{1}
$$
DD asks, for each $k$, for a finite order with a family answering all its pairs on the entire order, including a starter with $d(h)=o$ and $h^k(o)<s$.

Assume a set $\mathcal F$ of crossing masks and the identity, with answers in $\mathcal F$ on every finite test for every pair. We may take the composition monoid. To transport a right product, test the first factor on the images under the second and multiply the answers. To transport by a left product, transport by the rightmost factor first, then use its images of the test as the next test. This extends the law to words, with $d(fg)=\min(d(f),d(g))$. A product dominates a factor with its own first move and hence crosses.

The source for the application is [DD-probe-threshold.md, §2](DD-probe-threshold.md). The previous sufficient condition is in [DD-left-promotion.md, §5](DD-left-promotion.md). Sections 2–4 here are elementary arguments about masks.

**Theorem 1.** Fix finitely many old generators, finitely many seed positions and finitely many pairs $(a_i,b_i)$ of old words. For each pair give a provisional map $P_i\in\mathcal F$ and a cutoff $\tau_i\in[o,s]$. Suppose for every finite $T\subseteq[o,\tau_i)$ there is a single $c_i\in\mathcal F$ satisfying the following.

* It answers the pair on $T\cup[\tau_i,s]$.
* It agrees with $P_i$ after clipping at $\tau_i$ on $T$, meaning
$$
       \min(c_i(x),\tau_i)=\min(P_i(x),\tau_i)\qquad(x\in T). \tag{2}
$$

Then there is a finite $Y$ containing the endpoints, seeds and old critical orbits, invariant under the old generators and the resulting $c_i$. Each $c_i$ answers its pair everywhere on $Y$. On this same board there are finite monoids
$$
     L=\langle\text{old generators},c_i\rangle\!\upharpoonright Y
       \ \subseteq\ R
$$
such that every pair in $L\times R$ has an answer in $R$. One can include all delays on the right. In particular, every chosen $c_i$ can be used on the left against every subsequent right answer, with no bound on the number of uses.

The provisional map need not itself answer the pair. The hypothesis on the upper interval will be automatic in the main positive examples, using only a finite number of tests. First moves of the actual answers and their crossing bounds can always be fixed in advance by adding the critical orbits of the $b_i$ below each cutoff to $T$. Values at the other orbit inputs are already required. Thus the orbit is the $a_i$-image of that of $b_i$, stopped at the marker. The identity case uses a list consisting of the marker.

## 2. Choosing the answer separately in each gap

This is the part that allows decisions on early positions to stand when the maps change higher up. For this section let $T$ be a finite set of positions including the endpoints and invariant under the specified left generators, which for now are fixed original maps. **The provisional right maps can send positions outside $T$.** They take values in the whole ordinal interval.

Say a right map $B$ on $T$ has the following property. For every $x<B(x)<s$, writing $x'$ for the next point of $T$ after $x$, some $f\in\mathcal F$ has
$$
                     f(x)=B(x),\qquad f(x')\le B(x'). \tag{3}
$$
Original maps have this property. All right maps in the construction are increasing strictly until saturation, with a fixed prefix followed only by strict moves. We also keep their critical orbits inside $T$.

Given an original left generator $u$ and such a $B$, construct the right answer $C$ on $T$. Put $p=u(d(B))$. Fix the prefix below $p$. If $p=s$, this makes $C$ the identity. Otherwise start with saturation from $p$ on, replacing portions as follows.

For each $x$ with $x<z=B(x)$ and $w=u(z)<s$, put
$$
                   y=u(x),\qquad y'=u(x').
$$
Thus $y<y'$, and $y<w$. Choose a map $g\in\mathcal F$ by the rule
$$
        g(y)=w,\qquad g(y')=\min\{v(y'):v\in\mathcal F,\ v(y)=w\}. \tag{4}
$$
Fix a tie choice once for each triple $(y,w,y')$, independently of $B,u,T$. Use $g$ on $T\cap[y,y')$.

To see why this works, take $f$ from (3). An original answer to $(u,f)$ at $x,x'$ witnesses both that the minimum exists and that
$$
                         g(y')\le u(B(x')). \tag{5}
$$
Since the next required value is $u(B(x'))$, the chosen piece fits under it. If this value is the marker, any saturation within the current piece is harmless. Otherwise strict increase holds through the join. The pieces are consecutive until the prescribed values saturate. Every chosen $g$ moves $y$ and therefore moves all later visible inputs in its piece. The first move is exactly $p$, even if its first output saturates. This proves (1) on $T$, including the fixed prefix and the saturated tail.

The same $g$ witnesses (3) inside its piece. At the last input of the piece use (5), since $y'$ is in $T$. This proves (3) for $C$. Its critical orbit is the clipped $u$-image of that of $B$ by (1), and so remains in $T$. The argument allows $x'>z$ while $z$ is still missing from $T$.

The key choice is to minimize the value at the **next endpoint**, using only a prescribed value at the lower endpoint. We never need to know the following required output to make that choice.

## 3. Finite extraction and stability

### 3.1. How many maps to compute

Fix a finite ordered list of left generators which also serve as right roots. Take a common finite bound $n\ge1$ on the numbers of visible critical-orbit entries of each generator, including all its possible replacements. If there are $m$ generators, put $N=mn$. Under these generators a strictly increasing path has length at most $N$. Indeed, after a given generator has acted strictly $n$ times, extensivity of the intervening operations and monotonicity force saturation.

From each root compute a tree using §2 for every word of left generators of length at most $nN$. Include even words that will prove unnecessary. Denote the number of nodes by $M$. It is independent of $T$ and of the choices of replacement labels. Each right node has a critical orbit of at most $n$ visible entries.

### 3.2. Why the lower part of the tree is stable

Consider two computations with the same tree on $T$ and $\widetilde T$. Suppose the sets agree below $\rho$ and the corresponding left generators have the same clipped values at $\rho$ on those common inputs. Assume each set is invariant under its own left generators and contains their first moves.

**Stability lemma.** Assume that all node outputs strictly below $\rho$ in the first computation belong to $T$. Then the entire trees have identical values clipped at $\rho$ on common inputs below $\rho$.

Induct down the tree. The assertion holds for roots. The first move below $\rho$, if there is one, is determined by clipped values, and the same holds for the transformed first move. This handles fixed prefixes. For a piece producing any value below $\rho$, its lower output $w$ is below $\rho$. Therefore $x<z=B(x)\le w<\rho$, so the other computation has the same $x,z$ by induction. The retention assumption gives $z\in T$, which implies that $u(z)=w$ is unchanged. It also gives $x'\le z$, so the successor is the same on both sides, as are $y$ and $y'\le w$. Rule (4) chooses the same piece. Conversely, any low piece in the second computation comes from the same low $B(x)$ in the first by induction, so the same argument applies. This proves the lemma.

There is a useful endpoint version. If the generators are unchanged as functions and all node outputs **strictly below** $\rho$ were retained in the first computation, then outputs **equal to** $\rho$ at inputs below $\rho$ are also preserved. For $w<\rho$ the whole piece is the same. If $w=\rho$, the only point of that piece with output $\rho$ is its lower endpoint $y$, since the mask is strictly increasing up to saturation. The parent value $z$ is at most $\rho$, hence unchanged by induction including equality, and the unchanged $u$ gives the same $w,y$. The successor $x'$ could have changed in this case, but the value at $y$ is prescribed regardless. Here we use $\rho<s$.

### 3.3. Reaching closure on a finite set

Start with the seeds, endpoints and generator first moves, closing under all left generators. This closure is finite by the path bound. Compute the trees. If any node output lies outside $T$, take the **least** missing output $\rho$, add it and close again under the left generators. Recompute the trees on the enlarged $T$.

By extensivity no point below $\rho$ is added. The retention hypothesis in §3.2 holds by minimality. The endpoint version shows that the edge giving rise to $\rho$ still gives that same value. All previously retained outputs below it are unchanged, and the next missing output is strictly larger. Images used in closing under the fixed generators stay unchanged everywhere.

Consequently every current position is reachable from the initial seeds, endpoints and first moves by the **current** node maps. A path inside $T$ can use any node strictly at most $n$ times, by comparison with its retained critical orbit, even if some other outputs of that node are outside $T$. Delete stationary steps. Each path now has length at most $nM$, so for $b$ starting positions the current size is bounded by
$$
                          b\sum_{v=0}^{nM} M^v. \tag{6}
$$
Since each step adds a position, the procedure terminates. Write $Y$ for the result.

### 3.4. Replacing a generator

Suppose a computation is closed on $Y$ and we replace one or more generators by original maps agreeing after clipping at $\rho$ on $Y\cap[o,\rho)$. Keep the same tree shape. Start the new computation with the old seeds, endpoints, the new first moves and **all** of $Y\cap[o,\rho)$. We require that new first moves below $\rho$ be present there. For Theorem 1 we simply include all possible first moves as seeds at the outset.

Close under the new generators. No new point below $\rho$ can appear, by clipped agreement and extensivity. Now compare to the original closed tree using §3.2. The new tree has no missing output below $\rho$. This continues to hold through §3.3, always comparing to the original closed tree. Hence the new closed set $\widetilde Y$ satisfies
$$
             \widetilde Y\cap[o,\rho)=Y\cap[o,\rho). \tag{7}
$$

Begin with the provisional maps and replace them in order of increasing $\tau_i$. At each step apply the hypothesis of Theorem 1 to the current finite lower set, adding the orbit tests from §1. The answer works on the new board by (7) and the upper interval requirement. All preceding answers still work because their respective lower sets are unchanged and their entire upper intervals were covered. This proves the simultaneous replacement assertion.

### 3.5. From the bounded trees to arbitrary right use

Pad each critical orbit with markers to the root length. Keep only branches along which each edge changes the list. Each coordinate can increase at most $N$ times. Thus no retained branch needs more than the allocated $nN$ edges.

If an outgoing edge by $u$ fixes the list of a nonidentity $B$, then $u$ fixes the last visible orbit entry, where $B$ already saturates. Hence it fixes all earlier points as well. It follows that $Bu=B$ and $uB$ answers $(u,B)$ with the correct first move. The identity right operand always has the identity answer. This covers all omitted edges.

Generate $R$ by the retained nodes, products and delays $D_y B$ which fix inputs below $y$ and use $B$ thereafter. An answer $C$ to $(u,B)$ gives the answer $D_{u(y)}C$ to $(u,D_yB)$ by direct substitution. Products are handled as in §1. Every left generator therefore answers against all of $R$, and successive transports give the same for any word of left generators. This proves Theorem 1.

## 4. Where to make the change

The previous result chose a label at $\sigma=F(d(b))$, where $F=ab$. It is included here. Take the provisional map to be the cut at $a(d(b))$, fixing the prefix and sending everything else to the marker. This cut is in the source by taking a power of any answer. Testing at $d(b)$ makes the actual first output $\sigma$, so the clipped maps agree there and below. A test at $\ell(F)$ covers the saturated tail by monotonicity. Thus only the interval $[\sigma,\ell(F))$ needs simultaneous coverage besides finite tests.

Here is a different choice, which can go further. From now on put
$$
                 p=d(a),\qquad F=ab.
$$
In particular $p$ is the first input where $a$ moves. It need not be the first move of the answer.

**Corollary 2.** Choose $\mu$ such that either $\mu\le p$, or there is $v<p$ in the interval with $F(v)+1\ge\mu$. Suppose the source can answer $(a,b)$ on $[\mu,\ell(F))$ together with any finite list. Then Theorem 1 applies with $P=F$ and $\tau=\mu$. In particular it applies when the interval is finite or empty.

Indeed $a$ fixes all $x<p$, so the requested tests there give $c(x)=F(x)$. In the second case also test $v$, so that $c(v)=F(v)$. If this is visible then $c(p)\ge F(v)+1$ and $F(p)\ge F(v)+1$. Otherwise both have saturated. This proves clipped agreement also at the queried inputs between $p$ and $\mu$. The single additional test at $\ell(F)$ handles the rest. Reversed intervals are empty.

One consequence is that there is no need for the first output of the answer to be close to the last test. If $F$ is continuous from below at $p$ and $\ell(F)<F(p)$, one may use $\mu=\ell(F)$, even when $\sigma$ occurs far earlier.

## 5. Application to the shifts from one measurable

Use the family of §2 of the earlier note on one measurable. We recall the facts needed to make the calculation precise. At each successive internal normal ultrapower let $R_i$ be the next shift on ordinals, with $R_0=h$. The critical orbit of $h$ is $(u_i)$. The actions fix ordinals below $u_i$ and satisfy
$$
                 R_i(u_v)=u_{v+1}\quad(v\ge i).
$$
The identities follow by transferring the definition of the internal ultrapower at each step. All the finitely many shifts in use preserve the same hierarchy from that note, since the iterated models retain the original $\kappa$-sequence closure and each shift fixes $\kappa$. They restrict to labels with the required domain and target. One may begin with a longer orbit whenever needed for calculations before clipping.

We use two properties of the ordinal actions.

* $R_i$ is continuous at $u_v$ for $v>i$. Within the model where this is the normal ultrapower with critical point $u_i$, the first image $u_{i+1}$ has cofinality greater than $u_i$ by ultrapower closure and regularity in the target. At every such cofinality all representing functions are bounded, giving continuity and preservation of cofinality. Iterate this argument there. The resulting cofinality of the specified image sets in their endpoints is absolute.
* The $u_i$ are additively indecomposable limit ordinals. The maps respect ordinal addition before clipping. These assertions use elementarity and absoluteness of ordinal addition. When working with clipped composites, any calculation with a visible final value also has visible intermediate values by extensivity. In expressions involving small offsets use the underlying actions on all ordinals below the domain height, including below the board's origin.

Use the earlier finite-test construction with the marker lowered to
$$
                             s=u_k+1.
$$
This is legitimate because the actions are extensive, so clipping commutes with composition and clips first moves. It keeps exactly $k$ starter passes visible. All the following inequalities on orbit indices are for this marker.

Take
$$
     a=R_m^r,\quad b=R_j^t,\quad 0\le j<m\le k,\quad r,t\ge1,\quad l=r+t.
$$
Here $p=u_m$. At every $u_v$ with $v\ge m$, the unclipped $F$ sends $u_v$ to $u_{v+l}$. Also $F$ is continuous from below at $p$. Each of the $t$ applications of $R_j$ encounters an orbit index strictly above $j$, and the subsequent $r$ applications of $R_m$ encounter indices strictly above $m$.

**Theorem 3.** On one finite board retaining the starter, all the displayed pairs with
$$
                          \boxed{k<m+2l} \tag{8}
$$
can have their answers adjoined as left generators working against the entire right monoid. One may also retain all the original shifts and any additional finite set of original labels as left generators.

If $k<m+l$, then $F(p)=s$ after clipping and $\ell(F)\le p$. Take $\mu=p$. Otherwise $F(u_{k-l})=u_k$. Strict increase up to the marker gives
$$
     \ell(F)=u_{k-l}+1,\qquad F(p)=u_{m+l}.
$$
By (8) the former is strictly below the latter. Apply Corollary 2 using continuity. Only finitely many pairs need to be considered, since the powers of each crossing shift stabilize at the cut. This proves the assertion. As in the earlier note, for any specified finite pattern of equations and orbit inequalities the resulting finite existence statement is absolute back to the ground universe.

### 5.1. An example where the old cutoff genuinely fails

For $k\ge5$ take $m=k-3$, $a=R_m$ and $b=h$. Then
$$
   \sigma=u_1,\qquad p=u_{k-3},\qquad
   \ell(F)=u_{k-2}+1,\qquad F(p)=u_{k-1}.
$$
The previous interval $[\sigma,\ell(F))$ cannot be answered all at once, even by an arbitrary ordinal mask. The required $c(x)=F(x)$ for $\sigma\le x<p$ are cofinal in $F(p)$, while $c(p)<c(a(p))=F(p)$. Nonetheless (8) holds. The finite board retains the desired $c$ as a left generator against every member of $R$. The number of starter steps between the old choice and the new one grows without bound.

More generally one may take $m=3n$, $j=0$, $r=t=n$, $k=7n-1$, for $n\ge1$. Now $\sigma=u_n$, $p=u_{3n}$, and $\ell(F)=u_{5n-1}+1$. Even after $p$ the residual interval spans an unbounded number of starter steps. The same cofinality obstruction applies to the old interval and (8) holds by one step.

For the earliest pair $R_1,h$, the positive range is still $k\le4$. With our shortened marker the old interval at four passes consists of one input, so the gain in this theorem occurs elsewhere.

## 6. What fails at equality

Assume $k\ge m+2l$. Put $Q=F(p)=u_{m+l}$. Now $F(Q)=u_{m+2l}$ is visible. The test at $p$ forces
$$
                     c(p)<c(a(p))=Q. \tag{9}
$$

### 6.1. No single predetermined change with an unrestricted tail

There is no cutoff and provisional map satisfying Theorem 1 for this pair, even if the eventual answers are allowed to be arbitrary ordinal masks.

Suppose first that $\tau\ge Q$. Include $p$ in the lower list. By (9) clipped agreement fixes $c(p)$ to a single value below $Q$. But on arbitrary earlier tests $\xi<p$ one must have $c(\xi)=F(\xi)$, cofinal in $Q$. One additional test suffices to contradict this fixed choice.

If $\tau<Q$, set $q=\max(\tau,p)$ and $\lambda=q+p$. Additive indecomposability gives $\lambda<Q$, hence $F(\lambda)<F(Q)$ is visible. In the tail we have all tests $q+\xi$ for $o\le\xi<p$ as well as $\lambda$. At the former,
$$
   a(q+\xi)=a(q)+\xi<a(q)+p,\qquad
   F(q+\xi)=F(q)+F(\xi).
$$
The latter outputs are cofinal in $F(\lambda)$. But $a(\lambda)=a(q)+a(p)>a(q)+p$. The value of $c$ at the intervening input $a(q)+p$ would have to be above that cofinal set and strictly below its supremum. This is impossible. Thus (8) is exact for Theorem 1 on these pairs.

### 6.2. Even one adversarial later test can defeat an exposed value

The previous obstruction still allowed hope that we could commit to $c(p)$ and change everything else whenever a later test arrived. Here is a stronger limitation for the original elementary labels and their products.

**Proposition 4.** Once the test at $p$ has been met and a value $v=c(p)$ exposed, there is a single test $x>v$ with $x<Q$ which no such label retaining $v$ can pass along with the test at $p$.

Choose $\xi\in[o,p)$ with $F(\xi)>v$, using continuity and (9). Set
$$
                            x=v+\xi.
$$
We have $p\le v<Q$ and $v$ is additively indecomposable, being the visible image of $p$ by a composition of elementary ordinal actions. Thus $v<x<Q$, and $F(x)$ is visible.

Suppose a replacement $c'$ keeps $c'(p)=v$ and passes the new test. Since $a$ fixes $\xi$ this says
$$
        c'(a(v))+c'(\xi)=F(v)+F(\xi). \tag{10}
$$
All terms are calculated before clipping, since the required value is visible. Both leading terms are additively indecomposable. Also $c'(\xi)<v\le c'(a(v))$ and $F(\xi)<F(v)$. If the leading terms differed, the side with the smaller leading term would be strictly less than the larger leading term by additive indecomposability. Thus they agree. Strict increase of ordinal addition in its right argument gives $c'(\xi)=F(\xi)>v$, impossible.

The same proof works if the value $v$ was chosen by hand, with no requirement that it be indecomposable, by using instead $x=q+\xi$ for any additively indecomposable $q$ with $v\le q<Q$, when such a $q$ is available. For the stated proposition $q=v$ suffices.

For the pair $R_1,h$ this gives the obstruction already at $k=5$. It applies to any procedure which has exposed the value and still promises arbitrary later tests, regardless of how many other values it is willing to change.

### 6.3. Why the distinction between arbitrary and generated tests matters

The point $x=v+\xi$ is additively decomposable. In the elementary source every visible first move is additively indecomposable. For a first moved ordinal $\delta$, a decomposition into a sum of two smaller ordinals would force it to be fixed. First moves of products are minima, and clipping adds no new visible first moves. In addition, every visible image of such a first move under a source map is again a first move, by (1).

Consequently, with only visible first moves as seeds besides the marker, the entire construction in §§2–3 stays on such points. Indeed every additional position comes from an original map at the input in question, even in a gap. This includes the applications above, since the orbit points and the required first moves are available this way. Private tests such as $v$ in Corollary 2 impose no obligation to retain their inputs.

**The adversarial test in Proposition 4 never occurs in this version of the construction.** Likewise, the translated tests in the second case of §6.1 need not be present. The result isolates a smaller remaining problem. After choosing an answer's value at $p$, one needs to handle later tests generated from first moves by the actual chosen maps and the gap pieces. Demanding every ordinal test would block this approach already at five passes.

## 7. How many changes are needed, even on first moves?

We now stay entirely on visible first moves $C$ of the original family, with the marker adjoined. This removes the particular test from Proposition 4. A different obstruction survives. In fact the number of stages in the following sufficient method must grow, already for one pair of words in the original shifts.

### 7.1. A finite schedule that suffices

Fix $a,b$ and cutoffs
$$
                   o=\rho_0<\rho_1<\cdots<\rho_d=s.
$$
Start with an original provisional label. In block $i$ a tester may name any finite subset $T_i$ of $C\cap[\rho_{i-1},\rho_i)$. After seeing the set, the chooser may replace the provisional label by another original label. It must agree with the preceding label after clipping at $\rho_i$ on **all** positions named so far. After the final block its label must answer $(a,b)$ on the union of the named sets, including the exact first-move requirement. We use strategies in which the successive first moves come from a fixed finite set and the crossing lengths are uniformly bounded.

If the chooser has such a strategy with labels from $\mathcal F$ for each of a finite list of pairs, the conclusion of Theorem 1 holds with seeds in $C$ besides the marker. To prove this, include all possible visible first moves as seeds and fix the common tree bound. Interleave the finitely many block ends in increasing order, with any order for ties. Each time present as the test the entire current finite board in the indicated block. The previously named positions for that pair are exactly the current earlier blocks, by (7). Thus §3.4 permits the replacement without changing any position below the upper endpoint. No later step changes those blocks either. Every visible position is eventually tested for every pair. At $s$ the marker equation is automatic.

Theorem 1 with a single interior cutoff is a special case. At the first change choose the label covering the remaining tail, and keep it for the final block. Endpoint cutoffs with no interior change can be treated by a single block, using an already chosen global answer if the cutoff is $o$.

### 7.2. First moves cofinal below the orbit points

We need a detail about the particular family from one measurable. Before lowering the marker use $\gamma=u_{k+1}$ and $\eta=u_{k+2}$, and the common hierarchy $W$ of the earlier note. In the collapse extension,
$$
                  \sup(C\cap u_i)=u_i\qquad(1\le i\le k). \tag{11}
$$

Here is a proof to keep track of the quantifiers. Write $J=R_{i-1}$ for the actual internal normal ultrapower from its source model to the next model, before restriction and clipping. Its critical point is $u_{i-1}$. In its source form the subset $S$ of $u_{i-1}$ defined by the following property of $\delta$. There exists a nonempty extension system of finite partial elementary maps
$$
                W_{u_k}\longrightarrow W_{u_{k+1}}
$$
with critical point $\delta$ and a specified finite critical orbit reaching the source height. The orbit is existentially quantified as part of the property, and the system must respect its entries. There is no requirement $\delta\ge o$ in this definition.

The property is first order. The extension system is the one in §2.3 of the note on one measurable, closed under restrictions and allowing any one further source element to be included. An external embedding gives such a system in the target model by iteratively deleting unextendible finite maps until stabilization. Finite restrictions of the external embedding survive every deletion. Conversely, in the collapse extension an enumeration of the source turns such a system into an embedding.

Now $J(S)$ uses heights $\gamma,\eta$ because $J$ takes $u_k,u_{k+1}$ to these heights and fixes the parameter $\kappa$ defining $W$. We have $u_{i-1}\in J(S)$, witnessed externally by $J$ itself restricted to $W_\gamma$, with the indicated finite crossing. The source and target models agree on the entire hierarchy by their original $\kappa$-sequence closure. If $S$ were bounded below $u_{i-1}$, its bound would be fixed, contrary to this membership. By elementarity $J(S)$ is therefore unbounded in $u_i$. Every member at least $o$ gives an actual label after the collapse, by the extension-system argument. Clipping does not lose these first moves, proving (11).

### 7.3. A lower bound for arbitrarily many blocks

**Theorem 5.** Given $n\ge1$ and $m\ge1$, put
$$
    r_0=m,\qquad r_{i+1}=r_i+i+2\ (i<n),\qquad q_i=u_{r_i}\ (i\le n).
$$
Take $k\ge r_n=m+n(n+3)/2$ and
$$
                   a=R_{r_0}R_{r_1}\cdots R_{r_{n-1}},\qquad b=h.
$$
Every successful schedule of §7.1 requires an interior cutoff in **each** of the $n$ disjoint intervals $[q_i,q_{i+1})$, $0\le i<n$. This lower bound permits arbitrary ordinal masks as provisional labels, with no crossing or first-move bound.

To see this put $A_i=R_{r_0}\cdots R_{r_{i-1}}$, taking $A_0$ to be the identity. For $F=ah$ we have
$$
\begin{aligned}
 y_i&=A_i(q_i)=u_{r_i+i},\\
 a(x)&<y_i\quad(o\le x<q_i),\\
 a(q_i)&=u_{r_i+i+1}>y_i,\\
 F(q_i)&=q_{i+1},\qquad
 \sup F\,''(C\cap q_i)=q_{i+1}.
\end{aligned} \tag{12}
$$
Indeed the factors to the right of $R_{r_i}$ fix both $q_i$ and $h(q_i)=u_{r_i+1}$. At $q_i$ the factor $R_{r_i}$ jumps, and the remaining $i$ factors each move the orbit on one step. In $F$ the starter first moves the argument above that jump. All shifts in the evaluation of $F$ are continuous at their respective arguments, since they either fix a neighborhood or encounter indices strictly above their own. Apply (11) to obtain the last supremum. All displayed points $q_i,y_i$ are first moves, being orbit points.

Suppose there is no cutoff in $[q_i,q_{i+1})$. Then some block starts strictly below $q_i$ and ends at or above $q_{i+1}$. In this block the tester can ask for $q_i,y_i$ and for any sufficiently late $x\in C\cap q_i$. The final answer will have to satisfy
$$
                       F(x)<c(y_i)<q_{i+1}. \tag{13}
$$
The upper inequality follows from $y_i<a(q_i)$ and the test at $q_i$. The lower one follows from $a(x)<y_i$ and the test at $x$. But by the clipping requirement at this block end, the value at $y_i$ below $q_{i+1}$ must already be the provisional value **before** this block's tests. Every subsequent change preserves that value. A provisional value at least $q_{i+1}$ fails immediately. For any smaller value, (12) allows a choice of $x$ in this block forcing a contradiction. Thus at least $n$ interior cutoffs are needed.

For instance $n=2,m=1$ gives
$$
           k=6,\qquad a=R_1 R_3,\quad b=h,\qquad
           q_0=u_1,\ q_1=u_3,\ q_2=u_6.
$$
This rules out every single predetermined change for this pair even on first moves. The first missing input is $u_1$ and the second is $u_4$. Their required upper bounds are $u_3$ and $u_6$ respectively.

**Scope.** The lower bound counts changes in §7.1 for the prescribed pair considered directly. It does not imply that DD requires this procedure. In particular one can try to transport successively by the factors of $a$, or limit the tests to those generated on the board. Arbitrary finite sets of first moves are a stronger demand than the generated sets. Theorem 5 gives no impossibility for the latter.

### 7.4. For comparison, allowing all ordinal positions defeats any finite schedule

For the single pair of §6 with $k\ge m+2l$, consider the same game allowing all ordinal test positions, and require the final label to be an original elementary label or a product of them. There is no successful finite schedule.

Ask for $p$ in its own block. Consider the block $[\alpha,\beta)$ with $\alpha<Q\le\beta$. This block contains $p$ or follows its block. By agreement through its end, the provisional value $v$ at $p$ just before the block must be the final value if $v<Q$. Any larger value, including equality, is already fatal by (9). This argument also works if the tester is about to request $p$ in this very block.

Set $q=\max(v,\alpha)$, and take $\xi<p$ as in Proposition 4. Request $q$ and $q+\xi$ in this block, both below $Q$ by additive indecomposability. The first test forces $c(a(q))=F(q)$. The second gives
$$
                       c(a(q))+c(\xi)=F(q)+F(\xi).
$$
Cancelling $F(q)$ on the left contradicts $c(\xi)<c(p)=v<F(\xi)$. The extra test at $q$ avoids needing $q$ indecomposable. This is why merely allowing arbitrarily many stages on the full ordinal interval is insufficient.

## 8. Finite checks

I checked rule (4) on the two complete families in the appendix of DD-left-promotion.md. I used the full finite order, minimized the next endpoint as in (4), and broke ties lexicographically on the output tuples padded with markers. Starting from the original right maps, I closed under that rule with the original left maps until no more right maps appeared. This check precedes any extra closure under products and delays.

| Width | Original left maps | Right maps after closure | Ordered transports checked |
|---:|---:|---:|---:|
| 14 | 77 | 77 | 5,929 |
| 10 | 105 | 111 | 11,655 |

Each check tested the first move, the equation on the entire board, strict increase until saturation, and (3). The six additional maps at width 10 illustrate why the right family can grow. These calculations verify the finite examples only.

I also tested the rebuilding argument on all 5,565 unordered pairs with repetition in the width-10 family. Each run began at the endpoints and the two first moves, closed under the pair, with both roots and every transport word through depth three. In 338 runs a transport produced a missing position. In all 383 additions of a least missing point, every output through that point on earlier inputs was preserved after recomputation.

In 1,961 runs the deterministic search in the appendix found a replacement with a nontrivial lower computation. In 1,834 of those the final position set changed. Every replacement preserved the lower set and the clipped lower values throughout rebuilding. These checks use depth three for tractability. The proof of the arbitrary-depth conclusion is in §3.

## 9. Next test for the upper bound

The first unresolved instance of this construction is $a=R_1,b=h$ with $k=5$. Set $p=u_1$ and $Q=u_3$. On a board containing the orbit, choosing $v=c(p)$ forces a test at $v$ by invariance. This gives
$$
                  c(R_1(v))=h^2(v).
$$
It does not force a test at $v+\xi$ for arbitrary $\xi<p$. A useful next goal is to choose $c$ passing its orbit tests and the test at its own $v$, then the analogous tests under the other generated maps. Whether this can be done uniformly for long orbits remains open. A full upper bound would also have to account for the new left operands that continue to appear.

## Appendix. Reproducing the finite checks

Use Python 3 with assertions enabled. Each integer in the input lists has one bit per visible output. The previous note verifies these are complete families. Here the assertions concern the new constructions.

```python
from functools import lru_cache
from itertools import combinations_with_replacement

codes = {
    14: [
        0, 1, 3, 5, 7, 8, 9, 11, 13, 15, 24, 31,
        40, 47, 56, 63, 64, 65, 67, 69, 71, 73, 127, 192,
        199, 255, 320, 327, 383, 448, 455, 511, 512, 513, 515, 517,
        519, 521, 523, 525, 575, 577, 585, 967, 1023, 1536, 2047, 2560,
        4095, 4608, 4621, 6143, 6656, 8191, 8192, 8193, 8195, 8197, 8199, 8201,
        8203, 8205, 8255, 8257, 8265, 8647, 8703, 8704, 8717, 10239, 10752, 12287,
        12800, 12813, 14335, 14848, 16383,
    ],
    10: [
        0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12,
        15, 16, 17, 19, 20, 31, 32, 33, 34, 35, 36, 37,
        47, 48, 51, 63, 64, 65, 66, 67, 68, 69, 79, 80,
        83, 95, 96, 127, 128, 129, 130, 131, 132, 133, 135, 140,
        143, 144, 147, 148, 159, 160, 165, 191, 224, 255, 256, 257,
        258, 259, 260, 261, 263, 264, 267, 268, 271, 272, 275, 276,
        287, 288, 293, 319, 352, 383, 384, 387, 396, 511, 512, 513,
        514, 515, 516, 517, 519, 524, 527, 528, 531, 532, 543, 544,
        549, 563, 575, 608, 639, 640, 660, 899, 1023,
    ],
}

pool = {s: {tuple(i for i in range(s) if m >> i & 1) for m in vals}
        for s, vals in codes.items()}

# Full orders, starting with width 14 and then width 10.
for s, init in pool.items():
    G = {b + (s,) * (s + 1 - len(b)) for b in init}

    def d(b):
        return next((i for i in range(s) if b[i] != i), s)

    @lru_cache(None)
    def gap(y, w, t):
        return min((g for g in G if g[y] == w), key=lambda g: (g[t], g))

    def good(b):
        return all((gap(x, z, x + 1)[x + 1] <= b[x + 1] for x, z in enumerate(b) if x < z < s))

    def trans(u, b):
        p = u[d(b)]
        c = list(range(p)) + [s] * (s + 1 - p)
        for x, z in enumerate(b):
            w = u[z]
            if x < z and w < s:
                y, t = (u[x], u[x + 1])
                g = gap(y, w, t)
                assert g[t] <= u[b[x + 1]]
                c[y:t] = g[y:t]
        c = tuple(c)
        assert d(c) == p and all((c[u[x]] == u[b[x]] for x in range(s + 1)))
        assert all((c[i] < c[i + 1] or c[i] == c[i + 1] == s for i in range(s)))
        assert good(c)
        return c
    pending = list(G)
    R = set(G)
    while pending:
        b = pending.pop()
        for u in G:
            c = trans(u, b)
            if c not in R:
                pending.append(c)
                R.add(c)
    assert (len(G), len(R)) == {10: (105, 111), 14: (77, 77)}[s]
    print(s, len(G), len(R), len(G) * len(R))

# The sparse computations use the final width-10 family.
assert s == 10
def tr(T, u, b):
    r = next((x for x in T if b[x] != x), s)
    p = u[r]
    c = {x: x if x < p else s for x in T}
    for x, xp in zip(T, T[1:]):
        z = b[x]
        w = u[z]
        if x < z and w < s:
            y = u[x]
            t = u[xp]
            g = gap(y, w, t)
            assert g[t] <= u[b[xp]]
            for a in T:
                if y <= a < t:
                    c[a] = g[a]
    assert next((x for x in T if c[x] != x), s) == p
    assert all((c[u[x]] == u[b[x]] for x in T))
    for x, xp in zip(T, T[1:]):
        assert c[x] < c[xp] or c[x] == c[xp] == s
        if x < c[x] < s:
            assert gap(x, c[x], xp)[xp] <= c[xp]
    return c

def trees(T, G):
    res = []
    row = G
    for _ in range(3):
        row = [tr(T, u, b) for u in G for b in row]
        res.extend(row)
    return res

def close(T, G):
    T = set(T)
    while True:
        q = {a[x] for x in T for a in G} - T
        if not q:
            return sorted(T)
        T.update(q)
n = reps = different = reopen = checks = exts = steps = 0
for a, b in combinations_with_replacement(sorted(G), 2):
    L = [a, b]
    T = close([0, d(a), d(b), s], L)
    n += 1
    orig = len(T)
    R = trees(T, L)
    checks += len(R)
    # Add only the least missing output and recompute.
    while True:
        miss = {z for f in R for z in f.values()} - set(T)
        if not miss:
            break
        r = min(miss)
        H = close(T + [r], L)
        S = trees(H, L)
        checks += len(S)
        assert all((min(f[x], r + 1) == min(g[x], r + 1) for f, g in zip(R, S) for x in T if x < r))
        T, R = (H, S)
        steps += 1
    exts += len(T) > orig
    # Choose at most one replacement with a nontrivial prefix.
    for v in sorted(G):
        first = next((x for x in T if v[x] != a[x]), s)
        if first == s or d(v) not in T:
            continue
        rho = min((min(v[x], a[x]) for x in T if v[x] != a[x]))
        if rho < 2:
            continue
        if not any((x < f[x] < rho for f in R for x in T)):
            continue
        W = [v, b]
        P = [x for x in T if x < rho]
        H = close(P + [s, d(v), d(b)], W)
        changed = False
        while True:
            S = trees(H, W)
            assert P == [x for x in H if x < rho]
            assert all((min(f[x], rho) == min(g[x], rho) for f, g in zip(R, S) for x in P))
            miss = {z for f in S for z in f.values()} - set(H)
            if not miss:
                break
            assert min(miss) >= rho
            H = close(H + [min(miss)], W)
            changed = True
        reps += 1
        if changed:
            reopen += 1
        if H != T:
            different += 1
        break
assert (n, checks, exts, steps, reps, reopen, different) == (5565, 166544, 338, 383, 1961, 92, 1834)
print(n, checks, exts, steps, reps, reopen, different)
```
