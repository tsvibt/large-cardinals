> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/woodin-folds.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Two copies inside the gaps of a monotone map

26 December 2026 · Large cardinals project · Research draft

**The question.** A monotone quotient of finite chains has a distinguished section, the last point in each fibre. Can a collection of transformations act compatibly with both the quotient and its section, while a second copy of its action fits strictly inside the fibres? Can the copies themselves be used for subsequent moves?

The candidate below concerns the Catalan monoid, the monoid of all nondecreasing self-maps $p$ of a finite chain satisfying $p(x)\le x$. I call such a map a fold. Its multiplication is ordinary composition. The ambient monoid exists for every finite size. Throughout, a word means a finite composition of the specified functions, with the empty word acting as the identity.

My proposed bounds are

$$
 \mathsf{ZFC}+\text{one Woodin}\ \vdash\ \mathcal D,
 \qquad \mathsf{ZFC}\ \vdash\ \mathcal D_0.
$$

$\mathcal D_0$ retains the two copies, the move that changes the first earlier row, and the tests of every product on the copies. It drops two compatibility conditions. I give a counterargument to the specific construction of $\mathcal D_0$ when those conditions are restored. I have **no independence result** for $\mathcal D$ and no claim that a Woodin is necessary. The proof uses a succession of only two reflection points. That is an important vulnerability.

The most promising part is the interaction between gaps and common fixed points in §3. The game in §2 is a way to expose that interaction. It still has too many rules for the final goal of the project.

## 1. The algebra behind the question

For an increasing injection $e:U\to Y$ of finite chains sending the top to the top, let
$$
 q(y)=\min\{x\in U:y\le e(x)\}.
$$
Then $qe=1$, and $e(x)$ is the greatest point of the fibre $q^{-1}(x)$. For old folds $p$ on $U$ and corresponding folds $\bar p$ on $Y$, consider the two equations
$$
                  \bar p e=e p,\qquad q\bar p=pq.                 \tag{1}
$$
The first equation describes the action on the selected endpoints. The second controls every point the injection misses. Both pass to all products. They are inequivalent even for tiny chains. For example take $U=\{0,1\}$, $Y=\{0,1,2\}$, $e=(0,2)$, $p$ the identity and $\bar p=(0,0,2)$ in value-list notation. The endpoint equation holds. The quotient equation fails at 1.

A copy of an action will be tested by the threshold comparisons $w(z)\le x$ for all products $w$ of the named folds. This convention matters when an image of a point lands between two sampled letters.

## 2. Finite rules

**Boards.** On a finite chain $X$ with bottom 0, put two marks $0<r<b$ and a set of active letters $A\subseteq X$. For each $u\in A$ above $r$ give a red fold $R_u$. For each $u\in A$ above $b$ give a blue fold $B_u$. All are total maps on $X$. For a fold $P_u$ of either color, write $c$ for the corresponding mark $r$ or $b$. Require
$$
              P_u(x)=\min(x,c)\quad(x\le u).
$$
Also $R_u(b)=b$ when $r<u<b$. A board extension retains the order, marks, active letters and all the values of existing maps on old inputs. It may insert points. The fact that a point is inactive is no restriction on using it as an input to any existing map.

**Start.** For $n\ge1$ the keeper chooses a board with active letters
$$
         r<u<b=t_0<t_1<\cdots<t_n,\qquad R_{t_i}(t_{i+1})>r
         \quad(0\le i<n).
$$
Only $u,b,t_1,\ldots,t_n$ have to be active. The initial upper bound on moves is above the whole board.

**Choose.** With current bound $a$, the challenger can choose any active red row $R_t$ with $r<t<a$. Alternatively they can choose a blue row $B_t$ with a second active letter $v$ such that
$$
                   b\le v<t<a,\qquad R_v(t)>r.
$$
There is no move at a bound with no eligible choice. Write $p$ for the chosen fold and $c$ for its mark.

**Lift.** The keeper extends the old board to a finite board $U$, and supplies a new board $Y$ containing $U$ as an ordered subset with the same 0. The new board has its own maps. Supply an increasing injection $e:U\to Y$ fixing everything below $c$, taking the top to the top, with $h=e(c)>t$ and $h\in U$. In $Y$ the marks are $e(r),e(b)$. Activate the letters of $X\cup e[X]$ in $Y$, both indices $z,e(z)$ of every row present in $U$, and all explicitly listed points $h,s,d_x,l_x,e(d_x)$ that apply to this move. Additional letters may be active. Points inserted solely to close the functions are inputs now and must be active after the next move. The quotient $q$ of §1 must restrict on the old chain $U$ to the chosen fold $p$. For every old row $P_z$ of $U$ write $\bar P_z$ for the new row of the same color with index $e(z)$. Require (1).

For each nonempty subset of the rows already present in $X$, and each $x\in X$, there must be a least common fixed point strictly above $x$ in $U$. Its image under $e$ must be the least common fixed point of the corresponding rows in $Y$ strictly above $e(x)$. The finite test simply scans the chain. All copies of rows here and below are taken at their transported indices unless a prime is used for the original index. One can check a subset using one product of its members, since a composition of folds fixes a point exactly when all the factors fix it.

**Additional rule on blue moves.** There must be a first change of the earlier red rows, and a second copy of their action in the gaps.

1. Activate one $s$ in $U$ with $t<s<h$. Use primes for the new board's rows at the *original* indices. For every red row $R_z$ of $U$ with $z<s$ require $R_z(s)=s$ and $R'_z=R_z$ on the old letters through $s$. Require $R_s(h)=r$. The new value $R'_s(h)$ is automatically $h$ by the board rule. In particular $s$ is intrinsically the least active red index above $r$ whose row sends $h$ to $r$.
2. For $I=X_{<b}$ choose strictly increasing lists $d_x,l_x$ in $U$ indexed by $x\in I$ satisfying
   $$
      v<d_x<t,\qquad e(v)<l_x<e(d_x),\qquad
      e(d_x)\in U,\qquad p(l_x)=d_x .
   $$
   Thus $l_x$ and $e(d_x)$ belong to the same old fibre of $p$ and are distinct. For every word $w$ in the red rows of $X$ with indices strictly below $b$, and every $x,z\in I$, require
   $$
       w(z)\le x
       \quad\Longleftrightarrow\quad w(d_z)\le d_x
       \quad\Longleftrightarrow\quad \bar w(l_z)\le l_x .       \tag{2}
   $$
   The middle evaluation uses the old extension $U$, the last uses $Y$. Here $e$ fixes the indices of these short red rows. The copy at $e(d_x)$ follows by the endpoint equation. The strict inequality for $l_x$ is what asks for extra space.

**Continue.** Replace the board by $Y$ and the bound by $e(t)$. Only a finite winning tree counts as a win for the keeper. Every legal challenger choice must have an answer, and leaves must have no legal choice.

**$\mathcal D$** says there is such a finite tree for every $n$. **$\mathcal D_0$** omits the quotient equation $q\bar P_z=P_zq$ and the common-fixed-point test, retaining the endpoint equation and all other rules. Both are $\Pi^0_2$. To test all words in (2), close the generator pairs in the product of the two finite transformation monoids on $U$ and $Y$, beginning with the two identities. Testing the old word on $X$ is restriction from $U$. All other conditions also have primitive recursive checks.

## 3. Where the obstruction occurs

**Fixed points cannot split freely.** Suppose (1) holds. If $x$ is fixed by each fold in a family, their new folds preserve the entire fibre of $x$. They all fix its least point, since they are decreasing. If $x$ is the least common fixed point above some $z$ and this least point is transported to $e(x)$ as in §2, the fibre at $x$ has to be a singleton. Every point of the fibre is strictly above $e(z)$.

Apply this to the chosen row itself and $z=c$. Let $m$ be its first fixed point above $c$. Then $m\in U$ and $q(m)=p(m)=m$. The fibre is a singleton, so
$$
                         e(m)=m.                                  \tag{3}
$$
Furthermore there is no $y>m$ in $U$ with $p(y)=m$. In contrast the blue move asks for many split fibres strictly above $b$. For example, if $d_x$ first becomes fixed by an old subfamily above any previously present letter, that choice of $d_x$ is impossible.

**Why a duplicated copy alone fails.** If $z>x$ and $w(z)\le x$, then
$$
  e(d_x)<l_z,\qquad e(w(d_x))=\bar w(e(d_x))\le\bar w(l_z)\le l_x<e(d_x).
$$
Hence $w(d_x)<d_x$, even when $w$ fixes $x$. Simply doubling each point of the small action and running its original transition table separately on both layers will fail. For the initial short red row take $z=u$ and $x=r$.

**Size growth.** The challenger can play blue $n$ consecutive times by using the top two remaining marks of the initial list, taking their images at each step. The initial red inequalities are transported by the endpoint equation. The list $d$ is above $v\ge b$, below $t$, and hence below the new blue mark $h$. If $m$ old points were below $b$, at least $2m+2$ points are now below $h$, counting $b$ and $t$ as well. The resulting numerical lower bound is elementary. The same estimate holds in the weak game.

**A small example of (2).** Consider a short red row on $0<1<2$ acting by $(0,1,1)$. On an ordered copy $d_0<w<d_1<d_2$ let it fix $d_0,w$ and send $d_1,d_2$ to $w$. In a second chain take ordered pairs $l_i<k_i$ in increasing order, inserting $w'$ between $k_0$ and $l_1$. Project each pair to $d_i$ and $w'$ to $w$. Take $k_i$ as the endpoint copy. Fix $l_0,k_0,w'$ and send both points of each later pair to $w'$. Both equations hold for this subdiagram, as do all word comparisons. This is the local interaction only. The companion program also checks a complete blue transition.

### The checked transition

The script uses $X=(0,1,2,4,10)$, marks $r=1,b=4$, active set $\{2,4,10\}$, and chooses $v=4,t=10$. The extended old chain is $U=\{0,\ldots,20,32\}$ and the new one $Y=\{0,\ldots,32\}$. In order on $U$ the injection has values
$$
 (0,1,2,3,12,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31,32).
$$
The change is at $s=11$, with $h=12$. For $x=0,1,2$ the three lists are
$$
               d=(6,8,9),\qquad l=(14,17,19),\qquad e(d)=(15,18,20).
$$
The extra point 7 serves as $w$ in the previous example. In all, there are 22 old and 33 new points. The checker constructs every row including the newly active ones and checks all 75 subset/point fixed-point conditions. This example is one transition, not a whole winning tree.

## 4. A proposed upper bound from one Woodin

The starting observation comes from [Steel, Theorem 7.9](https://www.math.cmu.edu/users/jcumming/Appalachian/steel_cmu_2015_files/Iteration-Ultrapowers.pdf#page=41). In the alternating case, two branches have overlapping stretches, and each can preserve an initial segment of a common predicate. The proof below uses strongness for a predicate directly. It does not assume two well-founded branches on the universe.

### 4.1. Two families of curves

Work at a Woodin $\delta$. For an elementary embedding $j$ fixing $\delta$ with critical point $c$, use the two ordinal maps below $\delta$
$$
  J(\xi)=j(\xi),\qquad P(y)=\min\{x:J(x)\ge y\}.
$$
Thus $P(y)\le x$ iff $y\le J(x)$. In particular $P$ is a fold, constant $c$ on $[c,J(c)]$. We use only set-sized restrictions supplied by extenders. Denote the forward maps for red and blue by $J^R_u,J^B_u$, and their folds by $R_u,B_u$.

Choose $r<\delta$ strong up to $\delta$ and, for each $u>r$ below $\delta$, take a small extender at $r$ with $J^R_u(r)$ above the successor cardinal of the next inaccessible above $u$. The sequence of red maps is chosen first. Choose $b>r$ strong up to $\delta$ for the predicate coding the red maps. Choose it also closed under the function bounding the ranks of the red extenders indexed below it. The stationary form of the Woodin characterization allows this. Thus every red embedding indexed below $b$ fixes $b$. More generally an extender of rank less than an inaccessible $\gamma$ fixes $\gamma$. Representations of ordinals in the ultrapower show that the images of smaller ordinals have size less than $\gamma$ and that every representative into $\gamma$ is bounded below it. This is also why the embeddings here fix $\delta$.

For any blue $t>b$, take an inaccessible $s>t$ below $\delta$ closed under the red extender rank bounds, and take an embedding $j$ at $b$ preserving the red predicate through $V_s$ with
$$
                         s< h=j(b)<s^+.
$$
Here $s^+$ is computed in the source. To obtain this, start with a stronger embedding reaching past $s+\omega$ and derive the short extender with ordinal generators through $s$ inclusive. The factor map fixes every ordinal through $s$, and fixes $V_s$ pointwise in the factor model. Inaccessibility and the usual factor argument give the whole $V_s$ in the short ultrapower. Equivalently, at each rank below $s$ enumerate the power set of the preceding rank there by a sequence of length less than $s$ and use the factor map to get the same enumeration in the original target. Predicate agreement follows. Since the original image of $b$ is above $s$, the short image is also above $s$. There are only $s$ many representations below that image, using finite supports from $s+1$ and functions on finite powers of $b$ into $b$. This proves the upper inequality. Use this $j$ for $J^B_t$.

For references on the background see [Karagila's large-cardinal notes, chapter 5](https://karagila.org/files/LC-2025.pdf#page=30) and [Steel on derived extenders and factor embeddings](https://www.math.cmu.edu/users/jcumming/Appalachian/steel_cmu_2015_files/Iteration-Ultrapowers.pdf#page=26). The quantitative choice of the support above is used to ensure an actual disagreement.

All old red rows of index $z<s$ fix $s$ and are unchanged on inputs below $s$ by the blue move. At $s$ their new values are still $s$. Indeed $j(R_z)$ with index $j(z)$ need not be the relevant row. The row needed here is $j(R)_z$ with the *unmoved index*. The agreement below $s$ and monotonicity give the value at $s$ too, since $R_z$ is cofinal in $s$ there. Meanwhile the old $R_s(h)=r$ since $J^R_s(r)>s^+$, and $j(R)_s(h)=h$ by the red rule at the new blue mark. This is uniform in the earlier red rows as the requested $t$ increases. It uses the same $b$ each time.

### 4.2. The second copy

For a blue choice $v,t$, $R_v(t)>r$ means that $J^R_v(r)<t$. Let $\gamma$ be the next inaccessible above $v$. By the red choice $\gamma^+<J^R_v(r)<t$. For each $x<b$ set
$$
          D(x)=(\gamma+b)\cdot(x+1),\qquad
          L(x)=\sup_{\xi<D(x)} j(\xi).
$$
Products and sums here are ordinal. We have $v<D(x)<t$ since $D(x)$ has cardinality $\gamma$ in the source and we chose the red jumps above $\gamma^+$.

The cofinality of $D(x)$ in the source is $b$. Apply $j$ to a continuous strictly increasing cofinal sequence of length $b$ in $D(x)$. Its image at index $b$ bounds the pointwise image of the sequence and is below $j(D(x))$. Thus
$$
 j(v)< L(x)<j(D(x)),\qquad B_t(L(x))=D(x).
$$
The second equality uses that $D(x)$ is a limit and $j$ is strictly increasing. These are distinct skipped fibres, with an additional point of the same fibre at the right endpoint.

For a word of short red folds, let $J_w$ be the composition of their forward maps in reverse order. Then $w(z)\le x$ iff $z\le J_w(x)$. All the relevant embeddings fix $\gamma,b$ and preserve ordinal addition, multiplication and successor. Hence
$$
                        J_w(D(x))=D(J_w(x)).
$$
This proves the middle comparison of (2). For the last one let $\bar J_w=j(J_w)$. If $D(z)\le J_w(D(x))$, we need $L(z)\le\bar J_w(L(x))$. Continuity at the original endpoint is important here. Each short red embedding is continuous at ordinals of cofinality $b$, since its index set has size less than $b$ for each finite support. In particular a function representing an ordinal below the image of such an ordinal has bounded range. The intermediate values $D(J_{w'}(x))$ again have cofinality $b$. Thus $J_w$ is continuous at $D(x)$, and for each $\xi<D(z)$ there is $\eta<D(x)$ with $\xi<J_w(\eta)$. Apply $j$ and take the supremum. Conversely if $J_w(D(x))<D(z)$, then
$$
 \bar J_w(L(x))\le j(J_w(D(x)))<L(z).
$$
This gives the last comparison of (2). The same lists work for all words simultaneously. In the source extension use $d_x=D(x)$ and $l_x=L(x)$. This continuity argument is one reason that a word test on a second copy is stronger than simply counting skipped points.

### 4.3. Passing to finite chains, including the holes

We play on finite subsets of the templates in §4.1 closed under their finitely many active folds. Such closures are finite. Each strictly changing application moves down in the ordinals, and the tree of strict changes is finitely branching. To start, choose $u$ between $r,b$, then $t_0=b$ and $t_{i+1}>J^R_{t_i}(r)$, and close under the initial folds.

At a move let $j$ be the selected embedding. Use the source template and its image under $j$. All ordinal labels on both sides are below $\delta$. In the target, the copied row is obtained by applying $j$ to the particular old row. At the level of the full ordinal maps the two equations (1) hold with $e=J$ and $q=P$ for the selected embedding. The endpoint equation is elementarity. For the quotient equation take the left adjoints of
$$
                 j(J_z)\circ J=J\circ J_z .
$$
Explicitly, $P(\bar P_z(y))\le x$ iff $y\le j(J_z)(J(x))=J(J_z(x))$, iff $P_z(P(y))\le x$. This calculation includes $y$ outside the range of $J$.

Make a finite old seed consisting of the original board, the selected head $h$, the blue boundary $s$ if relevant, the lists $D(x),L(x),j(D(x))$ for the required $x$ on a blue move, and the requisite first common fixed points of the old rows above the original letters. Such fixed points exist. Inaccessibles above the finitely many extender ranks are simultaneous fixed points. Their *least* witnesses are taken using the full source template. The corresponding least witnesses in the target are their images by elementarity.

Fix the active indices on both sides before closing either side. The old ones are those of $X$ plus $s$ on a blue move. For the target use precisely the indices specified in §2. All these indices are already determined by the seed. This timing is important. Making every auxiliary point a new generator immediately could give infinite branching.

Close the two sides jointly under their respective finitely many folds. Send each old point to the new side both unchanged and by $e$, and each new point back by $P$. Every trip from an old $x$ to the target and back returns a point at most $x$. From any one $x$ the possible returns are finite by downward closure on the target. Suppressing equal returns, the finitely branching descending argument finishes this simultaneous closure. Take the resulting sets for $U$ and $Y$. One can start all target seeds as old points or their images. The maximum of $Y$ is $e(\max U)$, since $P(y)\in U$ implies $y\le e(P(y))$. Closure under $P$ ensures that the finite adjoint is the true restriction. Thus both equations on the full maps restrict to all finite points. No extra first fixed point appears since all maps are restrictions, and the true minima are present.

Finally prove by induction on the ordinal bound $a\le\delta$ that every finite board induced from this fixed template at bound $a$ has a finite winning tree. At a choice $t<a$, the induction hypothesis at $t$ is a statement about the template and its finite restrictions. Transfer that statement by $j$. In the target, all finite boards on the image template at bound $j(t)$ have winning trees. The new board constructed above is such a board. Its finite set of ordinal labels belongs to the target, even though the two-board construction was performed in the source. The finite winning tree in the target works externally, since the game is checked on finite orders up to renumbering. There are only finitely many challenger choices. This gives the induction step, starting the game at $a=\delta$. We never assume that an arbitrary alternation of actual ultrapowers has a well-founded direct limit.

## 5. A ZFC construction with both copies and the prescribed disagreement

Here is my main attempt to eliminate the large cardinal. It proves $\mathcal D_0$. Even the entire word comparison on skipped points can be simulated by ordinal arithmetic if there is no requirement to transport the first common fixed points and intertwine the quotient everywhere.

### 5.1. Red ordinal substitutions

Work on the countable ordinals. Write $\varepsilon_\alpha$ for the increasing enumeration of fixed points of $\xi\mapsto\omega^\xi$. Take $r=\varepsilon_0$. For each $u>r$ choose a countable fixed point $\lambda_u$ of the epsilon enumeration above $u$, and an ordinal $\eta_u>\lambda_u$ such that $\varepsilon_{\eta_u}>u+u$. For definiteness take the first such choices.

Define $J^R_u$ by replacing each epsilon constant $\varepsilon_\alpha$ by $\varepsilon_{\eta_u+\alpha}$ in the recursive Cantor normal form of an ordinal, stopping the expansion at epsilon numbers. This is an increasing injection preserving ordinal addition, multiplication and successor. Indeed comparison of normal forms is lexicographic on their exponent/coefficient lists, an epsilon constant bounds exactly the expressions with all constants below it, and the rules for addition and multiplication of normal forms use just these comparisons, arithmetic on finite coefficients and the same operations on exponents. Equivalently one can verify preservation of $+$ and $\omega^x$ by induction on expressions, then multiplication by the usual normal-form expansion. Its first moved point is $r$, and its head lies above $\lambda_u$. Take its left adjoint $R_u$.

Choose a countable $b>r$ fixed by the epsilon enumeration such that the ordinals below $b$ form an elementary substructure of $(\omega_1,<,r,R)$, where $R$ names the red table as a single function of two variables, with dummy rows below the first index. Include the indexing functions $u\mapsto\eta_u,\lambda_u$ in the language. Such points form a club by closure under countably many Skolem functions and the normal enumeration. For $u<b$ we have $\eta_u<b$, so $\eta_u+b=b$ and $J^R_u(b)=b$. Likewise, for each $v\ge b$ the ordinal $\lambda_v$ is fixed by all red substitutions with index below $b$. There are cofinally many simultaneous fixed points $\tau$ of those substitutions below $\lambda_v$. For example use $\varepsilon_\alpha$ with $b<\alpha<\lambda_v$ additively indecomposable.

### 5.2. Blue injections with deliberately split fibres

For $t>b$ choose another such closure point $s>t$ and put $h=s+s$. At the red index $s$ we have $J^R_s(r)>h$. Use the following blue injection $G=J^B_t$. Fix everything below $b$. For $x=b+\alpha$ write $\alpha=\beta+m$ with $m$ finite and $\beta$ either zero or a nonzero limit, and put
$$
 G(b+\alpha)=
 \begin{cases}
    h+m & \beta=0,\\
    h+\omega\cdot(\beta+1)+m & \beta>0.
 \end{cases}
$$
It is strictly increasing, preserves successors above $b$, and jumps at every limit strictly above $b$. Let $B_t$ be its left adjoint. All board rules hold. All $G(x)$ for $x\ge b$ are strictly above $x$.

As before, start with finitely many indices and close under their folds. Prove existence of a winning tree by induction on the bound. When challenged, enlarge the old board in this ordinal template. For the injection take the relevant forward map restricted to the old extension $U$. In the prospective target, relabel a finite set of points by an increasing map $g$ satisfying
$$
                         g(e(x))=x\qquad(x\in U).
$$
Pull back the *same* template along $g$, closing under the finitely many target rows by inserting extra points with the requisite labels. This only inserts points below the greatest existing label. Since the chosen fold on the old side is closed on $U$, the adjunction on old inputs is correct. The endpoint equation is automatic in the pulled back table. The next bound $e(t)$ now has label $t$, a strict decrease.

For a red move, it suffices to assign increasing labels to $U\cup e[U]$ with the indicated inverse values, fixing labels below $r$. Points in the first gap can be put arbitrarily high below $r$. In any other gap that needs filling, if two consecutive prescribed labels are finitely far apart then the injection preserves that distance by successor preservation. If their distance is infinite there is room for any finite number of intervening points. This handles red moves.

### 5.3. Relabeling the blue gaps

For a blue move set $\lambda=\lambda_v$. The red trigger ensures $v<\lambda<\lambda\cdot b<t$, using $\lambda\cdot b<\varepsilon_{\eta_v}$. For $x\in X_{<b}$ use
$$
             d_x=\lambda\cdot(x+1),\qquad
             l_x=\sup_{\xi<d_x}G(\xi).
$$
The limit jumps guarantee the required strict gaps. Insert $s,h,d_x,l_x,G(d_x)$ into the old board and close under the old folds, adding the row at $s$. This gives $U$.

We now explain how to assign the labels in $Y_0=U\cup G[U]$.

1. Keep all labels below $b$. For the old points from $b$ up to but excluding $h$, use elementarity at $b$ to realize their finite ordered diagram of earlier red evaluations below $b$ over the fixed smaller labels. Specifically include the equations $R_z(y)=w$ used in the retention rule for $z<s$, $y\le s$ and the order of all these points. All outputs are at most $s$. The diagram has its original realization in $\omega_1$, so it has one below $b$. This gives all the required red agreements on that interval. The inverse labels imposed by $G$ below $h$ are precisely the original ones below $b$, so the prescriptions agree.
2. Give $G(x)$ label $x$. In addition give $l_x$ the label $Z(x)=\lambda\cdot x+\tau$, where $\tau$ is a common fixed point of the short red substitutions sufficiently high below $\lambda$. Since $U$ is finite, these labels can be placed strictly above all prescribed inverse labels below their respective $d_x$ and strictly below $d_x$, with arbitrarily much finite space on either side. This uses that each $d_x$ is the limit of $\lambda\cdot x+\tau$ over the indicated choices. Fill the remaining finite intervals in increasing order, using successor preservation as for the red move.
3. On the new labels use the same red and blue tables. The new blue mark is $h$ with label $b$. The old red row at $s$ sent $h$ to $r$. The new row at $s$ fixes $h$, since $g(s)<b$.

Each short red substitution commutes with both $x\mapsto\lambda\cdot(x+1)$ and $x\mapsto\lambda\cdot x+\tau$. Both are increasing. Apply the comparison with the forward maps as in §4.2 to get (2) simultaneously for every word. This finishes the induction for $\mathcal D_0$.

### 5.4. What the stronger game blocks

No blue move that uses this particular $G$ as its injection can satisfy $\mathcal D$. If the chosen fold has no fixed point above $b$ on the old extension the first-point test already fails. If it has one, (3) forces the injection to fix its first such point. But $G(x)>x$ for every $x\ge b$.

There is a tension here. A continuous translation from $b$ to $h$, with the unmodified tail simply shifted in order, can have fixed points. Its inverse has only one nonsingleton fibre, over $b$. It cannot provide the two old points $l_x,e(d_x)$ in a fibre over $d_x>v\ge b$. The replacement in §5.2 supplies all these gaps, even with all the multiplication tests, but forfeits (3).

This argument only excludes these strategies. In particular (3) alone is easy to accommodate by making jumps selectively. The challenge is to make the gaps compatible with *every* lifted generator on their entire fibres and with the first common fixed points for all previously formed subfamilies. One possible ZFC construction would put jumps only at ordinals of selected cofinalities in a larger regular ambient ordinal and try to realize each fibre simultaneously under the red substitutions. The elementary diagram argument of §5.3 only prescribes a finite list of red evaluations below the first jump. It does not solve this extension problem.

## 6. Audit against the project criteria

* **Specific relationship.** A single blue first moved point works at every requested reach for a fixed earlier family. Below an intervening boundary the earlier action survives. At the boundary there is a change. At cofinality equal to the blue critical point there is a second image inside a fibre. At sufficiently small cofinalities there is continuity. The finite question combines these effects. The two-branch theorem was the inspiration. I have not recovered the full theorem or an iteration tree from the finite rule.
* **What is elementary.** Each position consists of total elements of a familiar finite monoid. Arbitrarily long products can be tested without free choices of witnesses. The first common fixed point is an intrinsic feature of this action. The finite tree does not assign truth values, evaluate arbitrary predicates, close under set formation or approximate an elementary diagram of a proposed universe. The upper proofs use elementary embeddings and elementary substructures. The game has genuine extra structure in its choice of active rows and its two types of moves.
* **Comparison.** [Catalan monoids](https://docs.gap-system.org/pkg/semigroups/doc/chap7.html) and adjunctions of chains are standard. The closest project comparison is the multiple-reach game. That game copies partially filled increasing maps and preserves earlier actions. It admits a ZFC term construction. Here the chosen map is a total downward map, its quotient must work on skipped points, and first fixed points can preclude splitting. There is no order-invariant graph, least winning reply or predicate kernel. The word comparison in (2) quantifies just over compositions of the actual transformations. I have found no reference identifying the combined question, and make no priority claim.
* **Laver check.** Powers of every fold stabilize in at most the size of the chain. There is no application operation closed on the generators, and the proof uses neither left distributivity nor a long period. This rules out the immediate one-generator interpretation of LT. It gives no formal strict separation over a weak base.
* **First gap.** The block construction proves that a numerical gap count, a first disagreement and even two copies with the right product comparisons do not suffice. The fixed-point obstruction is local. It supplies no large-cardinal lower bound. The upper argument needs only two successive points with enough strength for a particular family. A lower bound specific to Woodin cardinals would be surprising without some way to generate more such families.

**Decision.** Retire $\mathcal D_0$. Treat $\mathcal D$ as a falsification target. Try to build the compatible fibres in ZFC before adding any new rule or investing in a reversal. If that succeeds, preserve the resulting finite simultaneous-lifting lemma and redirect. The project's goal of a simple statement plausibly independent of ZFC remains open.

Run `python3 check-woodin-folds.py` with assertions enabled. The script checks the complete example and additionally enumerates 133 small chain inclusions with expansive endpoint sections fixing 0 and the top, through target size seven, with a choice of first moved point. For each induced fold $p=q|_U$ it tests the lift $y\mapsto\min(y,e(p(q(y))))$. There were 91 passes of the first fixed-point test and 10 cases in which the section moved the first fixed point. The latter count measures just one cause of failure. The upper bounds are proof drafts and have not been formally or independently verified.
