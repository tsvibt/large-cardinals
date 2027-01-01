> **Provenance.** Imported 2026-12-31. Source: branch cardinals/two-history-copying, commit ca70cfa997c5, path jobs/2026-12-27-two-history-copying/ABBA-delay-obstruction.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, a few working words changed. Not peer reviewed.

# A sharp obstruction to moving BA

Supercompactness program · 27 December 2026 · Research proof draft  
Follows *Breaking ABBA with two normal measures* and *The full two-history table* · [Project criteria](../../../method/criteria.md)

## 1. What changed

I tried to realize $C_B(A,BA)=1$ while preserving the word order and the initial three rows. **There is an obstruction for a much larger class of pairs. There is also a sharp example if we relax one initial bit.** I do not have a decision for arbitrary incomparable normal measures.

In the previous construction a step could save an index or use a saved index to select a measure. Here each step may select its measure by **any function of the entire previous sample**, including samples from earlier selected measures. The lower levels may use normal measures on varying smaller cardinals. What remains essential is a common linear Mitchell order at each participating cardinal in the source model, and a finite number of steps.

Use ordinary composition with the rightmost letter acting first. For a word $u$ put $G_u$ equal to its composition, $x_u=G_u(\kappa)$ and $g_i=i\upharpoonright\rho$ on ordinals for $i=A,B$, where $\rho=(2^\kappa)^+$. Define
$$
 C_i(u,v)=[G_u(g_i)(x_v)>x_v].
$$
The order sought is the strict lexicographic order of the keys
$$
 K(B^{d_0}AB^{d_1}\cdots AB^{d_k})=(k,d_0,\ldots,d_k). \tag{K}
$$
All word points must be distinct. We use two sequences of bits,
$$
 P_r=C_B(B^r,A),\qquad Q_d=C_B(A,B^dA),\qquad r,d\ge1.
$$
In particular, the initial zero in question is $P_1=0$ and the change in question is $Q_1=1$.

**Theorem.** For the finite iterations in §2, assuming (K), the following hold.

1. The $P_r$ are a finite initial run of ones, of some length $t\ge0$, followed by zeros. Every $Q_d$ with $d>t$ is zero.
2. In fact, if $t=0$ then for *every* pair of words
   $$
   C_A(u,v)=[K(u)\le K(v)],\qquad C_B(u,v)=[u\text{ is a prefix of }v].
   $$
   Thus the initial zero and the point order suffice. No other initial rows are needed.
3. For each $t$ and each $S\subseteq\{1,\ldots,t\}$ there are examples with $P_r=[r\le t]$ and $Q_d=[d\in S]$. They use only measures on $\kappa$ in the source construction. Relative to one supercompact, the examples can be realized by pairs of incomparable normal measures on that same supercompact in a forcing extension.

For example one can have $P_1=P_2=P_3=1$ with $Q_1=Q_3=1$ and $Q_2=0$. All later bits in both sequences vanish. Already $t=1$ permits the desired $Q_1=1$ with the exact word order, at the cost of changing $P_1$.

The proof places many histories in one simultaneous comparison. A positive $Q_d$ has to use one of finitely many positions in the later history. The initial zero would let us use arbitrarily many different delays, giving a contradiction.

## 2. Class of embeddings and comparison rule

Work first in ZFC in the source model. Use normal nonprincipal measures. At each cardinal $\nu\le\kappa$ the measures used are pairwise Mitchell-comparable, ordered by $U\triangleleft W$ when $U\in M_W=\operatorname{Ult}(V,W)$. Order all steps first by cardinal, then by this order. A lower step has smaller priority. Equal priority means the same measure. This order is well-founded. At a fixed cardinal $\nu$ the ordinal $j_U(\nu)$ strictly increases with the Mitchell order. Indeed $M_W$ computes the lower image correctly by closure, and internally it is below the inaccessible $j_W(\nu)$ by counting functions.

Each of $A,B$ is given by a nonempty finite string of nested almost-everywhere quantifiers. Start on $\kappa$. At a node use a normal measure on some $\nu\le\kappa$, and choose the next measure as a function of the whole path of samples so far. The next cardinal must be **above the last sample** almost everywhere. Concatenating strings starts a fresh copy of the next string. A string gives one ultrafilter on its paths by nesting the quantifiers, outermost first. It acts by the corresponding ultrapower. We use full strings as maps even when some of their terminal steps are on small cardinals.

For any suffix starting on $\nu$, its ultrafilter has critical point $\nu$. Indeed for a family of size $\eta<\nu$, first restrict the initial draw to be greater than $\eta$. Later draws continue to increase almost everywhere, and the later measures then have completeness greater than $\eta$. Finite induction proves $\nu$-completeness, and projection to the first draw gives the reverse bound. The target is closed under $\nu$-sequences by the usual common-seed representation. All path domains have size at most $\kappa$, so the maps fix $\rho$ by counting below $\rho$ and continuity there.

Writing $J_R$ for a string or suffix with previous draws fixed, the basic formula at a head measure $U$ is
$$
 J_R(X)=[i\mapsto J_{R_i}(X)]_U ,
$$
where $R_i$ is the rest after sampling $i$. This holds on sets by currying representatives. The classes of families of elements in the section ultrapowers form a transitive submodel of $M_U$, so the ordinal and graph calculations use the same collapse. In particular concatenation of fresh strings acts by ordinary composition.

### What can be held fixed

Call an argument $X$ invariant here if every normal ultrapower at a cardinal strictly below $\kappa$ fixes it. We use $\kappa$, bounded ordinal graphs $g_i$, and their ordinary word images. The small maps fix $\kappa$ by inaccessibility. A small normal map $e$ at $\lambda$ commutes with any map $J$ here of critical point greater than $\lambda$. The larger map fixes the smaller measure and its target has all functions on $\lambda$ needed for the internal small ultrapower. For $J$ of critical point $\kappa$ the ordinal graph $g$ is itself fixed by $e$. Write $\xi<\rho$ as $e(h)(\lambda)$ for $h:\lambda\to\rho$. Since $g\circ h=J(h)$,
$$
 e(g)(\xi)=e(J(h))(\lambda)=J(e(h))(\lambda)=J(\xi).
$$
Commutation now gives invariance of the word images. It also gives invariance of a suffix value under any smaller normal map below both $\kappa$ and the first cardinal of the suffix, if the original argument was invariant.

**Absorption.** If $U$ is below the pending measure $W$ of a suffix $R$, then
$$
 j_U(J_R(X))=J_R(X) \tag{1}
$$
for invariant $X$. Different cardinals follow from commutation. At the same cardinal $\nu$, represent $U$ in $M_W$ by $U_i$ normal on $i$ almost everywhere, using the seed $\nu$. For almost every $i$, the next cardinal in $R_i$, if present, exceeds $i$. Hence $j_{U_i}$ fixes $J_{R_i}(X)$ by the preceding paragraph. By Łoś the internal $U$-ultrapower fixes $J_R(X)$. Closure under $\nu$-sequences gives the external equality. The restriction on the next cardinal is important here.

In comparing strings acting on invariant arguments we can delete a terminal stretch consisting entirely of steps on cardinals below $\kappa$. These steps fix the argument by backwards induction. The positions of the $\kappa$ steps have a fixed pattern almost everywhere, since the length is finite and a single ultrafilter decides the pattern. Take this pattern throughout. In particular we may work with histories ending in a $\kappa$ step. **This trimming is only for invariant arguments.** In a test of $B$ on an arbitrary residual point we keep the actual $B$.

### The simultaneous scan

Run any finite list of histories. At each stage sample from the least pending measure and advance all histories with that measure, giving them the same sample. Stop advancing a finished history. Statements about the scan are up to its nested measure-one quantifiers. Every sublist sees its own scan when irrelevant events are omitted. To prove this, induct on total remaining length. An event advancing none of the selected histories has no effect on their conditional data. An event advancing one of them is exactly the next required event for the sublist. This also proves that any predetermined finite list of almost-sure pair comparisons can be used in a single run.

For a pair, when one measure is lower, the other value is fixed by that lower map by (1). In the lower ultrapower represent the latter by the constant family. Equal heads use the same draw on both sides. This proves the following rules by induction, using preservation of evaluation for tests on graphs.

* The first history to finish has the smaller point. Ties give equality. An unfinished suffix ending on $\kappa$ moves $\kappa$, as is seen by backwards induction from its last step.
* If two points are equal, the same histories give equal images of **every invariant argument**. The simultaneous finish that witnesses equality of points also witnesses equality on such arguments.
* If graph history $u$ finishes first and $R$ remains of the point history $v$, then $C_B(u,v)=1$ exactly when $B(J_R(\kappa))>J_R(\kappa)$ almost everywhere. Likewise appending fresh letters to the finished side continues the comparison against $R$.

In the last rule the remaining string depends on the actual previous draws. A measure-one conclusion about it means a conclusion for almost every such prefix of the scan. We do not substitute arbitrary typical values chosen separately for the two sides.

## 3. Two lemmas about the last high step

Call a pending measure **high** if a fresh run of the whole letter $B$ uses only strictly smaller measures almost everywhere. Call the other measures low. This defines a final segment of the priority order. Almost surely $B$ uses only low steps. If the high segment is nonempty this follows by using its least member, and otherwise it is automatic. Every high step is on $\kappa$ since $B$ starts there. In particular trimming terminal small steps of a $B$ block does not change the high cut. These definitions also work after the pending measure has been selected from an earlier part of a scan.

**Lemma 1.** If the first step of $R$ is high then $B$ fixes $J_R(\kappa)$. If an entire residual string of length at most $l$ has only low steps almost everywhere, it finishes before $B^{l+1}$ in comparison.

For the first assertion each step of $B$ fixes this point by (1), hence so does the whole string by backwards induction. For the second, each fresh $B$ forces at least one step of the other string to be consumed unless that string is finished. Otherwise a whole copy of $B$ would have run strictly below its pending low measure. The low definition and the ultrafilter property rule that out. The same proof works conditionally whenever we reach the start of another $B$.

Say $u$ is separated below $v$ if $x_{uB^n}<x_v$ for every finite $n$. Under (K) this holds whenever $u$ comes first and the two words are prefix-incomparable. It also holds for each pair in the sequence $A,BA,B^2A,\ldots$ in increasing index order. In such comparisons the later history still has a high step left after the earlier one ends, by Lemma 1. Indeed otherwise a bounded number of appended $B$'s would suffice. The event of having a high step in the remainder is decided by the conditional ultrafilter. One may use the length of $v$ in steps plus one as a uniform bound. In particular $A$ has at least one high step, by applying the same observation to the empty word and $A$.

**Lemma 2 (coincidence).** Suppose $u$ is separated below $v$, has a high step, and $C_B(u,v)=1$. The last high step of $u$ must be sampled simultaneously with a high step of $v$ **strictly before** the last high step of $v$.

At the moment the last high step of $u$ is consumed, the other side is still present. Its pending measure is at least as high in priority. If it were strictly higher it would remain pending throughout all remaining low steps of $u$. Then the residual point would be fixed by $B$ by Lemma 1. So the steps must tie. A further high step of $v$ must remain by separation. This proves the lemma.

**Counting consequence.** In a simultaneous scan, suppose $u_1,\ldots,u_k$ are pairwise separated in that order, all separated below $v$, and each has a high step. Their last high steps occur at distinct times because the later one is still outstanding when the earlier history ends. If each $C_B(u_i,v)=1$, those times must use $k$ distinct nonfinal high steps of $v$. In particular, if $A$ has $h$ high steps almost everywhere, then
$$
 \left|\{d\ge1:Q_d=1\}\right|\le h-1. \tag{2}
$$
For any finite list of such $d$, take $N$ at least their maximum, set $u_d=B^{N-d}A$ and $v=B^NA$, and cancel the common prefix in each graph test. There are exactly $h$ high steps in $v$. The same argument will apply with longer words in place of $A$.

## 4. Why the initial zero matters

We need one extra fact. For a residual string $R$ ending on $\kappa$ and invariant $X$,
$$
 B(J_R(\kappa))=J_R(\kappa)
 \quad\Longrightarrow\quad
 B(J_R(X))=J_R(X). \tag{3}
$$

If $R$ starts on $\kappa$, compare the two strings $BR$ and $R$. The point equality gives equality on invariant arguments by the simultaneous finish rule. If $R$ begins with a measure $U$ on $\nu<\kappa$, the fresh $B$ fixes $U$ and $\nu$, so
$$
 B([i\mapsto z_i]_U)=[i\mapsto B(z_i)]_U .
$$
This is elementarity and correctness of the small ultrapower in the target of $B$. Therefore the hypothesis descends to almost all immediate suffixes. Induct on the number of steps before the first $\kappa$ step and reassemble the conclusion. This argument avoids prepending a fresh $\kappa$ draw directly to a residual small draw whose cardinal might be too low.

**Delay invariance.** If $P_r=0$, then for any words $p,q$, either column $i$, and $d\ge r$, both
$$
 C_i(Ap,B^d q),\qquad C_i(B^d q,Ap)
$$
are unchanged on increasing $d$ beyond $r$.

Indeed run $A$ against $B^r$. By (K), $B^r$ ends first. If $R$ is left of $A$, $P_r=0$ says exactly that $B$ fixes $J_R(\kappa)$ almost everywhere. For the first displayed test take $X=G_p(g_i)$ in (3). For the second take $X=x_p$. Each residual value is fixed, so the extra $B$'s on the other side can be removed by applying preservation of evaluation, also preserving equality and order. In this argument histories use the trimmed strings. Acting on invariant $X$ before the scan gives the same result with the untrimmed strings. Extra $B$'s on the side that has finished are ordinary full embeddings.

In particular $P_r=0$ implies $P_d=0$ for every $d\ge r$. There is some zero, since after at most the length of $A$ plus one fresh $B$'s, $A$ is waiting at its first high step. All additional $B$'s run strictly below it. The $Q_d$ are constant from the first zero of $P$ onwards by delay invariance. By (2) that constant must be zero. This proves claim 1.

**The full prefix result.** Assume $P_1=0$. The $A$ column follows already from the order. The copied graph $G_u(g_A)$ has critical point $x_u$ and carries $x_{uA^n}$ to $x_{uA^{n+1}}$. These points eventually exceed any word point by (K). Thus every word point at least $x_u$ moves. The original $B$ moves every word point by (K), so a graph word that is a prefix of the point word always gives a one. A graph word later in the order gives zero by its critical point.

Cancel the common prefix of a remaining pair. The words are now incomparable, and the graph word comes first. Thus it is separated below the point word. If the graph word consists of $B$'s alone, the point starts with $A$. The preceding residual argument for $r=1$ shows that $C_B(B,Aq)=0$ for every $q$, and delay invariance handles more $B$'s.

Otherwise write the words, in their respective orientations, as $Ap$ and $B^dAq$ for $d\ge1$. Suppose the bit is one. By delay invariance it is one for every such $d$.

* If the graph word is $Ap$, compare the graph histories $B^jAp$ for $0\le j<N$ against the one point history $B^NAq$.
* If the graph word is $B^dAq$, compare the graph histories $B^jAq$ for $1\le j\le N$ against the one point history $Ap$.

In each case the graph histories are pairwise separated in increasing order of $j$. Every one is separated below the chosen point history, by (K), prefix cancellation and the positive bits. All have a high step. In both cases the number of high steps of the point history is bounded independently of $N$, since no $B$ has a high step. The counting consequence of Lemma 2 gives a contradiction. This proves claim 2.

## 5. Sharp examples with two chains of saved measures

Fix $m=t+1$ and $S\subseteq\{1,\ldots,m-1\}$. On one $\kappa$ take a strictly increasing Mitchell chain in three parts,
$$
 (L_i:i<\kappa)\quad\triangleleft\quad D\quad\triangleleft\quad(H_i:i<\kappa).
$$
The symbols here denote measures, and both indexed parts are increasing. Use the same symbols for their ordinal maps when discussing comparisons. Put $B=j_D$. Form $A$ by the following nested quantifiers, listed outermost first.

1. Make $m$ draws by $D$, saving $x_1,\ldots,x_m$ as local sample names in this section.
2. For $j=1,\ldots,m$ use $H_{x_j}$. Immediately after that step, if $m-j\in S$, make one more draw by $D$ and save $y_j$.
3. Use the measures $L_{y_j}$ for the saved $y_j$ in **decreasing** order of $j$.

Only $D$ samples need names. The other quantifiers still sample from their indicated measures. The previous one-chain schedules only referred to measures above the base $D$. Here an extra sample can be used below it, after the high comparisons have finished.

For the smallest example with the desired changed bit take $m=2$, $S=\{1\}$. The six measures along a branch are
$$
 D,\ D,\ H_{x_1},\ D,\ H_{x_2},\ L_{y_1}.
$$
For $m=4$, $S=\{1,3\}$, they are
$$
 D,\ D,\ D,\ D,\ H_{x_1},\ D,\ H_{x_2},\ H_{x_3},\ D,\ H_{x_4},\ L_{y_3},\ L_{y_1}.
$$

### The order works for every choice of slots

In the simultaneous scan of $A$ and $B^d A$, the two initial runs of $D$ have lengths $m$ and $m+d$. Every such draw is consumed before any high measure, since $D$ is lower. In terms of the resulting $m+d$ ordered samples, the high measures on the two sides refer respectively to positions
$$
 1,\ldots,m\qquad\text{and}\qquad d+1,\ldots,d+m.
$$
Thus equal positions in the overlap meet simultaneously. All intervening extra draws run before the next pending high comparison. The left final low measures also run before a pending $D$ or high measure. In particular at least one high measure remains on the right when the left ends.

We check the inequalities on all ordinary orbit points, so the argument also orders words with a common prefix. Let $z$ be such a point moved by $B$. Every high normal map moves $z$ by absorption, since $B$ fixes its image of $z$. Every residual string beginning with $D$ or a high measure therefore moves $z$, by monotonicity of the suffix maps. In the scan of $B^n$ against $A$, the latter has such a head left when the former ends. In the scan of $AB^n$ against $BA$, the preceding overlap calculation leaves at least one high measure on the right. If there is an extra pending $D$ after the last tied high, the appended $B$'s either leave it pending or consume it and face a high measure. In either case the right moves $z$. Hence
$$
 B^n(z)<A(z),\qquad AB^n(z)<BA(z)\quad(n\ge0). \tag{4}
$$
Strict comparisons pass back through the scan by Łoś. The case $n=0$ of the second inequality proves that $A(z)$ is moved by $B$, and strict increase gives the same for $B(z)$. Induction starts at $\kappa$.

By (4), words with $k$ copies of $A$ and $n$ copies of $B$ have value at most $B^n A^k(\kappa)<A^{k+1}(\kappa)$, by successively moving $B$'s to the left. For equal $A$ counts cancel a common prefix. With $r$ copies of $A$ remaining, a word starting with $A$ has value at most $AB^n A^{r-1}(\kappa)<BA^r(\kappa)$, while a word starting with $B$ has at least this latter value. A proper extension is larger. This proves (K).

### Reading the two sequences

For $P_r$ the history $B^r$ consumes the first $r$ draws of $A$ if $r<m$. The remaining string $R$ starts with $m-r$ fresh draws followed by the high list, whose first $r$ indices are already fixed. Compare $R$ with $BR$. The fixed high prefix agrees, and any extra draws between those fixed steps agree. The largest high index on the right comes from one later fresh draw than the largest one on the left. The same overlap comparison leaves that final high pending on the right, so $B$ moves the residual point. For $r\ge m$ the first high measure is waiting when $B^r$ ends, giving zero. Thus $P_r=[r<m]$.

For $Q_d$ with $1\le d<m$ the last left high step ties with right high step $j=m-d$. On exhaustion of the left side, the right is at the optional draw after that step if present, otherwise at the next high step. For $d\ge m$ there is no overlap and a high step is waiting. In the high case the answer is zero. In the optional-draw case the residual point is
$$
 z=[y\mapsto f(y)]_D,\qquad y=y_j .
$$
Each $f(y)$ is fixed by $B$ because its first step is high. Moreover $f$ is strictly increasing on a tail of $\kappa$. To see this, hold all later sample choices common for comparing $y<y'$. The later high and optional measures and all later-index low measures are the same on the two sides. The comparison reduces to $L_y(w)<L_{y'}(w)$, where $w$ is the image of $\kappa$ by the older low measures. Beyond the finitely many older indices, $w<L_{y'}(\kappa)$ by absorption, so
$$
 L_y(w)< L_y L_{y'}(\kappa)=L_{y'}(\kappa)\le L_{y'}(w).
$$
This is why the low indices are used in reverse order.

Modify $f$ on a bounded initial interval if needed. Since $B$ fixes its entries, $B(f)\upharpoonright\kappa=f$ and $B^2(f)\upharpoonright B(\kappa)=B(f)$. Normality and tail increase give
$$
 z=B(f)(\kappa)=B^2(f)(\kappa)<B^2(f)(B(\kappa))=B(z).
$$
Thus $Q_d=[d\in S]$. When all $m-1$ slots are selected, the bound (2) is attained with exactly $m$ high steps.

### Making the examples normal

The two ground ultrafilters act on finite powers of $\kappa$, hence can be coded on $\kappa$. Under $2^\kappa=\kappa^+$, [Woodin's Fast Function Theorem 1.5, as given by Hamkins](https://arxiv.org/pdf/math/9808012#page=7), lets each ground ultrapower lift in one fast function extension to an ultrapower by a normal measure. Choose the image of the fast function at $\kappa$ separately in each target to recover the old seed. Restriction to ground sets is preserved, so all the bounded ordinal graphs, their copied images and the tested ordinals agree with the calculation above. The same extension works for all the finitely specified examples. The two lifted measures are incomparable, since either comparison would force absorption at $\kappa$, contradicting (K).

For an upper hypothesis use one supercompact. As in the earlier construction, one may first prepare indestructibility and collapse the size of the power set of $\kappa$ to $\kappa^+$ using $<\kappa^+$-closed partial functions. [Hamkins's preparation and Fast Function Theorem 1.8](https://arxiv.org/pdf/math/9808012) give the preservation steps. To get the longer chain, at each stage below $\kappa+1+\kappa$ anticipate the previous sequence by a [supercompact Laver function](https://arxiv.org/pdf/math/0211419#page=7). In the factor through the derived normal measure on $\kappa$ the factor map fixes $\kappa$, every subset of $\kappa$, and all families of subsets of $\kappa$ in its domain, since both targets have the full power set. It fixes every ordinal below $\kappa^+$ as well, by coding well-orders on $\kappa$. Thus the whole previous sequence, now possibly of length at least $\kappa$ but below $\kappa^+$, belongs to the normal ultrapower. This supplies the required comparisons.

## 6. How far the obstruction reaches

The histories in §2 include finite internal iterations of normal measures with strictly increasing critical points, provided the whole embedding is generated by a $\kappa$-complete ultrafilter on $\kappa$ with critical point $\kappa$ and the relevant source measures are linearly ordered at each cardinal. Here is the translation.

At stage $i$ write $j_{0i}$ for the map so far and $\delta_i$ for the next critical point. We have $\delta_i\le j_{0i}(\kappa)$. Otherwise the entire tail fixes $j_{0i}(\kappa)$ and all ordinals below it. The final generating seed below the final image of $\kappa$ would belong to the range of this nontrivial tail. Every final element is obtained by evaluating an image function at the seed, so the tail would be onto, a contradiction. Equality in this inequality is permitted.

Unfold each next measure as a function of the earlier samples. Its cardinal is at most $\kappa$ pointwise almost everywhere by the bound just proved. In the preceding ultrapower the last sample represents the preceding critical point by normality. The strict increase of critical points consequently says that the new cardinal lies above the last sample almost everywhere. This gives precisely the hypothesis in §2. The starting cardinal is $\kappa$.

For context, see [Benhamou and Goldberg, *Applications of the Magidor Iteration to Ultrafilter Theory*, §5.1, Definitions 5.1–5.2 and Theorem 5.3](https://math.berkeley.edu/~goldberg/Papers/ApplicationsMagidorIteration.pdf#page=23), and [Goldberg, *The Ultrapower Axiom*, §5.3, Theorem 5.3.16 and Proposition 5.3.17](https://math.berkeley.edu/~goldberg/Papers/UABook.pdf#page=131). Under UA with no $\mu$-measurable cardinals, these finite decompositions and linearity are available. Thus **lifting arbitrary ground ultrafilters on $\kappa$ from such a source with their ordinal graphs preserved cannot give the desired deviation**. This does not assume UA in the final model. It also does not place a supercompact in a source with no $\mu$-measurable cardinals. The direct finite-chain argument is the one applicable to the particular examples from a supercompact.

Another way to use §4 is as two separate tests of a proposed counterexample outside the family. For any pair of embeddings with (K) define $h=A(g_B)$, $x=A(\kappa)$ and $y_j=B^j(x)$. Then $Q_j$ asks whether $h$ moves $y_j$. If $P_1=0$ and $Q_1=1$, at least one of the following must happen.

* **A change on the orbit.** There is a least $d>1$ with $h(y_d)=y_d$. The first place it changes from movement to nonmovement violates the delay-invariance conclusion of §4.
* **Unboundedly many simultaneous movements.** For every $N$, the point $y_N$ is moved by all $B^j(h)$ for $0\le j<N$, by cancellation. Their critical points are the distinct $y_j$. Moreover every finite iterate of $B^j(h)$ from $y_j$ lies strictly below $y_{j+1}$ by (K). This violates every fixed finite bound of the form (2).

The second possibility uses internal copied graphs. One cannot simply invoke a finiteness theorem for external normal measures at different measurable cardinals. Here the targets differ, and the tested point $y_N$ also varies with $N$.

## 7. Finite statement and checks

A standalone finite version uses strings of draws and references. A draw $D$ creates a new numbered index. A symbol $L_i$ or $H_i$ uses the $i$th earlier draw. Order symbols by $L_i<D<H_j$ for all $i,j$, and within each letter by increasing index. When concatenating complete strings, shift the draw numbers of the second one to fresh numbers.

Compare two strings by emitting the lower pending symbol, advancing both on a tie. Draws that tie receive the same new common number. Translate all references to the common numbers. The earlier finish is smaller, and a simultaneous finish is equality. For an insertion $I(s,c,t)$ make this comparison of $s$ on the left and $t$ on the right. Keep the emitted string up to the first finish. If the left has finished, append $c$ with fresh numbers followed by the unread right suffix, retaining its references to earlier common draws. If only the right has finished, return the emitted string. A test bit says whether $I(s,c,t)$ compares strictly above $t$.

Here is a finite question with no set-theoretic input. Given $N\ge1$, let $B=D$ and let $A$ be any nonempty string in this alphabet. Require the order (K) on histories through length $N+1$. Which pairs of $N$-bit strings $(P,Q)$ can these insertions give? In this question the $P_r,Q_d$ use the same formulas as in §1, with tests computed by insertion.

**Exact answer.** The possible pairs are exactly an initial run of $t$ ones in $P$ followed by zeros, with arbitrary $Q$ supported on those first $t$ positions. Thus the number of pairs is $2^{N+1}-1$. There is no condition here on the order of longer histories. The witnesses in §5 with $m=t+1$ have length at most $4t+2$ symbols.

Here is a finite proof of the converse. Several elementary features of the scan are worth making explicit.

* A simultaneous run projects to any sublist, since skipped events merely renumber draws by an increasing map. In particular equality of finishes is transitive. Concatenating a common fresh suffix to tied finishes preserves the tie.
* Write $R$ for a remaining string that can also reference already numbered draws. A delayed copy $DR$ cannot finish before $R$. At every position the corresponding step of the delayed copy occurs no earlier. Indeed it starts later or at the same time, and, whenever it catches up, its next priority is at least that of the original, since its corresponding earlier draws occurred no sooner. This inducts on positions.
* When a graph has finished first, inserting $D$ changes the point precisely when $DR$ finishes later than $R$ for the unread point suffix $R$. To see this, first keep the emitted prefix and finish the point alone without insertion. The result ties the original point. Each extra event belonging only to the graph preceded a strictly higher pending point symbol, so the original point waits through that event in the comparison. Each shared or point-only event then ties its original. Inserting $D$ now amounts to comparing the two suffixes after the same emitted prefix. This proves the test, including the case of simultaneous finish with $R$ empty. If $R$ starts high, an added $D$ simply disappears before its first step.
* In such a test one can replace the graph history by one with a tied finish. Run both against the point simultaneously. They stop at the same time with the same remaining point suffix, up to increasing renumbering. One can also replace a point history by a tied one when testing with the same earlier graph. The two point suffixes then finish together, and so do those same suffixes with a common fresh $D$ prepended. Thus the strict comparison is the same. These assertions apply with fixed references to earlier draws.

Here is a useful stronger separation fact for **closed** strings $T$, meaning that each reference is to a draw of $T$ itself. Suppose two copies of $T$ run in the same scan, possibly following different prefixes, with the first draw of the first copy strictly earlier. Then every corresponding draw in the first copy occurs strictly earlier. Between a pair of successive draws all references use draws already compared. Their priorities are therefore strictly lower at the corresponding positions of the first copy. The first copy must take each such reference strictly earlier, by induction on the positions. To check the next draw, look at the last non-low symbol before it, which is either a draw or a high reference. The first copy takes that symbol strictly earlier. Its trailing low references must clear before the second copy takes that non-low symbol, and its next draw occurs no later than that event. Thus this next draw also precedes its counterpart strictly.

If $T$ contains a high reference, the largest priority used by the second copy now strictly exceeds every priority of the first. So the first copy finishes with a high step of the second still outstanding. Even appending arbitrarily many draws to the first cannot reverse the comparison. Without high references the strict lead at the last draw already suffices for a strictly earlier finish, since trailing lows precede a waiting draw. In particular $T<D^dT$ for $d>0$.

This also verifies (K) by finite means for any closed $A$ with a high symbol. Compare $D^n v$ with $A v$, and $A D^n v$ with $D A v$ for an arbitrary common word suffix $v$. With empty suffix, in each comparison a high step is still pending on the right when the left ends, by the preceding fact or simply by the priority of draws. With a nonempty suffix, its first draw on the left therefore precedes its counterpart on the right strictly. Apply the fact to $v$. This gives the two finite analogues of (4), so the same word-order proof works.

For the witnesses in §5 the readings also have direct finite proofs. In the optional-draw case of $Q_d$, the extra draw in $DR$ delays the first draw of $R$ by one position. All remaining high labels of $R$ refer to already shared draws. The two runs tie on these high symbols and on all intervening subsequent draws. The lower references to the subsequent draws also tie, until the final low reference to the first draw of $R$. There the delayed side is strictly higher. Without the optional draw a high symbol waits and the result is a tie. The $P_r$ calculation is exactly the high-index overlap argument in §5.

If $A$ has no high reference, $A>B^{N+1}$ forces at least $N+1$ draws in $A$. For $r\le N$ the residual after $D^r$ finishes still contains a draw and no high reference. Inserting an extra draw strictly increases its draw count, so every $P_r$ is one. This suffices for the converse in this case.

If $A$ has a high reference, $D^r$ always finishes before $A$. The histories $D^jA$ are separated in increasing order of $j$ even under arbitrary extra final draws by the preceding separation fact and prefix cancellation. The last-high counting proof of (2) now works literally with the symbols. A positive test cannot leave a high symbol pending, and an unfinished suffix must still contain a high symbol by separation. Consequently only finitely many delays are positive.

If $P_r=0$, after $D^r$ finishes against $A$ the residual $R$ ties $DR$, hence also $D^kR$ for each $k$. For $P_{r+k}$ compare the extra $D^k$ against $R$, equivalently against $D^kR$. Cancelling leaves the zero test of $D$ inserted before $R$. For $Q_{r+k}$ the remaining graph history $R$ tests $D^kA$. Replace that graph history by $D^kR$ and cancel $D^k$. The answer is $Q_r$ for every $k$, hence zero by finiteness. This proves the asserted finite answer. All these scan arguments and the witness calculations use finite induction in PA.

**Computations.** Run the companion checker with Python 3.10 or later and assertions enabled. It performs the two actual scans, for insertion and for comparison of its output. For example $m=2$ with its one slot selected is the signed string $(0,0,1,0,2,-3)$ in the code.

| Check | Passed |
|---|---:|
| All slot choices for $1\le m\le10$ | 1,023 families |
| $P$ bits through $m+3$ | 12,286 |
| $Q$ bits through $m+3$ | 12,286 |
| All point-word comparisons through length 5 for $m\le6$ | 123,039 |
| Initial graph probes with suffixes through length 5 for $m\le6$ | 15,876 |
| Simultaneous saturation of the last-high bound, $1\le t\le100$ | 100 |

I also enumerated all 12,159 nonempty signed strings through seven symbols. For the 11,004 containing a high step, the checker tested 194,318 individual bits for the initial-run condition, containment of the delay support, and the counting bound. The computation checks these finite families. It does not verify arbitrary adaptive iterations, forcing or the general theorem.

**Prior work and decision.** I checked the earlier ABBA construction and table, the project archive, and literature on finite normal iterations, the internal relation, ultrapower products and uniqueness of embeddings. The finite iteration representation is prior work. The new argument here uses the shared scan to count distinct last high steps and the lower chain to keep a chosen intervening draw visible. I found no exact previous statement in the material checked. Priority is open.

**Redirect away from longer finite iterations of a common ordered source.** Their exact delay patterns have an elementary construction and obstruction. This gives no consistency or soundness lower bound and no comparison with LT over a weak base. The outstanding set-theoretic question is the unrestricted implication $(K)+P_1=0\Rightarrow Q_1=0$. A useful next test is whether support can change between $BA$ and $B^2A$ for a pair with $P_1=0$ whose restrictions have no common finite normal iteration representation. Even a failure there would still need an independently motivated finite principle.

