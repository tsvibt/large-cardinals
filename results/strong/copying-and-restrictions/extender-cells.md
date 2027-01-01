> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/extender-cells.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Copying a cell of an extender table

26 December 2026 · Research note · Proofs for review

**Play any filled cell $u(x)=y$. Copy the table by $u$, retaining a shorter piece of the original. The next input must be below $y$.**

The row and the input are independent choices. This lets a player use the row to make room for a new calculation while the input carries the old calculation. The same table operation does both jobs. There is no extra score, coloring, search procedure, or program supplied as an instance.

Write $G$ for the principle below, and $G_0$ for its static control. My bounds are

$$
\mathsf{ZFC}\vdash G,\qquad
\mathsf{PA}\vdash G\ \longrightarrow
\bigl(G_0\land\operatorname{Con}(\mathsf{PA}+G_0)\bigr).
$$

Thus the copy operation gives a strict increase over this control, assuming the latter theory consistent. The first bound rules out calibrating $G$ at a strong cardinal. I include the direct strong-cardinal construction because it identifies exactly what the finite rule retains and what the ZFC construction manages to imitate. The arithmetic arguments use ordinary proof theory. None of the proofs have been machine formalized.

The related [splitting-rows.md](splitting-rows.md) uses the same intervals and table laws. Its player descends in transported **row addresses**. Here the player descends in transported **inputs**, with complete freedom to select the transporting row. Section 3 also supplies a ZFC upper bound for the two-coordinate row question in that draft. I make no priority claim or claim of equivalence between the two games.

## 1. The finite statement

Use a finite linearly ordered alphabet $A$. Mark disjoint nonempty blocks $[p,r)$, with $r$ strictly less than the start of the next block. Endpoints are letters, except that the last right endpoint may be $\infty$. Call letters in a block active. A row is addressed by $u=(a,b)$ for active $a$ and any $b\le a$. Order addresses lexicographically. Write $p_u$ for the start of the block of $a$.

A registered row is a partial unary function on letters. Its head $h_u=u(p_u)$ must be written at registration. Require these laws wherever the indicated entries have been written.

* Each row increases strictly, $u(x)\ge x$, $u(x)=x$ for $x<p_u$, and $h_u>a$.
* If $u<v$, then $h_u<h_v$ and $u(h_v)=h_v$. Within a block also require $u(x)\le v(x)$.
* A row fixes the starts of all later blocks. Rows in different blocks commute.

A **fill** writes every permitted row and cell on the alphabet at the start of the fill, retaining earlier data. Insert letters anywhere in the order as needed for answers. Only outputs may be added. Newly inserted letters become available as inputs and indices at the next fill. Keep the endpoints.

Start at size $n\ge1$ with one letter $p$, block $[p,\infty)$, no entries and no bound. Repeat three steps.

1. The keeper performs $n$ fills. The player chooses any written $u(x)=y$ with $x$ strictly below the bound if there is one. If there is no legal choice, the keeper wins.
2. Temporarily complete $u=(a,b)$ on the current alphabet $A$, checking the laws. Put $e(t)=u(t)$ for $t\in A$. The new alphabet is $A\cup e[A]$, and $e(\infty)=\infty$.
3. Take the table **before** temporary completion and copy every letter in it by $e$, including all endpoints. For example, $[c,d](t)=s$ becomes
   $$
   [e(c),e(d)](e(t))=e(s).
   $$
   Also retain the old interval $[p_u,a)$ if nonempty and all previously written rows with first coordinate $<a$, on all their old inputs. Blocks earlier than $p_u$ already have their endpoints fixed. Discard remaining old entries. Keep all letters. Require agreement and the laws on the combined table. The bound for the next turn is **$y=e(x)$**, used just once, without applying $e$ again.

Failure to give a required response loses. The new lower interval ends at $a<h_u=e(p_u)$, leaving a strict gap.

**$G$ says that for each $n$ the keeper has a finite winning tree.** At a keeper node record one response. At a player node include every legal choice. An $m$-letter fill adds at most $m^3$ letters, and completion adds at most $m$. Renumber in increasing order and record the inclusions. Checking a proposed finite tree is primitive recursive, so this is a single $\Pi^0_2$ sentence.

For **$G_0$**, use exactly the same fills and choices. Omit steps 2 and 3 and take the next bound to be $x$. This is descent in the original alphabet, as opposed to descent after transporting the input. Keeping $y$ as bound while deleting transport would allow a player to repeat the same moving cell forever.

**A shorter version.** For the simplest statement keep the same moves but reduce the table laws to just these two.

1. Rows increase strictly, fix everything below their block start, and have $h_{(a,b)}>a$.
2. In the same block, $u<v$ implies $h_u<h_v$ and $u(h_v)=h_v$ wherever written.

The stated upper and lower bounds hold unchanged for this version and its corresponding static control. The two realizations satisfy even the extra laws, while the arithmetic proof uses only these two. This is a simplification of the statement with the same bounds, without a claim of equivalence.

## 2. Why a strong cardinal gives this rule

A row comes from a restriction of a common extender. When we use that restriction, its target contains both the shorter original restrictions and an image of the whole system. The shorter restrictions still know how to act on previously named ordinals, even high ones. This is the reason for the two parts of step 3.

### Obtaining a list

Let $\kappa$ be strong. Take a strong limit cardinal $B$ of cofinality $\kappa^+$ with $B$ many beth fixed points of cofinality $\kappa^+$ below it. For example, iterate for $\kappa^+$ steps, at each successor going above the current ordinal $\gamma$ and above the first $\gamma+1$ such points, and take suprema at limits. The lexicographic order of all $(a,b)$ with $\kappa\le a<B$, $b\le a$ has type $B$, since every proper initial segment has cardinality less than $B$.

Choose one such fixed point $\theta_u$ per address, increasing, above $a$ and all earlier $\theta_v^+$. Leave space for the whole earlier sequence of codes to have rank below $\theta_u$. For example use the point of index $\omega\cdot(\xi+1)$ in the eligible list at address number $\xi$, using codes of rank below $\theta_v+\omega$. Take a strongness embedding $J:V\to N$ with critical point $\kappa$, $J(\kappa)>B$ and $V_{B+\omega}\subset N$.

Collapse the hull consisting of the $J(f)(s)$ for finite tuples $s$ from $V_{\theta_u}$, with $f$ on the corresponding finite power of $V_\kappa$. Write $j_u:V\to M_u$ for the induced embedding and $E_u$ for its code by the derived finite-support ultrafilters. Interpret $p$ by $\kappa$ and $\infty$ by $B$.

* The collapse fixes the transitive seed set pointwise. Thus $V_{\theta_u}\subset M_u$ and $\theta_u\le h_u=j_u(\kappa)$. Also $M_u$ is closed under $\kappa$-sequences. Pack the sequence of seed tuples into a seed using $\operatorname{cf}(\theta_u)>\kappa$, and recover the represented sequence using the image of the sequence of functions restricted to $\kappa$. See Hamkins, [*Gap forcing*, Lemma 9](https://arxiv.org/pdf/math/9808011).
* There are at most $\theta_u$ representatives for ordinals below $h_u$, counting the seeds and functions into $\kappa$. Hence $h_u<\theta_u^+$. The analogous count gives $j_u(t)<B$ for $t<B$. Every function from a finite power of $V_\kappa$ into $B$ is bounded, so the constants are cofinal and $j_u(B)=B$.
* For $v<u$ the hull inclusion factors $j_u$ through $j_v$. The factor is increasing on ordinals, hence $j_v(t)\le j_u(t)$. The spacing gives strict comparison of heads.
* In $M_u$, the earlier code $E_v$ is small relative to the inaccessible $h_u$. Its ultrapower fixes $h_u$ by counting representatives below each bound and using cofinality of the constants. The ordinal calculation is the same externally by $\kappa$-sequence closure. Thus $j_v(h_u)=h_u$.

### Repeating the operation

Use systems of ordinal intervals below a common $B$ whose rows satisfy the full table laws. In a block with start $p$, require codes for natural extender ultrapowers with critical point $p$ on finite powers of $V_p$. Each fixes $B$, has full seed support $V_\theta$ with $\operatorname{cf}(\theta)>p$, recovers those seeds in the collapse, and has $\theta\le j(p)<B$. Require that the entire sequence before each row in its block lies in that row's $V_\theta$, and that each earlier block with its codes has rank below the next start. Starts are inaccessible. The initial list supplies this invariant.

These are set parameters and first-order requirements. One may use coherent finite-support ultrafilters with the projection and seed identities and test well-foundedness of the ordinal representatives with values bounded by each ordinal in turn. The induced ultrapower and its ordinal action are definable from the code. No class quantifier is necessary.

Apply the chosen $j=j_u:V\to M$ at start $p$. The image system in $M$ satisfies the invariant by elementarity. The old sequence cut off at first coordinate $a$ belongs to $V_\theta\subset M$. Its earlier supports, measures, and seed identities are available by rank. Every function from a retained base of size at most $p$ into any specified ordinal belongs to $M$ by closure. Thus the ordinal representative orders and their order types agree, so the retained rows still give their old answers. The seed and cofinality conditions give the same natural closure proof internally.

All retained code data have rank below $j(p)$. In $M$, any retained row $i$ fixes a higher copied start, by smallness at that inaccessible. For a higher copied row $k$, its target contains the fixed code of $i$ and computes the same ordinal action by closure. Computing at the inaccessible $k(p_k)$ there shows that $i$ fixes the higher head as well. Applying $k$ to the definition of $i(t)$ gives $k(i(t))=i(k(t))$. The lower heads are below the higher starts by the same smallness bound. This verifies the mixed laws, including agreement for blocks earlier than the chosen one. All copied laws follow directly by elementarity. The retained interval and its codes meet the rank bound for the next start.

Fix $n$. If any realized bounded position just before the fills has no finite winning tree, take the least such bound $\delta$ among all realizations, varying the ambient data. Fill using the realization. After a legal input $x<\delta$, the split is realized in $M$, which by elementarity thinks the least bad bound is $j(\delta)$. But the new bound is $j(x)<j(\delta)$. The finite winning tree there also works externally by absoluteness of a finite check. Joining the finitely many responses contradicts badness. For the initial unrestricted move use the initial list and this conclusion for all first responses. This proof needs no iterability hypothesis for an infinite sequence of chosen extenders.

## 3. A ZFC realization by ordered words

Here is the obstruction to a large-cardinal interpretation. It is possible to reserve all the space needed by mixed addresses using finite trees. A later block uses earlier letters as part of the syntax of its own letters. When an earlier block changes, the later order acquires new places between previously named letters.

### Local letters

Let $X$ be any well-order of external letters. Put all of $X$ before the local letters. Define $D(X)$ by finite terms. A local letter is the empty word or a finite word of weakly decreasing keys

$$
(r_1,\ldots,r_m),\qquad r_i=(s_i,t_i),
$$

where $s_i$ is a local letter and $t_i$ is an external or local letter with $t_i\le s_i$. All arguments are proper subterms or external. Compare keys and words lexicographically, with proper prefixes first. In particular the empty word is first. These comparisons are recursive on finite syntax.

This is a well-order. For an explicit ordinal interpretation let $\lambda$ be the type of $X$. If $s$ has local value $\alpha$, take $\beta$ to be the external rank of $t$ or $\lambda$ plus its local value. Use

$$
\nu(s,t)=\left(\sum_{\eta<\alpha}(\lambda+\eta+1)\right)+\beta+1,
\qquad
|(r_1,\ldots,r_m)|=\omega^{\nu(r_1)}+\cdots+\omega^{\nu(r_m)}.
$$

For a fixed $\alpha$ we have $\beta\le\lambda+\alpha$, so the key codes increase strictly. The last $+1$ ensures the singleton word $\langle(s,t)\rangle$ is above $s$. Induction on term size and comparison of Cantor sums give an order embedding. Replacing external letters along any order embedding gives an order embedding of the local terms by literal substitution.

### The table

Use a finite ordered sum of components. For each component let $X$ be the sum of all preceding components. A component is the whole of $D(X)$ or its part strictly below a singleton $\langle c\rangle$, where $c=(a,b)$ is called its cap. Its start is the empty word. In the capped case the active interval ends just before $a$. The letter $a$ itself belongs to the component, since $a<\langle c\rangle$. There may be inactive letters between $a$ and the next component. Keep an entirely inactive component when $a$ is the empty word. Initially there is one uncapped component.

A row with key $u$ acts on its own component by

$$
L_u(w)=
\begin{cases}
(u)^\frown w & \text{if }w\text{ is empty or starts with a key }\le u,\\
w & \text{otherwise}.
\end{cases}
$$

It fixes the other components. Within the ordinal interpretation this is left addition of $\omega^{\nu(u)}$. Active keys lie below the cap, so the result stays inside the component. Left addition gives strict increase in the argument, weak increase in the row, and absorption at later heads. The head is $\langle u\rangle$, above its first coordinate. Disjoint actions commute. Keep only the finite letters required by fills and completions.

### A split has two different inclusions

At a jump with key $r=(a,b)$, insert a new component immediately to the left of the selected component. Give the new one cap $r$ in the old local syntax. The continuing component keeps its old cap, now translated. Its external alphabet has grown. So have the external alphabets of the components to its right.

Use $C$ for **copying**. Every old component keeps its identity as the continuing component. Copy a term there with the same word structure, recursively copying its external references and local subterms. Do this also for all old caps. Earlier components are unchanged. This is an order embedding.

Use $I$ for the inclusion of **old letters**. Off the chosen component set $I=C$. For a word $w$ in the chosen one use the following prescription.

| Old word | Location and value of $I(w)$ |
|---|---|
| Empty or beginning with a key $<r$ | The same word in the new left component |
| Beginning with $r$, say $w=(r)^\frown z$ | $C(z)$ in the continuing component |
| Beginning with a key $>r$ | $C(w)$ in the continuing component |

Deleting the initial $r$ in the middle case leaves only keys $\le r$, so the last two ranges are in order. The first range is precisely the part below $\langle r\rangle$. This proves that $I$ is increasing and injective. Crucially,

$$
I(L_r(w))=C(w).
$$

Consequently the copy along the completed row in the finite table is exactly $C$. The two inclusions respect every coincidence of an old output with a copied letter.

Copied cells satisfy the same formulas by substitution. An old row with first coordinate $<a$ in the chosen component has key $<r$. It maps the part below $\langle r\rangle$ into itself and fixes the rest, so its old entries survive under $I$. Earlier components also retain all their old entries. The new active interval is precisely the required prefix, and the continuing start is the old head of $r$. Restrict to the finite alphabet $I[A\cup L_r[A]]$. No extra letters have been named. In particular terms made possible by the enlarged external alphabets can wait until needed.

### Why no play is infinite

Suppose a play continues indefinitely. Give component identities permanent names on the **continuing** side of each split. Regard the new left component as a child of the component split. The eventual order of identities places the subtrees of the children in birth order, followed by the parent. This follows because every new child is inserted immediately before its parent.

First this eventual order is well-founded. If a subtree is ill-founded, some child subtree is ill-founded, since the children are indexed in birth order by a finite ordinal or by $\omega$. Starting at the root take the first such child each time. This gives an infinite branch. Let $Q$ consist of the earlier sibling subtrees passed over at all its levels. In the eventual order these form a successive sum of well-orders, so $Q$ is well-ordered and is an initial segment.

Interpret the identities of $Q$ in order, giving each the **full** $D$ of the sum of its predecessors, ignoring caps. Let $X$ be their sum. Consider now the key that created each successive chosen child. At the moment of its birth all components strictly before that child belong to $Q$. Thus all external references in the key have a common interpretation in $X$. Erase the name of the local component and read each of these keys over the same $D(X)$. This preserves the comparisons in each component. A newborn child received its birth key as cap, and later copying preserves the syntax of that cap, including the identities of external references. Its own chosen child must be created at a key whose first coordinate is strictly below the cap's first coordinate. We have an infinite strict descent in the single well-order $D(X)$, a contradiction.

Now interpret **all** identities in their well-founded eventual order in the same way, by full local word systems over their predecessors. Every stage embeds in this sum. Every successive transport $C$ preserves the interpretation exactly, since it preserves the component identities and the syntax. The next input lies strictly below the transported preceding input. This is an infinite descent in the sum, again impossible.

The described keeper makes a definite response and the player has finite branching. By König's lemma the resulting tree is finite. This proves $G$ in ZFC. The same proof uses descending lexicographic pairs in the last paragraph for the version where a player chooses a row below the last transported address. Thus the extra gaps forced by allowing earlier letters in a second coordinate do admit a well-order construction.

## 4. How much copying buys

Use finite Cantor normal forms below $\varepsilon_0$, expanding coefficients as repetitions. Their order is lexicographic comparison of the nonincreasing lists of exponents, recursively. Use binary depth

$$
d(0)=0,\qquad d(\omega^\alpha+\beta)=1+\max(d(\alpha),d(\beta)),
$$

where the displayed power is the first summand. For $j=1,2$, let $D_j$ assert that for every $k\ge1$ there is a finite length bound on strictly descending lexicographic sequences of $j$ terms with every coordinate at position $i$ of depth at most $k(i+1)$, starting at $i=0$. This notation for sentences is separate from the word construction $D(X)$.

At any depth the list of terms is primitive recursively finite. Equivalently, start with the largest allowed tuple and at each stage take the largest eligible tuple below the previous one, stopping if none exists. Induction on the length shows this procedure lasts at least as long as any eligible finite sequence. All comparisons and this equivalence are available in PA. These auxiliary descents occur only in the proof of strength.

### Reading terms in any legal board

Write $H(a,b)=h_{(a,b)}$ and in a block at $p$ read

$$
T_p(0)=p,\qquad
T_p(\omega^\alpha+\beta)=
[T_p(\alpha),T_p(\alpha)](T_p(\beta)).
$$

Call an evaluation present when all its recursive entries have been written and their row indices are active in the indicated block. The final value can lie outside that block. Here are the finite facts needed below.

1. Present terms compare in their Cantor order after one further fill. For equal leading exponents use strict increase of the common row. For unequal leading exponents compare their evaluations recursively. Every summand in the smaller term uses a row earlier than the larger leading row. Each such row fixes the larger head, hence sends any written argument below it strictly below it. Starting with $p$ puts the whole smaller term below that head. The extra fill supplies the entries at all heads already present. Zero and equality are immediate. This is induction on the sizes of the terms being compared.
2. Every proper subterm is strictly smaller in Cantor order. Thus when $T_p(\tau)$ is below the block endpoint, the calculations of smaller terms can be extended through further fills without running out of active indices. More precisely, suppose all terms $\le\tau$ through depth $d$ are present, as is $\tau$. In one fill form those of depth $d+1$ using their subterms. A further fill witnesses their comparisons with $\tau$ by item 1. They are therefore below the endpoint as well. Starting from depth zero gives the same conclusion for any prescribed finite depth. In an unbounded block a single fill per level suffices for construction.
3. Transport preserves all present evaluations exactly with $p$ replaced by $e(p)$. Cutting an unbounded block at $W>T_p(\tau)$ retains all previously evaluated terms $\le\tau$ on the old side, since every row index used in those evaluations lies below $W$. Use one comparison fill before cutting.

These arguments are finite inductions, without an assumption in PA that the whole term order is well-founded.

### The static table

Over PA, $G_0\leftrightarrow D_1$. In one direction take $n=4k+10$. At turn $i$ of the static game, the cumulative fills more than suffice to evaluate a term of depth $k(i+1)$, compare it to the preceding term and write the cell at this input in row $(p,p)$. Thus any finite controlled descent can be played against the winning tree, so its length is bounded.

Conversely use Cantor terms as the keeper's letters, with $p=0$. Use the rows

$$
s(a,b)=\omega^{a+1}+b,\qquad [a,b](x)=\omega^{s(a,b)}+x.
$$

The restriction $b\le a$ makes $s$ strictly increasing in the address. The table laws follow by elementary Cantor addition. Starting with maximum depth $d$, one fill gives depth at most $d+4$ by inspection of the expressions. So any play supplies an input descent bounded as in $D_1$ with $k=4n$. Once a length bound is supplied, construct the finite tree by bounded rounds of this explicit strategy. This is formalizable in PA.

### Two coordinates with a reset

I obtain $\mathsf{PA}\vdash G\to D_2$. Let $(\alpha_i,\beta_i)$ be any finite controlled strict descent of pairs. Use $n=4k+16$ and one setup turn. On the turn representing $i$, the top block has start $p$ and no right bound. A lower block at $q$ contains $T_q(\beta_i)$ strictly below its endpoint. The input will be

$$
x_i=H\big(T_p(\alpha_i),\,T_q(\beta_i)\big).
$$

The second argument is automatically permitted. The **row played at this input** need have no relation to the row whose head supplied it.

**Setup.** In the initial top block at $p$, take $W=H(T_p(\beta_0),T_p(\beta_0))$. Play the row $(W,W)$ at input $H(T_p(\alpha_0),p)$. With $p'=e(p)$, the old segment $[p,W)$ retains the inner calculation since $T_p(\beta_0)<W$. The transported old input is $H(T_{p'}(\alpha_0),p')$. Since $T_p(\beta_0)<W<p'$, the required first mixed input is strictly smaller.

**If $\alpha_{i+1}=\alpha_i$.** Play row $(q,q)$ at $x_i$. Both calculations copy, with starts $p'=e(p)$ and $q'=e(q)$. The old bound becomes

$$
e(x_i)=H(T_{p'}(\alpha_i),T_{q'}(\beta_i)).
$$

Extend the lower calculation to the smaller $\beta_{i+1}$. Strict increase of heads in the second coordinate gives $x_{i+1}<e(x_i)$.

**If $\alpha_{i+1}<\alpha_i$.** Before playing, form in the unbounded top block

$$
W=H(T_p(\beta_{i+1}),T_p(\beta_{i+1})).
$$

Play $(W,W)$ at $x_i$. Now use the retained $[p,W)$ as the new lower block. The next input is

$$
H(T_{e(p)}(\alpha_{i+1}),T_p(\beta_{i+1}))
<
H(T_{e(p)}(\alpha_i),e(T_q(\beta_i)))=e(x_i).
$$

Strict comparison in the first coordinate suffices regardless of how large the new inner term is. On the last turn choose any available row at $x_i$, for example $(p,p)$.

**Availability.** Reserve the last six fills of every turn for comparisons, making the heads, registering the selected row and writing the cell on the indicated input. The top block accumulates at least $k$ extra complete levels per turn, carried intact by every copy. On the setup turn it covers depth $k$. At pair turn $i$ it covers at least $k(i+2)$, enough even for the next reset. At a reset the retained part contains all terms through the prepared depth up to the term chosen for the new inner coordinate, by item 3. During a run with fixed outer coordinate the inner terms only decrease, so item 2 adds at least $k$ levels per turn below the copied inner bound. This verifies availability for any prescribed finite descent, including when the next smaller term has greater syntactic depth. The height of a winning tree therefore bounds all these descents.

The upper calculation can stay exactly where it is in the term order while the lower one decreases. When it drops, the old upper block supplies a fresh lower calculation. This is the point at which simply using the static order of the input letters would miss part of the strength.

## 5. Why the two-coordinate bound separates the games

Here is the proof-theoretic reduction in detail. The main external input is the locally correct cut-free notation system for PA. I use a finite definitional extension with a symbol for a fixed primitive recursive predicate, and the usual proof translations to and from that extension.

### Removing a primitive recursive rate of growth

For a fixed primitive recursive family of strictly descending pairs of terms, with parameter $e$, PA proves that an infinite run would violate $D_2$. This is the standard slow-descent argument with padding on the **last** coordinate. See Rathjen, [*Goodstein revisited*, Lemmas 3.2–3.3 and Corollary 3.4](https://arxiv.org/pdf/1405.4484). Here are the size details for our version.

Take a primitive recursive $f(N)$ bounding both depths at stage $i+1$ for $e,i\le N$, by bounded maximum. There is a primitive recursive countdown $g(N,m)<\omega^r$ for a fixed finite $r$, strictly decreasing for $m<f(N)$, with expanded depth $O(N+m+1)$. For example, take a fixed level of the hierarchy $F_0(t)=t+1$, $F_{l+1}(t)=F_l^{\,t}(t)$ dominating $f$ for $t\ge2$. Use a clock starting at $N\ge2$. To count down a polynomial in $\omega$, decrement its lowest positive coefficient, set all coefficients below it to the current clock, and increment the clock. Start with a single unit one level above the chosen level. Consuming a unit at level $l$ with zeros below it advances the clock from $t$ to at least $F_l(t)$ by induction. Thus the initial unit gives at least $f(N)$ steps. Every coefficient is bounded by $N+m+1$ and there are only a fixed number of levels. Use zero after exhaustion.

For stage $i$ of the original pairs $(\alpha_i,\beta_i)$, let $N=e+i+2$. Output the block

$$
\left(\alpha_i,\ \omega^\omega\cdot\beta_i+g(N,m)\right)
\qquad(0\le m\le f(N)).
$$

It descends inside each block, and also at boundaries because the appended term is below $\omega^\omega$. In the product each exponent $\eta$ is replaced by $\omega+\eta$, increasing binary depth by at most a constant. Appending the countdown increases depth by at most its depth. At the first output of every block after the first, the elapsed length already bounds the two original depths by the padding in the preceding block. Further, $i+m$ is at most the current output index. Hence a single linear depth bound works, with multiplier depending on $e$ and the first pair. These estimates and the production of any finite initial segment are primitive recursive for this fixed family. The same argument with the first coordinate omitted applies to $D_1$.

### Following a purported contradiction

Let $L(k,t)$ say that the maximal one-coordinate descent defining $D_1$ for $k$ still has a term at position $t$. Normalize $k=0$ to $1$. This is a primitive recursive predicate. Thus $D_1$ says $\forall k\,\exists t\,\neg L(k,t)$.

A proof of contradiction from $\mathsf{PA}+D_1$ gives a PA proof of $\exists k\,\forall t\,L(k,t)$. Translate that proof into a cut-free infinitary proof notation of height below $\varepsilon_0$. The facts used here are that the end sequent, last rule, height and any specified immediate subproof are primitive recursively accessible and locally correct, including the decrease of height at every premise. For the formalized construction see Freund, [*A note on iterated consistency and infinite proofs*, pp. 3–4](https://arxiv.org/pdf/1709.01540), following Buchholz. As usual use true closed literal axioms, repetition, the numeral witness rule and the $\omega$-rule. One fixed primitive recursive predicate can be treated as a literal by the same construction, with its defining equations evaluated on numerals.

Follow a path from the end sequent, maintaining that every literal in it is false. By cut-freeness the other formulas are the existential sentence and instances of its universal matrix. The path can leave a formula in the context when a rule is used.

* At a repetition or an existential inference take its indicated premise. This can introduce another universal formula, with no need to decide its truth.
* At the $\omega$-rule on $\forall t\,L(k,t)$ start with the first term of the controlled descent for $k$. At each step either pass to the next, strictly smaller term, keeping the proof node fixed, or find that the next term does not exist. In the latter case take the premise at that first missing index $t$. The new literal $L(k,t)$ is false.

Use as first coordinate the height of the proof node and as second coordinate the current descent term at an $\omega$-rule, zero otherwise. Initialize the second coordinate on entry to each node. Every machine step strictly decreases the pair. The initial sequent has no literal, and a true literal axiom is unreachable. The operation of taking one step is primitive recursive, even if an individual descent were to continue forever. Thus a putative proof gives a fixed primitive recursive family of pair descents with the proof as parameter. PA verifies the finite-step invariant by ordinary induction. The padding above contradicts $D_2$.

This proves the proposed reduction

$$
\mathsf{PA}\vdash D_2\ \longrightarrow\ \operatorname{Con}(\mathsf{PA}+D_1).
$$

The equivalence of $G_0$ and $D_1$ supplies a fixed proof translation. Also $D_2$ implies $D_1$ by using a constant first coordinate. Together these give the bounds at the start of the note. By the second incompleteness theorem, if $\mathsf{PA}+G_0$ is consistent it cannot prove $G$. Already $D_1$ implies special Goodstein termination by applying the single-coordinate padding to the hereditary-base ordinal descent. See also Rathjen, Corollary 3.7, for the classical PA independence result.

## 6. A stronger test using factor maps

One might suspect the simulation works because the factor maps between restrictions were omitted. The following extension still has a ZFC proof. It includes witnesses to movement **below** the head of the source row, as happens when taking the successor of a support cardinal in two different targets.

At registration mark $d_u,s_u$ for each row. Require

$$
a_u<d_u<h_u<s_u,\qquad s_u<d_v\text{ for }u<v
$$

where $a_u$ is the first coordinate of $u$. For each $u<v$ in a common block, fill an extra increasing map $K_{uv}$ on current letters, with these laws inside the block.

$$
K_{uv}u=v,\qquad K_{vw}K_{uv}=K_{uw},\qquad
K_{uv}(d_u)=s_u.
$$

Here juxtaposition is composition. Require $K_{uv}$ to fix all letters $\le a_u$ and all three marked values $d_z,h_z,s_z$ for $z<u$ in the block. Require $K_{uv}z=zK_{uv}$ for such $z$. Apply these requirements wherever written. As before, fills add only required values, now including marks and factor outputs. Transport every mark and entry. Retain old marks with retained rows and old factors exactly when both their rows are retained. Players still choose ordinary cells. This defines another finite principle, with polynomially many new positions per fill.

**From strongness.** Use the inclusion factor from $M_u$ to $M_v$, acting on ordinals. It fixes $B$ and $V_{\theta_u}$ pointwise. Take

$$
d_u=(\theta_u^+)^{M_u},\qquad s_u=\theta_u^+.
$$

The first lies below the inaccessible $h_u$ in $M_u$, and the second lies strictly above $h_u$ by the representative count. The higher target computes this successor correctly by rank inclusion, so $K_{uv}(d_u)=s_u$. Spacing gives all the required inequalities. The factor fixes earlier codes and both targets compute the earlier ordinal actions correctly by closure, giving the commuting equation. The ordinal action of a retained factor is computed by sending each representative to the same representative in the larger support. Both representative orders agree in the new universe by the closure argument of Section 2. The marks of a retained row are below the support of the split, or belong to a still earlier block. Thus they survive there too. One can include the factor equations and marked values directly in the invariant. The decrease proof is unchanged.

**Simulation.** Replace each key $u$ in the word construction by three consecutive symbols

$$
u^- < u^0 < u^+,
$$

with all three preceding all symbols of any larger key. Allow all these symbols in the weakly decreasing words. Use their singleton words as $d_u,h_u,s_u$, respectively. Prefix by $u^0$ for the ordinary row, and cap a new component at the singleton of the neutral symbol of the splitting key. The argument for well-ordering simply uses three ordinal places per key, for example $3\cdot\nu(u)+i$ with $i=0,1,2$.

Within a component $L_u$ is an order isomorphism onto the tail starting at $h_u$. Its inverse there strips one initial $u^0$ if present, and otherwise does nothing. Define $K_{uv}$ to fix all other components. Within the component use

$$
K_{uv}(x)=
\begin{cases}
x & x<d_u,\\
(u^+)^\frown z & x=(u^-)^\frown z,\\
L_v(L_u^{-1}(x)) & x\ge h_u .
\end{cases}
$$

The middle case is exactly $[d_u,h_u)$. Its image lies above or at $s_u$ and below $d_v$. This proves strict increase across the boundaries. It also proves composition below $h_u$, because the next factor fixes this entire image. Above $h_u$ the two middle maps cancel. Rows with smaller keys preserve the part below $d_u$ and fix the rest pointwise, so they commute with the factor. Every formula is preserved under syntactic copying. When both factor indices are retained, its action fixes the whole tail starting at the splitting head and preserves the part below it. Thus the old entries survive under the old-letter inclusion too. The well-order argument from Section 3 goes through verbatim with the expanded symbols.

Consequently even these coherent maps and their witnessed movement across a head do not evade the ZFC upper bound. This test does not cover using a factor as a jump to a different target or requiring it to act on the full systems of extender codes.

## 7. Assessment

The lower-bound construction uses the coexistence of the old shorter table and its transported copy. The strict comparison is with the specified static control. It does not isolate which of the additional cross-block equations are essential. In fact the lower argument uses very few of them. It also gives no exact ordinal for $G$.

The ZFC construction gives a concrete diagnostic for a successor proposal. In that construction every lower row acts as the identity on every later component. The apparent change in a later head at an unchanged address is accommodated by changing what the earlier letters in its syntax refer to. Even a later component admitting all those mixed addresses does not detect this substitution. A substantive strengthening would have to force interactions that survive this test. Section 6 rules out one direct way of adding the factors. The remaining distinction is between transporting individual ordinal values and transporting the system of restrictions that determines which maps exist together. I have no lower bound near a large cardinal for this line of work.

### Finite checks

Run `python3 check-extender-cells.py` with assertions enabled. It constructs the first two fills at size two, splits a row, checks the next full fill and probes a later split on selected cells. It also checks 517 Cantor terms in each of two components, 267,289 mixed heads and 575 examples of strict descent including resets. It tests the factor identities on 816 local words with five keys. These are local diagnostics. They do not verify well-foundedness, prove a strategy for arbitrary size, or check the proof-theoretic formalization.
