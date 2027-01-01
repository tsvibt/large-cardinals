> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-second-interval.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Simultaneous filtering beyond the first inaccessible

Research note · 25 December 2026

I get one coherent extension, using the same two-huge measure and the same recursive families $G$ as in [the interpolation note](DD-interpolation.md). Let $\theta,\nu$ be the first two strongly inaccessible cardinals above $\lambda=\kappa_2$ in the interpolation model. The old result gave each finite length $\theta+n$ separately. The new length is

$$
                         \boxed{\nu+\theta+\lambda}.
$$

The sums are ordinal sums. The extension includes a necessary jump at input $\nu+\theta$. There is a right challenge forcing a gap of order type at least $x(\theta)$ there. The construction attains the lower bound.

A variant in §8 reaches the first Mahlo above $\lambda$ by changing one size rule. Sections 9–10 prove that for unboundedly many $t<q$, every continuation reaching $t$ must leave room for $D$ inaccessible cardinals between the supremum of its previous values and its value at $t$. They still fall short of the input $q$ needed for the fourth pass by this method. There is no uniform upper bound for DD here.

## 1. Setup and statements

Use the two-huge ultrapower $j:V\to M$ and the internal ultrapower $i:M\to N$ by the image measure. Put $\kappa=\operatorname{crit}(j)$, $\kappa_{n+1}=j(\kappa_n)$ with $\kappa_0=\kappa$, and
$$
 \lambda=\kappa_2,\quad D=\kappa_3,\quad T=\kappa_4,\qquad
 \Theta=j(\theta),\quad U=j(\nu).
$$
Here $U$ denotes an ordinal. $M$ has closure under $\lambda$-sequences from $V$, and $N$ has closure under $D$-sequences from $M$. The external elementary map used on $M$ is $j\upharpoonright M:M\to N$, obtained by relativizing to the definable ultrapowers. In particular $\Theta,U$ are the next two inaccessibles after $D$ in $N$. The two computations in $M,N$ agree through $D$ on the input data used below. Work in $N$ unless specified.

Recall the conventions from [Finite generation for simultaneous filtering](DD-generated-filters.md). At width $s$ a label $a$ has a mask in $s$, enumerated increasingly with length $\ell a$, saturating at the marker $s$. The first moved point $d(a)$ defaults to $s$. Identity $e$ is the same symbol everywhere. A proper label crosses from its first move to the marker in finitely many iterates. It stores a well-founded tree of children $L_a(b)$ indexed by $b\in G_{\ell a}$. Write $a*y=L_a(y|\ell a)$ and $e*y=y$. For $c=a*y$ require
$$
 ca=ay,\qquad d(c)=a(d(y)),\qquad
 \operatorname{ran}(c)\cap\operatorname{ran}(a)=\operatorname{ran}(ay),       \tag{1}
$$
omitting markers from ranges. Require $a*e=e$. The cut $P_t$ has mask $[0,t)$ and returns the challenge restricted to $t$, padded back. Proper labels pad with their identical raw tree. Restrictions are homomorphisms on labels. In particular, putting $r_v=\ell(a|v)$, one needs
$$
 L_a(b)|v=(a|v)*(b|r_v)
$$
where the shorter challenge is read by padding. At an identity prefix the answer is $b|v$.

The three extra rules of the interpolation note hold at every prefix.

* If $u<\ell a$ and the challenge is padded from $G_u$, the child is padded from $G_{a(u)}$. Call this the padding bound.
* A noncut proper label starts at a strongly inaccessible $d$ and has an inaccessible in $(d,a(d)]$.
* If $\mu\le s$ is strongly inaccessible and there is no strongly inaccessible strictly between $\mu$ and $s$, a label moving a point below $\mu$ has length below $\mu$.

The seed $P$ at width $D+1$ enumerates $j$ through input $\lambda$ and uses $b\mapsto j(b)$ for every $b\in G_{\lambda+1}$. Write $q=((P*P)*P)(\kappa_1)$ and $J=j(q)$. The previous note proves $\lambda<q<D$, $V_q^N\prec V_D^N$, $V_J^N\prec V_T^N$, and gives the reduction to length $q$ at any width below $T$ extending $P$. In particular all the lengths in the following theorem are less than $q$ and all displayed output widths are less than $J$.

**Theorem 1.** Put $w=\nu+\theta$, $r=w+\lambda$ and $\xi=\sup j\,''\lambda<D$. There is a single label
$$
 x\in G_{U+\Theta+\xi},\qquad \ell x=r,\qquad x|(D+1)=P
$$
whose first interval agrees with the continuation constructed in §7 of the interpolation note. It satisfies
$$
 x(\theta)=\Theta,\qquad x(\nu)=U,\qquad
 x(w+\alpha)=U+\Theta+j(\alpha)\quad(\alpha<\lambda).
$$
Every label in this assertion lives in $N$, including the full child rule.

**Theorem 2.** For any label $a$ of the original families with $\ell a>w$,
$$
                         a(w)\ \ge\ a(\nu)+a(\theta).                    \tag{2}
$$
No agreement with $P$ is required. Thus the jump above is sharp for the displayed values at $\theta,\nu$.

## 2. Two elementary ways to move labels

### 2.1. A single moving interval

Write $\sigma(d)$ for the next strongly inaccessible after a strongly inaccessible $d$. Below we use $\sigma(d)$ only when it exists. Suppose
$$
              d<m\le \sigma(d),\qquad h:[0,m)\longrightarrow [0,s)
$$
is increasing, fixes everything below $d$, and $h(d)\ge \sigma(d)$. Assume the length tests hold on this mask at all prefixes, which is automatic for $m<\sigma(d)$. It then carries a canonical label with this mask. Its restriction to a shorter range uses the same construction, with the cut $P_d$ or identity when appropriate.

Indeed at any width in $[d,\sigma(d)]$ all proper noncuts have first move and length below $d$. Stop a challenge tree at cuts and identities. Move all positions in $[d,m)$ on nonterminal masks by $h$. Move a cut $P_t$ to $P_{h(t)}$ and keep identity. At other nodes the input domain is unchanged. This gives the child of $h$.

Here are verification details, including the use of target widths above $\sigma(d)$. At an input below $d$, visible outputs are simply moved. At inputs in the moved part, ordinary nonterminal children have already saturated, cuts compare with the moved cut height, and identity fixes the input. Thus evaluation, first moves and membership are preserved at all image points. Every nonterminal still has length below $d$. For a first output moved into the tail, $d$ witnesses the required inaccessible. For a new width above $d$, the length test at any $\mu\ge d$ is automatic. Tests at smaller $\mu$ either already held or no longer apply, since the width has passed $d$. More generally, in the variant of §8 a test still active at a larger width was active at the old one. The part at and below $d$ is unchanged.

At any target width $v\ge d$, keep exactly the old tail points with images below $v$. Their input segment determines the restricted source label. Cuts at discarded heights become identity. Ordinary nodes keep the same shortened child domains on both sides. This proves the restriction law by induction on the stopped tree and width, including the canonical rule if a node becomes a cut. A child previously padded at a mask point stays padded at its image. This proves the padding bound both inside the transported trees and for $h$. The stopped tree is well founded and all replacements of leaves are existing labels. Finally $h$ itself crosses in at most two steps. The qualification on length at $m=\sigma(d)$ is essential. All uses of this lemma in §8 have strict inequality.

In particular at every inaccessible $d$ the mask $[0,d)\cup\{\sigma(d)\}$ is available as soon as the last point is visible.

### 2.2. Extending the same argument when some children start high

We use a simple substitution principle. Fix an inaccessible $d$ and an increasing $h$ fixing below $d$, with first move $d$. Assume it satisfies its own crossing and size tests at all prefixes. Suppose every noncut starting below $d$ in its challenge domain has length below $d$. Call these labels low. Suppose for every other proper noncut $b$ we have already supplied an answer to $(h,b)$ satisfying (1), commutation with restriction at the image cuts, and the padding bound. For cuts use $P_{h(t)}$, for identity use identity. At an image cut $h(u)$, commutation means that the answer there is determined by $b|u$, with the cut and identity conventions. It suffices to supply this also when the high challenge clips to a cut or identity.

Then handle every low challenge by moving its mask by $h$ and recursively replacing its children by their answers. Keep the child indices. Indeed the input lengths below $d$ are unchanged. For a parent $b$ with child $c=L_b(y)$, evaluating the replacement of $c$ at $h(b(i))$ gives $h(c(b(i)))=h(b(y(i)))$, with the usual saturation convention. The first-move and membership checks use (1) for the child in the same fashion. Restricting at an image cut follows by tree induction, since at a low node the shortened input indices are unchanged. Restrictions at intervening widths follow by clipping at the next image cut or the full width. The padding bound at the parent uses the assumed bound for its children. Below $d$ all original labels are retained. A low node whose prefix is a cut there has its required padded children. Size tests at the moved low nodes hold as in §2.1. This proves the assertion, without requiring preservation of products by the replacement on all challenges.

Here and later, if a challenge is padded from width $u$, commutation together with the padding bound identifies its answer as a raw tree. This is stronger than knowing just its visible mask.

## 3. How long the challenges can be

At widths up to $r=\nu+\theta+\lambda$ the only possible starts of proper noncuts at or above $\lambda$ are $\lambda$ and $\theta$. The inaccessible after $\nu$ exceeds $r$.

**Low length bound.** Every proper label $b$ starting below $\lambda$ at these widths has $\ell b<\lambda$. Otherwise at width $\lambda$ the prefix has length below $\lambda$, so a final segment of the inputs below $\lambda$ maps to positions at least $\lambda$. Take arbitrarily large inaccessibles $d<\lambda$ in that segment, with $\sigma(d)<\lambda$. Challenge $b$ by the one-hit label of §2.1 at $d$. Its child starts at $b(d)$ and takes that point to $b(\sigma(d))$, still visible. In particular $b(d)$ is inaccessible. There are only three possible inaccessibles from $\lambda$ to $r$, contradicting strict increase.

Exactly the same reasoning applies at the target with $D,\Theta,U$, for example on the challenge domains $G_{\Theta+\gamma}$ with $\gamma\le\xi<D$. There it also follows by counting hits after width $\Theta$.

A noncut starting at $\theta$ has length below $\nu$ by the length test once it has a visible first output. One starting at $\lambda$ has length below $\theta$ at width $\nu$, hence at most $\theta$ at $w$, and at most $\theta+\lambda$ at $r$. If its length at $r$ is at least $\theta$, its length at $w$ is exactly $\theta$, since the last $\lambda$ positions cannot raise a length below $\theta$ to $\theta$. Its hits strictly below $w$ are then cofinal in $w$. If it has length $\theta+\beta$ with $\beta>0$, its first output is necessarily $\theta$. In fact the test at $d=\lambda$ now forces an inaccessible first output at least $\theta$ and an inaccessible strictly above it no larger than the output at $\theta$. Only $\theta,\nu$ are available.

### The challenge forcing (2)

Use the mask
$$
                [0,\lambda)\ \cup\ \{\theta\}\ \cup\ [\nu,w+1)
$$
at width $w+1$, and call its enumeration $h$. It has $h(\lambda)=\theta$, $h(\lambda+1)=\nu$, $h(\theta)=w$. Its length is $\theta+1$. The length test through $\nu$ holds since the prefix there has just one hit beyond the fixed segment. Later the length is below $\nu$.

To see that this is a real challenge, apply §2.2. In $G_{\theta+1}$ the only high noncut mask is $[0,\lambda)\cup\{\theta\}$. Answer all labels with this mask by the canonical label $[0,\theta)\cup\{w\}$ from §2.1. Its value at $\theta$ is $w$, it saturates on every later image of $h$, and it clips at $w$ to $P_\theta$. This checks the equations, intersection, and agreement with the answer to $P_\lambda$. There is no earlier padding of the high input. The substitution principle supplies the full tree of $h$.

Now pad $h$ to the challenge domain of $a$. Its answer $c$ must send $a(\lambda+1)$ to $a(\nu)$ and $a(\theta)$ to $a(w)$. The interval $[a(\lambda+1),a(\theta))$ has order type $a(\theta)$, since the latter is an infinite cardinal. Indeed the same one-hit test at $\theta$ applies to $a$ since $\nu<\ell a$. Strict increase embeds this whole interval into $[a(\nu),a(w))$, proving (2).

## 4. A common enlargement of the orders, trees and relations

Use the following extension of the support construction in the earlier note. It will keep track even of children at indices that are new after applying the embedding.

For a set $X$ in $N$, take all subsets $S\subseteq X$ of size below $\lambda$ and choose enumerations by ordinals $\delta_S<\lambda$. Apply $j$ to the inclusion maps in these coordinates and form the direct limit of the sets $j(\delta_S)$. Denote it by $F(X)$ and the natural injection by $\iota_X$. A point of $S$ goes to the class of the image of its index. We can use any convenient choices of coordinates since changes of coordinates induce canonical bijections. For well-orders we use increasing enumerations.

This construction is internal to $N$. Only the graph on $V_\lambda$ is needed. Its $\lambda$ entries belong to $N$ by the two sequence closures, first collecting the graph in $M$ and then in $N$. A relation on a finite product is evaluated on representatives in common supports by taking the image of its restriction in coordinates. Enlarging the supports gives the same result by elementarity on those small codes. Functions lift by their graphs, or by adjoining the image of a support to the support in the output sort.

Here are four facts used in the proof.

1. For structures with a fixed finite language, or each fixed formula in a larger language, $\iota$ is elementary into the structure obtained this way. For clarity, for any formula take the relation it defines on the original structure. Lifting these relations commutes with Boolean operations. It commutes with projection because on any small product of supports one can choose a witness for each successful tuple and adjoin all those witnesses to the last support. The reverse implication follows by inclusion. This proves the assertion by formula induction. In particular restrictions to definable subsets give the corresponding suborders, including initial intervals.
2. A well-founded relation stays well founded. A countable descent could be put in common supports by regularity of $\lambda$. It would give a descent in the image of a small well-founded relation. The latter has a rank function already on the small code, whose image is a rank function. We identify enlarged well-orders with their ordinal collapses.
3. On the lower sort $V_\lambda$ the new structure is $V_\xi^N$, with the map $j$ on each element. Indeed the sets $V_\alpha$ for $\alpha<\lambda$ are cofinal supports and their images are $V_{j(\alpha)}^N$. In particular $F(\lambda)=\xi$. Every family $G_v$ for $v<\xi$ and its operations and restrictions are the actual ones in $N$ on this sort. To check this take a stage $j(\alpha)>v$ and a sufficiently large source rank below $\lambda$ containing the whole table of families through $\alpha$ and their operations. Its image computes all of them through $j(\alpha)$. Also every bounded subset of $\xi$ belongs to this lower sort.
4. If $|X|<D$ then $|F(X)|<D$, by regularity and the strong limit property of $D$. There are fewer than $D$ supports and each component has size below $D$.

### The output positions

Take the tail $I=[\lambda,r)$, split at $\theta,\nu,w$. Enlarge the whole order and the four intervals together. Let $\delta_0,\delta_1,\delta_2,\xi$ be the order types of the four resulting intervals, all below $D$. In particular $\delta_2=\operatorname{otp}F(\theta)$ under the natural translation. Send these intervals **consecutively within each row** into the following places by an order map $p$.

| Original interval | Placement of its enlarged order |
|---|---|
| $[\lambda,\theta)$ | $[D,D+\delta_0)$ |
| $[\theta,\nu)$ | $[\Theta,\Theta+\delta_1)$ |
| $[\nu,w)$ | $[U,U+\delta_2)$ |
| $[w,r)$ | $[U+\Theta,U+\Theta+\xi)$ |

Use an extra terminal point for the width and send it to $s=U+\Theta+\xi$. We write $p$ on the lower ordinals of $V_\xi$ for the identity. Define
$$
         x(t)=j(t)\quad(t<\lambda),\qquad
         x(t)=p(\iota_I(t))\quad(\lambda\le t<r).
$$
The natural injection on the last interval is $\alpha\mapsto j(\alpha)$ in translated coordinates. Thus this gives the promised positions. Write $s_0=U+\delta_2$. The gap $[s_0,U+\Theta)$ in the placement is deliberate. It is empty of placed points but will contain points of certain child masks.

## 5. Putting the enlarged child data back into actual families

Here is a precise way to use $F$ on labels. In addition to the lower sort and the tail with its terminal point, use the sort of all $G_r$ labels, with smaller labels identified by padding. Include restriction at every width, the masks as partial increasing functions, first moves, lengths, identity and cuts, and the child relation. Positions and indices use the lower ordinals and tail as an ordered sum. Include the identification of labels from $G_\lambda$ with their codes in the lower sort. Include any indicated subintervals and translations. Apply §4 to this one structure. Call its label sort $Z$. An element of $Z$ need not be the image of a single label.

The proper labels in $Z$ starting in the lower sort have length below $\xi$ by §3 and transfer. This includes the cuts of lower height. At such a node of length $m$ the child indices are exactly the **actual** $G_m$ by item 3 of §4. The relation taking a proper node to its children is well founded by item 2 of §4. For each $z\in Z$ we construct an actual target label $R(z)$ at width $s$, always using raw padding. We require for each tail cut $t$ in the enlarged structure
$$
       R(z)|p(t)=R(z|t),                                               \tag{3}
$$
where the right side is already a label at the smaller width. We also require preservation of visible values and membership at placed points, with first moves placed in the same way. For visible evaluation this means $R(z)(p(u))=p(z(u))$, with saturation interpreted at the full width. The same convention applies to identity. Extra hits at unplaced positions are allowed. The placement of fixed segments of cuts and high labels automatically fills any intervening holes.

### 5.1. The low tree induction

Use identity for identity and the corresponding cut for a cut. Suppose the other high labels, those starting in the tail, have been handled with the indicated properties. For every low noncut place its mask entries by $p$ and use the children $R(c)$ at the original enlarged indices. No entries are inserted in these low masks. This is a well-founded recursion. One can first define all the raw trees by recursion and then verify their membership and prefix assertions by induction on the original child relation. The same prescription at a lower cut gives its canonical rule, since the children there are the actual lower labels. In detail, every node coming from the enlarged lower family $F(G_\lambda)$ is its actual raw label, by tree induction using item 3 of §4 and $G_\lambda=\bigcup_{u<\lambda}G_u$.

We give the checks for this induction because first-order transfer alone does not give membership in the target families.

* At every low node $z$, (1) for each child is tested just at mask entries of $z$ and at its lower child indices. All these points are placed. The enlarged equations therefore give the actual equations, including the reverse direction of the intersection test. The first move stays below $\xi$. If its first output is placed in the tail, $D$ witnesses the required inaccessible. Otherwise the lower calculation applies. The orbit crosses since it does so in the transferred data and an entry into the tail leads immediately to saturation. Finiteness of an orbit can also be transferred with the finite-list sort, which has the standard natural numbers.
* At the first tail cut the restriction of $z$ is an actual lower label, by the preceding identification. Its mask and children are exactly the ones given by clipping at $D$, using (3) for children. Thus all restrictions at and below $D$ are available. At larger widths the length is below $\xi<D$, and tests at $\mu<D$ have expired since $D$ is inaccessible.
* For any later cut $t$ in the enlarged tail, the mask below $p(t)$ is exactly the placed mask of $z|t$. If its length is $l$, the transferred projection law identifies the projected child at $y$ with the child of $z|t$ at $y|l$. Applying (3) for the original child gives exactly this equality of actual trees. This proves (3) for the parent, including the case of a cut prefix. The transferred padding bound is an equality $c|z(u)=c$ for the corresponding child. At tail values use (3) for that child, and at lower values use the actual lower labels.
* At an intermediate width $v>D$, take the least enlarged tail cut $t$ with $p(t)\ge v$, allowing the terminal point. The low parent has no extra mask entries in the gap, so its shortened domain is unchanged from that at $p(t)$. Clip the equalities for the children further to $v$. This gives the dependence on the shortened index at every width. The equations at a prefix follow by clipping at its retained mask points. If a low prefix is a cut, it was the same cut at the indicated placed width and the children there were already canonical. For the padding bound at a shortened domain take the padded shorter challenge itself as representative. These verifications give membership by width induction with the children already available by tree induction.

This argument never supposes that all subsets of a large enlarged order come from the support construction. Only the small child domains have been identified with the entire target domains. The next section handles the other domains directly.

## 6. High labels and the extra interval

Use the following reading of the classification in §3 inside $Z$. A start at the image of $\theta$ has moving domain an initial part of the second enlarged interval and outputs at or above the image of $\nu$. A start at the image of $\lambda$ falls into three cases.

1. Its moving domain is a proper initial part of the first enlarged interval.
2. Its moving domain is the whole first enlarged interval and ends there.
3. It also uses a nonempty initial part of the second enlarged interval. That extra part has order type $\gamma\le\xi$ and maps into the last enlarged interval. The first output is the image of $\theta$.

These distinctions use the first-order comparisons of the domain with the named cuts. For the last assertion one can include the correspondence $\theta+\alpha\leftrightarrow w+\alpha$ for $\alpha<\lambda$ in the structure. The part of the domain indexed by these $\alpha$ enlarges to an initial segment of $\xi$.

For a start at the image of $\theta$ use the fixed segment below $\Theta$ and place the moving outputs by $p$. Its moving inputs occupy a consecutive interval starting at $\Theta$ of length at most $\delta_1<D$, so §2.1 gives its canonical rule. For case 1 use exactly the same construction starting at $D$, with moving length at most $\delta_0$. The first output is at least $\Theta$. Both constructions commute with restriction, including when a high label becomes a cut or identity.

In cases 2 and 3, let $h\in Z$ denote the high label. Use the following mask for $H=R(h)$.

* Fix everything below $D$ and place the outputs from the first enlarged input interval by $p$. These are the values on $[D,D+\delta_0)$.
* Insert **all** of $[s_0,U+\Theta)$ in the mask. This interval has order type $\Theta$. It supplies the values on $[D+\delta_0,\Theta)$.
* In case 3 append the placed values of the remaining inputs on $[\Theta,\Theta+\gamma)$. They belong to $[U+\Theta,s)$.

The resulting length is $\Theta$ or $\Theta+\gamma$. The first part of the moving mask is cofinal in $s_0$ by the cofinality at $w$ proved in §3 and transferred to the third enlarged interval. In particular the order of entries is correct. In case 3 we have $H(D)=\Theta$. In either case every placed evaluation, including saturation, is correct and no inserted point is a placed point. At widths through $U$ the length is below $\Theta$ once above $D$ and before the insertion. Above $U$ the full length is below $U$. These are the length tests that matter. The first move crosses after at most three steps. In case 2 use §2.1 with the equality case of the length test. Its first output can exceed $\Theta$.

### 6.1. Challenges in case 3

The domain is $G_{\Theta+\gamma}$ where $0<\gamma\le\xi<D$. Apart from cuts and identity, every challenge either has length below $D$ or has mask
$$
                    [0,D)\cup\{\Theta+b:b\in B\},\qquad
                    \varnothing\ne B\subseteq\gamma.                \tag{4}
$$
This follows from §3 at the target. We will use §2.2 and need answers only for (4). All challenges with the same such mask will get the same answer.

For a moment work in the original structure. At a domain $\theta+\beta$ with $0<\beta\le\lambda$, let $Y_A$ be the **canonical** label with mask $[0,\lambda)\cup(\theta+A)$, where $A\subseteq\beta$ and $\theta+A$ denotes the pointwise translate. Use $P_\lambda$ for $A=\varnothing$. These labels exist by §2.1 since $\lambda+\operatorname{otp}(A)<\theta$. They commute with restriction as $A$ is clipped and with padding. Include the function $A\mapsto Y_A$ for bounded subsets of $\lambda$ in the structure of §5, using the lower sort for $A$.

For each $B\subseteq\gamma$ bounded in $\xi$, the enlarged structure now has $Y_B$ in the sense of this function. This applies to **every** such $B$ in $N$ by item 3 of §4. Take the child
$$
                              z_B=L_h(Y_B)
$$
in $Z$. For $B$ empty this is the cut at the image of $\theta$. Indeed for any proper label the answer to a cut $P_t$ below its length is $P_{h(t)}$, by saturation at the prescribed first move. For nonempty $B$ the child starts at the image of $\theta$ and has a visible value there by (1). Thus $R(z_B)$ is already supplied by the first construction in §6. Call this canonical answer $C_B$, with $C_\varnothing=P_\Theta$.

We check it on **all** inputs of $H$.

* Below $D$ the challenge and the child fix the input. On $[D,D+\delta_0)$ the test is the enlarged test at placed points. The enumeration of the translated set $B$ uses the actual order type of $B$ since that calculation is on the lower sort. Its domain past $D$ has length $\operatorname{otp}(B)\le\gamma\le\xi$, within the first placed interval. In fact $[\lambda,\lambda+\lambda)$ was in the first source interval.
* On $[D+\delta_0,\Theta)$ the input challenge is saturated. Its proposed answer is saturated at the inserted values of $H$ since those are at least $s_0\ge U$ and $\ell C_B<U$. Nor can those inserted values be hits of $C_B$. The moving hits of $C_B$ are all placed points.
* At and above $\Theta$ the input challenge has saturated as well. At visible values of $H$ in the last interval the membership test is exactly the transferred one. At the first move $D$ of the challenge we have $H(D)=\Theta=d(C_B)$. This verifies (1).

For $b<\gamma$, restriction at $H(\Theta+b)$ sends $C_B$ to $C_{B\cap b}$ as a raw tree, with the latter already padded from there. This is the transferred restriction law for the canonical inputs and the padding bound, followed by canonical placement for the child starting at $\Theta$. For $B\cap b=\varnothing$ it gives the cut $P_\Theta$. In particular every $C_B$ clips to $P_\Theta$ at $H(\Theta)$, so the preceding inserted interval has the right projections too. At inputs at most $D$ the usual identity and cut conventions apply. These checks give the padding bound whenever a challenge (4) is padded from a smaller width.

### 6.2. The unbounded subsets and the full rules

Only if $\gamma=\xi$ can a subset $B$ be unbounded in $\xi$. In this case use the union of the masks of $C_{B\cap b}$ over $b<\xi$. These masks extend one another without changing earlier positions by the restriction and padding assertion. Their moving inputs are an initial part of $[\Theta,\Theta+\delta_1)$ and all moving outputs are at least $U$. Their union still has length below $U$, and §2.1 supplies the canonical tree for the union. Thus no union of arbitrary well-founded trees is needed.

Every required hit from (4) is seen in some bounded piece. A placed point in the union is a hit of some piece and hence gives a required hit for $B$. For evaluation at a moving input indexed by $i<\operatorname{otp}(B)$, choose a bounded piece containing the $i$th element. For $i\ge\operatorname{otp}(B)$ all the bounded answers saturate at the tested point and so does their union. The inserted interval is still disjoint from the moving range. The restriction assertions at every earlier cut persist since all later pieces have the same restrictions there. This finishes the checks for (4).

Apply §2.2 to define $H$ on every remaining challenge. In particular its tree is well founded. The prescription also proves (3) for these high labels, as follows.

At a placed cut up to $s_0$ the restricted rule is canonical on a domain of length below $\Theta$. Indeed before any input indexed by $\Theta$ is used the high challenges have clipped to $P_D$ or identity, and the substitution on low nodes is exactly the ordinary position move. At the cut $U+\Theta$ the same holds with domain of length $\Theta$, giving case 2. At any placed cut in the last interval the retained part of the input domain starting at $\Theta$ has some length $\gamma'\le\gamma$. For $B\subseteq\gamma'$ bounded in $\xi$ the actual child data for $h$ restricted at that cut are precisely the restrictions of $z_B$ there, by the projection law in $Z$. Canonical placement of these children commutes with that restriction. If $\gamma'=\xi$ the bounded pieces still determine the same union. On low challenges the substitution therefore commutes by tree induction. The insertion is made exactly when the whole first enlarged moving domain has survived, which first happens at the cut corresponding to $w$, by cofinality. A label padded from an earlier cut has all its required inserted points below that cut whenever it gets an insertion. These observations give (3) as raw equality, including the padding assertion.

There is no circular use of the low tree induction of §5.1 here. The low labels in §2.2 are actual challenges in $G_{\Theta+\gamma}$ and their replacements are built directly by tree recursion. The only children taken from $Z$ to implement this recursion are the cuts and the already treated labels starting at the image of $\theta$.

## 7. The root

For $b\in G_r$ set
$$
                             L_x(b)=R(\iota(b)).
$$
This is one set in $N$. Both (1) and exact intersection hold by evaluation and membership on the natural points. For $t<\lambda$, $\iota$ on lower positions is $j$ with values below $\xi$, so these too are placed points. For a low label, the membership test on a placed point follows from transfer of membership in the whole mask, even if there are new indices in the enlarged child domain. Extra hits in a high mask were checked separately in §6. At $x(t)$ for $t\ge\lambda$, equation (3) identifies the entire child prefix with the answer for $b|t$, padded from that width. For $t<\lambda$ this follows from the actual lower calculation in item 3 of §4. This also gives the padding bound. Intervening widths follow by clipping at the next image cut. The projected roots now have all the rules by width induction, including the initial identity and cut prefixes since labels through $\kappa$ are fixed. The orbit reaches $D$ and then saturates. The root size test below $D$ is the seed test and above $D$ its length is less than $D$.

For precision, at width $D+1$ the rule really is the old $j$-rule. A label of $G_{\lambda+1}$ is identity, $P_\lambda$, or is given by a stopped tree on lower data with the single symbol $\lambda$ for a possible last hit. The last case has fewer than $\lambda$ nodes, with all lower codes bounded in $V_\lambda$, by regularity and the low length bound. Replace $\lambda$ by a tagged formal symbol. The resulting code belongs to $V_\lambda$ and the construction on it takes exactly its $j$-image with the symbol interpreted as $D$. This is $j(b)$ including its child rule. At width $D+\delta_0$ the same calculation on each small support in the first interval is exactly the direct limit calculation of §7 of the interpolation note. Thus the construction extends that particular earlier label. This proves Theorem 1.

## 8. A longer result with a changed domain of challenges

Here is a separate variant. Write $G^{\mathrm M}$ for the recursively built families with the last size rule changed to
$$
 \mu\le s,\quad \mu\text{ strongly inaccessible},\quad
 (\mu,s)\text{ contains no Mahlo cardinal},\quad d(a)<\mu
                 \ \Longrightarrow\ \ell a<\mu.                      \tag{5}
$$
A Mahlo cardinal here is strongly inaccessible with stationarily many strongly inaccessible cardinals below it. Use the new families for the child domains throughout. The actual starts of noncuts and the witnesses for the first outputs are still strongly inaccessible in the ordinary sense.

**Theorem 3.** Let $\rho$ be the first Mahlo above $\lambda$ in $N$. For these families the corresponding seed $P^{\mathrm M}$ has a single continuation of length $\rho$ at width below $j(\rho)$, in $N$. We have $\nu+\theta+\lambda<\rho<q$.

### Seed and absoluteness checks

The small-code argument at an inaccessible uses only the bounded branching at shorter widths and regularity. It is unchanged. Padding respects (5). A newly considered $\mu$ exceeding the old width already exceeds the old length, and for older $\mu$ the premise can only cease to hold. Agreement across the two model comparisons uses agreement on Mahlo status strictly below the closure height. Even at the width just above the closure height the models agree on Mahlo status at the height itself, since they agree on all subsets there.

For completeness, $\kappa$ is Mahlo in $V$. It is inaccessible by the critical point argument, and for every club $C\subseteq\kappa$, $j(C)$ contains $\kappa$ by closure of the club. The target sees $\kappa$ inaccessible. Elementarity gives a member of $C$ which is inaccessible in the source. In fact the same argument with Mahlo in place of inaccessible works since $M$ agrees at $\kappa$ about Mahloness. Thus there are unboundedly many Mahlos below $\kappa$. By transfer and agreement the same two properties hold at $\kappa_1,\lambda$, and in $M,N$ at $D$. Rank reflection at $q$ now puts $\rho$ below $q$. The analogous calculation gives $j(\rho)<J$.

For the image seed, if $\kappa<\mu<\kappa_1$ use the Mahlo value $j(\kappa)=\kappa_1$ to bound the length through the first Mahlo above $\mu$. For $\kappa_1<\mu<\lambda$ use $j(\kappa_1)=\lambda$. At equality $\mu=\kappa_1$ or $\lambda$ use the image of a Mahlo strictly between the preceding critical iterate and $\mu$. This is a Mahlo above $\mu$ hit at an index below $\mu$. For $\mu>\lambda$ the seed already has length at most $\lambda+1$. These checks apply at every prefix. The child definition remains the actual image rule on the new families. The marked-label calculation and the masks giving $q$ in the interpolation note are unchanged. In particular $q$ is still the same ordinal, given by evaluating $i$ of the lower seed enumeration at $\kappa_1$.

The endpoint argument of the earlier note also works with this rule. In moving a last position downward below $q$, choose a Mahlo between the common lower bound on the old data and the new position. This discharges (5) at every smaller $\mu$. Such Mahlos are unbounded in $q$ by reflection from $D$. The upward move, padding and the new root use the checks above.

### Construction

Work through width $\rho$. All labels starting below $\lambda$ have length less than $\lambda$ by (5). For a noncut starting at $d\in[\lambda,\rho)$, there must be a next inaccessible $\sigma(d)<\rho$ at or before its first output. Its length is strictly below $\sigma(d)$ by (5) at that cardinal. Thus every high moving domain is contained in the interval from its start up to the next inaccessible. The start and the first output can be very far apart.

Apply §4 to $I=[\lambda,\rho)$ with a unary predicate for its inaccessibles. The enlarged well-order has order type below $D$. Place its first point at $D$. At every later marked point use the least inaccessible at least the supremum of the successors of the previous placements. At each unmarked point use that supremum itself. This construction and the supremum $s$ of the successors of all the placements stay strictly below $j(\rho)$, which is regular, greater than $D$, and a limit of inaccessibles. The natural points of $I$ are cofinal in the enlargement, since each support has size below $\lambda$ and is bounded in $\rho$.

The position immediately following any placed point in an interval without a new mark is assigned consecutively, with suprema at limits. In particular starting at a mark and stopping before the next mark gives an unbroken interval. There may be gaps just before marked points. No high moving **domain** crosses one of those gaps, by the transferred domain bound. For each enlarged high label fix the full segment below its placed start, then place its moving outputs. This gives precisely the prescribed evaluations, since the moving domain occupies consecutive positions. Its first output is at least the next inaccessible above the placed start. Its moving length is below $D$, hence the full length is strictly below that next inaccessible. Use §2.1 for the canonical child rule. Restrictions and padding commute, including cuts in the gaps, as the masks and their canonical rules depend only on the retained hits. No claim that all target inaccessibles are marked is needed.

The rest is the low induction of §5.1 and the root construction of §7. For (5) at every width above $D$ the Mahlo $D$ itself separates every smaller $\mu$ from the width. Both the low output lengths and the root length $\rho$ are below $D$. The agreement at $D+1$ uses the same single-symbol argument. This proves Theorem 3.

## 9. Why a low length bound cannot finish this argument

Here is a necessary condition on any further continuation. It also explains a limitation of changing the size rule in §8. Use either of the two families in this note and its own seed. Put $p_0=P|(\lambda+1)$.

**Proposition 4.** For every $u<q$ there is a width $v<q$ and a label $b\in G_v$ with
$$
             b|(\lambda+1)=p_0,\qquad \ell b>\lambda,\qquad b(\lambda)>u.
                                                                        \tag{6}
$$
The label can in addition be required to have length at least the length constructed in the applicable theorem above. In fact its prefix may be prescribed as $P|z$ for any given $\lambda+1\le z<q$.

To see this, in $N$ we have
$$
                       V_q\prec V_D\prec V_T.
$$
For the second inclusion, $V_{\kappa_1}\prec V_\lambda$ holds in $V$ by transferring $V_\kappa\prec V_{\kappa_1}$ and using agreement. Apply $j$ to obtain $V_\lambda^M\prec V_D^M$, then apply $j\upharpoonright M$ to obtain the displayed inclusion. The first inclusion is the reflection at the generated point from the earlier note.

The label of Theorem 1 or 3 witnesses the desired assertion with width below $T$, since its value at $\lambda$ is $D$. The parameters $u,z,P|z$ and the relevant length are all in $V_q$. The entire smaller-family construction is computed correctly there by the small-code calculation. Reflect the assertion down to $V_q$. This proves (6). The proof works for any uniformly defined absolute variant with the indicated reflection and a single extension of length greater than $\lambda$ above the seed.

Now suppose $a$ really extends $P$ and has length $q$ or greater. Read $b$ by padding in its challenge domain and put $c=a*b$. The equations and projection law force
$$
 c|(D+1)=P*P,\qquad d(c)=\kappa_1,\qquad
                    c(D)=a(b(\lambda))>a(u).
$$
In particular $\ell c>D$. If $a$ has length exactly $q$, the resulting values at $D$ are cofinal in $\sup a\,''q$. If such an $a$ exists at a width below $T$, one can also reflect the assertion with any desired strict lower bound $t<q$ on the length of $b$, obtaining $\ell c>a(t)$ by evaluation. Thus the difficulty is forced by actual right challenges, even ones that agree with the old starter for arbitrarily long initial segments below $q$.

The construction of §5.1 relies on every low node having its entire child domain available from the lower sort $V_\xi$, where $\xi<D$. The forced $c$ above has a child domain that includes the full $G_D$ by padding. Extending the argument to that situation requires a rule for challenges beyond this lower sort. Merely placing additional intervals of high starts farther apart cannot provide it. This is the next obstacle to reaching $q$, even before asking for unboundedly many passes.

## 10. Unboundedly many forced gaps of inaccessible cardinals

There is a stronger obstruction in the same direction. All assertions below hold for either of the families. For a proposed extension $a$ define $a^-(t)=\sup_{u<t}a(u)$ at limit inputs.

**Theorem 5.** There is a set $S\subset q$ unbounded in $q$, independent of the proposed extension, consisting of points of cofinality $\lambda$, with the following property. If $a|(D+1)=P$ and $t\in S$ is below $\ell a$, then
$$
            [a^-(t),a(t))\ \text{contains an increasing sequence of }
                   D\ \text{strongly inaccessible cardinals}.          \tag{7}
$$
In particular $a(t)\ge a^-(t)+D$. A continuation through all inputs below $q$ incurs these gaps at $q$ distinct inputs, since $q$ is regular. The large gaps involve actual target inaccessibles, even though each input point in $S$ has cofinality $\lambda$ and exceeds $\lambda$.

### The test labels

Take $S$ to consist of the $t\in(\lambda,q)$ for which there is a $b\in G_{t+1}$ satisfying
$$
 b|(\lambda+1)=p_0,\qquad \ell b=\lambda+1,\qquad
                   \sup b\,''\lambda=b(\lambda)=t.                  \tag{8}
$$
The cofinality assertion follows from strict increase and regularity of $\lambda$.

To prove unboundedness, it suffices to produce this test at $t=\xi$ inside $V_D$. We have $q<\xi<D$ by the original prefix calculation. For example the seed prefix at $D$ is padded from $\xi$, since every input in $G_\lambda$ is padded from below $\lambda$ and its image is therefore padded from some width below $\xi$. The generated proper first moves below $D$, including $q$, are consequently below $\xi$.

Start with $P|\xi$, which has length $\lambda$ and cofinal range in $\xi$. Append the last hit $\xi$ at input $\lambda$. Here we use the endpoint construction in §4 of the interpolation note with domain endpoint $\lambda$. For clarity, it works also when the old width equals the new last position. Give $e$ and $P_\lambda$ their required answers and keep the old answers for challenges padded from $G_\lambda$. For a remaining challenge $y$ at $\lambda+1$, move its last position down to some $u<\lambda$ above the bounds on its stopped tree. One may choose a Mahlo between those bounds and $u$ in the variant. The resulting $y^u$ agrees below $u$ with the padded $y|\lambda$. Take the old answer to $y^u$ through position $j(u)$, and move that last position up to $\xi$. Its prefix at $j(u)$ is precisely the old child at $y|\lambda$, by the padding bound. All the lower projection and intersection checks are thus the last-position checks of the previous note. They only require $j(u)<\xi$. The root crosses through $\kappa,\kappa_1,\lambda,\xi$ to the marker. Its length $\lambda+1$ is legal since $\xi>q>\rho$ and every inaccessible above $\lambda$ exceeds $\lambda+1$. This gives (8) at $\xi$.

For each $u<q$, the assertion that a test exists above $u$ holds in $V_D$. Its parameters $p_0,\lambda,u$ lie in $V_q$. Reflect to $V_q$ to get a member of $S$ above $u$. One can require agreement with $P|z$ for any specified $z<q$ in the same way.

### The gap calculation

Take $b$ from (8), padded to the challenge domain, and put $c=a*b$. Since $a$ extends $P$,
$$
       c(D)=a(t),\qquad
       \sup_{i<\lambda}c(j(i))=\sup_{i<\lambda}a(b(i))=a^-(t).
$$
Hence $c$ embeds $[\xi,D)$ into $[a^-(t),a(t))$. For every inaccessible $d\in[\xi,D)$, its next inaccessible $\sigma(d)$ is still below $D$, since $D$ is a limit of inaccessibles. Challenge $c$ by the label with last hit $\sigma(d)$ at input $d$ from §2.1. The child starts at $c(d)$ and visibly moves it to $c(\sigma(d))$. The first-output rule makes $c(d)$ inaccessible. There are $D$ such $d$ by regularity of $D$. This proves (7). In particular a proposal that compresses the entire tail into fewer than $D$ target inaccessibles already fails at $\min S$.

There is a useful distinction between (2) and (7). In (2) the new space in one interval can be filled consecutively. In (7) the inserted segment of the answer itself must carry inaccessible starts and support the whole lower family through $D$. A candidate next construction can be tested first at the least $t$ satisfying (8), without having to produce a continuation through $q$ all at once.
