> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-overlap.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Persistent DD conflicts at every finite cutoff

26 December 2026

**The proposed incompatibility lemma is false.** In ZFC there is a single countable ranked family with full DD squares on $\omega+1$ in which the cutoff conflict of [the thinning note, §4](DD-thinning.md) occurs at every integer $n\ge2$. The right operand can be kept fixed. Every possible answer, regardless of its rank or membership in the family, exceeds the cutoff at a finite input while still taking a finite value.

Every finite set of labels in this example is nevertheless contained in a **finite** family with full answers. Thus the obstruction from the thinning argument needs its finite set of required labels. In §§5–7 I prove a stronger necessary condition for a failure of extraction. One fixed left label must have infinite visible length. A free finite-board operation eliminates arbitrary variation of the last visible prescription. In the case without a low-starting label visible at input $\omega$, two consecutive prescriptions must move together. I do not obtain $H(2)\Rightarrow\mathrm{DD}$ or a reversal to LT.

## 1. Setup and the construction idea

A mask is a strictly increasing list of visible positions, with the marker $s$ as every remaining value, including at $s$. Write $P_i$ for the cut fixing $[0,i)$ and saturating thereafter. Write $1$ for identity, $\delta A$ for the first move (default $s$), and $AB$ for $A$ after $B$. An answer to $A,B$ must have
$$
              \delta D=A(\delta B),\qquad D(A(x))=A(B(x)).
              \tag{1}
$$
DD asks, for each $k$, for a finite family on a finite order answering every pair at every input, with a starter $h$ moving zero and $h^k(0)$ visible. The four lists $(),(0),(1),(0,1)$ on two points work for one pass. For the left list $(1)$ use $(0)$ against $()$ or $(1)$ and identity otherwise. A left cut $P_i$ returns the right list clipped at $i$ if its first move is below $i$, identity otherwise.

In the infinite auxiliary problem we require all proper masks to cross (iterate from their first move to the marker in finitely many steps), and the answer to have lower ordinal rank than its proper left operand. A family with answers on every prescribed finite list is sufficient for the thinning argument. Our example gives the stronger all-input version.

Use the visible order $0,1,2,\ldots,\Omega$, where $\Omega=\omega$, and $s=\omega+1$. Call the natural numbers the low positions. Project to them by deleting the last entry $\Omega$ when present and replacing both $\Omega,s$ as outputs by the low marker. The projected identity is allowed at every cutoff. Otherwise a label is admitted at $n$ if all its low entries are at most $n$. Write $H_n$ for the admitted labels.

Set
$$
       B=(1,2),\qquad A_m=(0,m,\Omega),\qquad
       m=2,3,5,9,17,33,\ldots\quad (m\mapsto 2m-1).
$$
Every answer to $A_m,B$ has
$$
                         D(0)=m,\qquad D(m)=\Omega .
$$
Therefore $2m-1\le D(m-1)<\Omega$. For **each** $n\in[m,2m-2]$ the parents belong to $H_n$ and the answer does not. These integer intervals partition $[2,\omega)$. The argument even survives weakening the second equation to $D(m)\le\Omega$ as in §5. The short left list $(0,m)$ admits $(m)$ on the same right operand. The real question is whether all the long lists and their answers can be used together, including as left operands.

The construction below uses two copies of a smaller family, one above a fixed initial segment and one with shifted outputs only. Compare the binary construction in the project's minima note, §3. Here consecutive blocks share the point $m$, the last point of the lower finite order is sent to $\Omega$, and we have to close under replacements of last entries. Disjoint doubling would leave one missing cutoff between successive intervals. For classical context see [Dougherty and Jech on embedding algebras](https://arxiv.org/abs/math/9209202). Our construction does not impose left distributivity.

## 2. An answer convention

For a finite left list $a$ of length $r$ and right operand $b$ use the following rule $G(a,b)$.

* If $\delta b\ge r$, output identity.
* Otherwise let $d=a(\delta b)$ and fix all inputs below $d$. Impose $D(a(i))=a(b(i))$ wherever the right side is visible and $i\ge\delta b$. At unprescribed intervening inputs use the successor of the preceding value. End the list immediately after the last such prescription, or at the end of the fixed prefix if there is none.

The first moved prescription, if any, is at $d$. The rule can fail if an intervening string is too long. Whenever a solution exists, filling from the bottom fits between the prescribed anchors and gives a solution. Every moved visible prescription here is at a finite input. Indeed $a(i)=\Omega$ would put it at the last list entry, and $b(i)>i$ would then force saturation. When $d=\Omega$ the result is $P_\Omega$.

The rule uses just $b$ clipped at $r$. The output, unless identity, has no visible entry greater than the largest entry of $a$. For a nonempty answer whose last output equals that largest entry, the answer cannot be a cut. Such a cut would have first move greater than the largest entry. The empty left list always returns identity.

For an identity left operand use $G(1,b)=b$. For $P_\Omega$ on the left use the usual cut rule. On the right, $P_\Omega$ and identity are invisible to all finite left lists, so give identity answers there.

## 3. Finite stages

A stage $F_m$ consists of finite lists with entries in $[0,m]\cup\{\Omega\}$ and length at most $m+1$. Adjoin $1,P_\Omega$ separately. We maintain these properties.

1. The lists include $B,(0,m)$ and $P_i$ for $0\le i\le m+1$. They are closed under taking list prefixes and raising the last entry to any larger allowed value.
2. The rule $G$ succeeds and stays in the stage with the two extra labels adjoined.
3. The graph of edges $a\to G(a,b)$ between finite lists has no directed cycle. At this point ignore edges to $1,P_\Omega$.

For $F_2$ use all lists of length at most three from $\{0,1,2,\Omega\}$ except $(0,2,\Omega)$ and $(1,2,\Omega)$. For a short check, the following order puts every finite-list child earlier than its parent. Concatenated digits denote a list.
$$
 (),\ 0,\ 1,\ 01,\ 2,\ 02,\ 12,\ 012,\quad
 \Omega,\ 0\Omega,\ 1\Omega,\ 01\Omega,\ 2\Omega .
$$
Substitution in §2 checks the 13 lists, also verified by the companion script.

### The smaller finite board

Let $L$ be the lists in $F_m$ clipped at width $m+1$, with identity $e=P_{m+1}$ on this smaller order. By prefix closure these are also actual finite lists in $F_m$. On $L$ use the same rule with its own marker, denoting it by $g$. For a proper left list the finite answers agree with the old rule, with identity interpreted at the appropriate width. Indeed its entries are at most $m$ and it has length at most $m$. So $L$ is closed and the proper-left answer graph is acyclic down to identity.

We need one fact about its products. For $a\ne e$ in $L$ and $b\in L$, the product $ab$ is in $L$ and is either $a$ or reachable from $a$ by a nonempty path of proper-left answers. Replace $(a,b)$ by $(g(a,b),a)$, preserving its product by (1). Repeat until either factor is identity, which must happen by acyclicity. The surviving factor is on this path, possibly the original $a$. In particular $ab\ne e$.

### Enlarging the stage

Put $M=2m-1$ and define
$$
                 \phi(i)=m+i\quad (i<m),\qquad \phi(m)=\Omega .
$$
For a list $a$ let $\phi[a]$ mean applying $\phi$ to its entries. The new stage $F_M$ is the union of the following sets, allowing coincidences.

* Keep $F_m$.
* For each proper $a\in L$ ending in $m$, add $W_z(a)$ for $m<z\le M$, replacing just that last $m$ by $z$.
* Add $U(a)=P_m$ followed by $\phi[a]$ for all $a\in L\setminus\{e\}$. Here “followed by” means list concatenation.
* Add $V(a)=\phi[a]$ for all $a\in L$, including $V(e)=(m,m+1,\ldots,2m-1,\Omega)$.
* Add $A_m=(0,m,\Omega)$.

The length bound is $2m=M+1$. The $U$ copies supply the cuts through $2m$. The new $(0,M)$ is a $W$ copy. Prefix closure follows by cutting within a copy, with the extra prefix $(0,m)$ of $A_m$ already present.

To check last-entry raising, an old list can be raised first to $m$, then by $W$, or directly to $\Omega$. The exception when raising to $m$ gives $e$ is the old list $P_{m+1}$ itself. Its versions with the last entry raised come from $U$ of singletons. In $U,V$ raise the corresponding smaller entry using last-entry closure in $L$. Raising the last entry of a proper list in $L$ cannot make it $e$. The empty translated part of $U$ is the old $P_m$. For $W$ use another $W$ or the old raise to $\Omega$. This proves property 1.

Every new right list clipped at $m+1$ belongs to $L$. For $W$ this gives an old prefix. For $U$ it gives $P_m$ or $P_{m+1}$, and for $V$ it gives $()$ or $(m)$. For $A_m$ it gives $(0,m)$. Write $\pi b$ for this clipping.

## 4. Checking the interaction and ranks

Here and below, $G$ always uses full inputs in the large order. The small list product in $V(ab)$ is ordinary composition on width $m+1$.

**Old left.** Its length is at most $m+1$, so use the old answer to $\pi b$. In particular old finite left lists acquire no new outgoing edges.

**Left $W_z(a)$.** Its length is at most $m$. Compare with the old answer for $a,\pi b$. If the first move on the right is the last index of $a$, the new answer is $P_z$. If it starts later, use identity. Otherwise the first move is unaffected. If the square hits the old last entry $m$ as a moved output, replace that final entry of the answer by $z$, and otherwise leave the answer alone. In the hit case the prescription was at an input strictly below $m$, so the old answer is a proper member of $L$ ending in $m$. This is exactly the $W$ rule. The only changed input anchor of the left list is its last, where the moved right action already gives saturation.

**Left $V(a)$.** For $b$ arbitrary, calculate $d=g(a,\pi b)$, allowing $a=e$. Use identity if $d=e$ and $P_\Omega$ if $\delta d=m$. Otherwise use $U(d)$. The input anchors of the square are the images of the smaller anchors by $\phi$. Below the final point this is a translation, so the intervening successor fills are unchanged. A final prescribed output $m$ becomes $\Omega$. The exception for $\delta d=m$ is necessary since the first move itself then becomes $\Omega$. The case $a=e$ is immediate from the list $V(e)$.

**Left $U(a)$.** There are three cases.

* Against $U(b)$ use the same translated answer from $d=g(a,b)$, including the two exceptions. Everything before the translated block is fixed.
* Against $V(b)$ use $V(ab)$. The target product $U(a)V(b)$ has exactly the entries $\phi[ab]$. Their input indices are all below $m$, where $U(a)$ fixes the inputs, and the first move is zero. There is no interpolation in this case.
* For an old list, a $W$ list or $A_m$ on the right, if it fixes $[0,m)$ it is one of $P_m,P_{m+1}$ or $P_m$ followed by $\Omega$. These are $U$ copies of $(),(0),(m)$ respectively. Otherwise call it $b$. We have $b(m)\ge\Omega$ and $U(a)(\Omega)=s$. Thus $U(a)b$ saturates by input $m$. This product itself is the greedy answer, since its visible prescriptions are on the fixed input prefix of $U(a)$. To see membership, discard the final $\Omega$ of $b$ if present. The remaining list has at most one entry at least $m$, necessarily last. Entries below $m$ are unchanged. That last entry is either lost or replaced by a value at least $m$. The result is old or a $W$ copy. In detail, if the result ends above $m$ then replacing its last entry by $m$ gives an old list of length at most $m$, and a final $\Omega$ is allowed by old last-entry raising.

**Left $A_m$.** It sees only the first three positions of the right operand. If the first move is at least three, use identity. For first move two use $P_\Omega$. For first move one, use $P_m$ followed by $\Omega$ if $b(1)=2$, and $P_m$ otherwise. For first move zero, use $V(e)$ if $b(0)=1,b(1)=2$, use $(m)$ if $b(0)=1,b(1)>2$, use $(\Omega)$ if $b(0)=2$, and use $()$ otherwise. These are the immediate prescriptions from (1).

### No cycles

Along every edge between nonempty finite lists the largest entry is nonincreasing. The empty list only gives identity. A cut cannot lie in a cycle because an answer that is a nonempty cut has strictly smaller largest entry than its parent. Ignore cuts for the rest of the cycle check.

Old lists have no new children. An edge between new $W$ lists follows an old edge at the underlying lists, with unchanged $z$, hence these have no cycle. After these cases, $A_m$ can only point down to the other classes, and $V(e)$ can only point down to copies of proper smaller labels. For clarity, $A_m$ is neither an old nor a $W$ list, and cannot be a $U$ or $V$ list because of its initial $0,m$.

Among $U(a),V(a)$ for proper $a$, every edge decreases the smaller answer order, except possibly $U(a)\to V(ab)$ when $ab=a$. In that case it goes from $U$ to $V$ at the same smaller label. This uses the product fact in §3. Give $V$ the earlier place at a tie. A copy also occurring in an earlier class can be treated there, since all its outgoing edges have already been controlled. This proves property 3.

### Passing to the union

The rule for every fixed finite left list against every subsequent finite right list produces one of its old children. Hence no infinite descending path of answers can stay among finite lists. It would already occur inside one finite stage. An edge to $P_\Omega$ can occur only from a list containing $\Omega$. From $P_\Omega$ the next proper child has no $\Omega$ entry, so the path cannot return there. Identity terminates the path. The resulting well-founded relation supplies ordinal ranks. All finite lists cross by strict motion until saturation, and the cut at $\Omega$ crosses immediately.

Every finite stage, **including** $1,P_\Omega$, is a closed family on the original order. The extra cut on the left simply removes a last $\Omega$ from finite right lists. The union has all natural cuts and the cut at $\Omega$, so all visible positions are first moves. Every finite set of labels lies in a finite stage. This proves both persistence and the failure of persistence to imply irreducibility.

## 5. Two ways to discard more labels

There is a useful strengthening of the thinning argument. In the countable ranked family of [the selection note, §1](DD-selection.md), the starter $h$ fixes everything below $o=\delta h$, as do all other labels. We want to retain $d=h^k(o)<s$. Write $C$ for the visible first moves of the retained labels. Require the identity and require the usual lower-rank answers at proper left labels on every finite subset of $C$, with the following two allowances.

**Product rule.** We can omit the entire answer obligation for a pair when
$$
              \delta B<\delta A,\qquad AB(\delta A)=s.            \tag{2}
$$
Indeed $D=AB$ gives $DA=AB$ because $A$ fixes the inputs below $\delta A$ and $AB$ saturates on the rest. Also $\delta D=\delta B=A(\delta B)$. This allows $B(\delta A)$ to be visible. The test is intrinsic to the two labels, so it is unchanged on every restriction retaining their first moves and respecting the marker.

**Last value rule.** For a finite test set $X$, require the exact first move and all the usual equations, except that at the **last** $x\in X$ with $AB(x)<s$ we allow
$$
                          D(A(x))\le AB(x).                       \tag{3}
$$
Every tested saturation must still hold. If there is no tested visible value nothing changes. An answer for a larger test set remains an answer on a subset. In §§5–8 a lower-rank answer is allowed this flexibility.

To justify the rule, on a finite board freely adjoin the masks
$$
 J_{p,z}(u)=
 \begin{cases}
   u & u<p,\\
   z & u=p,\\
   s & u>p,
 \end{cases}
 \qquad p<z\le s .
$$
These include all proper cuts. With $J_{p,z}$ on the left and arbitrary $B$ on the right, there are three cases.

* For $\delta B<p$ use $J_{p,z}B$ by (2), since $B(p)>p$.
* For $\delta B=p$ use the cut at $z$, allowing identity at the marker.
* For $\delta B>p$ use identity.

With arbitrary $F$ on the left and $J_{p,z}$ on the right, use $J_{F(p),F(z)}$ if $F(p)$ is visible and identity otherwise. These formulas follow by evaluation before, at and after $p$. Thus these extra masks create no further generator obligations once we take products.

If $u=D(A(x))<AB(x)=z$ in (3), postcompose $D$ with $J_{u,z}$. Earlier tested values are strictly below $u$ and tested saturations stay saturated. Its first move is unchanged since $\delta D\le u$. Indeed an error cannot occur at $x<\delta B$, where $A(x)<A(\delta B)$ for a visible product and the value is fixed. At $x\ge\delta B$ use extensivity. This proves the rule, including when clipping later sends $z$ to the marker.

Call such a retained set a family of generators. Do not assign ranks to the extra products or to the $J$ masks. On a pair using (2) the first-move image is already present, so the usual invariance $A(C)\subseteq C\cup\{s\}$ still holds. In particular the orbit through $d$ is present whenever $h$ is.

**Why this suffices.** If only finitely many retained first moves precede $d$, use the finite order of first moves through $d$, clipping larger outputs to a new marker. Ask for that whole finite test set on the pairs still requiring answers. If (3) is strict, both values in it are first moves by invariance. After clipping, the discrepancy disappears or we can correct it as just described. Adjoin every $J_{p,z}$ and close under ordinary products on this finite order. All generator pairs now have answers in the monoid. For a generator on the left and a word on the right, multiply the answers in the order of the word. The first-move law follows from $\delta(FG)=\min(\delta F,\delta G)$ and monotonicity. For a word on the left transport the right word successively through its factors, innermost first. This proves DD at $k$. No extra application operation is assumed.

Suppose there is **no** such extraction from the given ranked family. As in §2 of the thinning note, there is a family of generators $\mathcal H$, a finite required set $E$ containing $h$ and the identity, and a cut $t\le d$ with the following properties.

* Its visible first moves below $t$ have order type $\omega$.
* Every further family of generators inside $\mathcal H$ containing $E$ still has infinitely many such first moves.

Here is the argument with the exception included. Minimize the length of an initial segment of the original first moves below $d$ in which infinitude is forced by some family and some finite requirements including $h$. It is a countable nonzero limit. Exhaust it by shorter prefixes. At step $j$ shrink the current family to one finite on prefix $j$, retaining the finitely many labels required so far. This is possible by minimality over all families and finite requirements. For every pair of those labels needing an answer, retain one on all their current first moves. Use the enlarged finite set at the next step. The union of the retained finite sets is a family of generators since any finite request is included at some step and (3) passes to subsets. Exception (2) depends only on the pair. The union lies in every successive smaller family and is finite on each shorter prefix. Infinitude on the original segment persists even under further thinning with the initial requirements. This proves both assertions.

Renumber $C=C(\mathcal H)$ in increasing order, with the first $\omega$ positions called low and the rest high. In particular $\omega$ is visible since $d$ is retained. Use $s$ for the renumbered marker. Proper labels still cross, since their first moves belong to $C$ and all subsequent orbit points are retained until saturation. A label starting low has a finite low list. Some finite iterate starting low leaves the low positions, so there is a finite input whose value is high or saturated. A label starting high fixes every low input.

## 6. A fixed left operand is necessary

At cutoff $n$ let $H_n$ consist of every label fixing all low inputs and every other label whose low list has all entries at most $n$. For a fixed $n$ define $S_n$ by induction on the given ranks.

* Identity belongs to $S_n$.
* A proper $A$ belongs to $S_n$ if $A\in H_n$ and for **every** $B\in H_n$ outside exception (2) for this $A$, on every finite test set in $C$, there is a lower-rank answer belonging to $S_n$.

Challengers can come from all of $H_n$, even from outside $S_n$. This makes the definition one-sided and the recursion legitimate. Each $S_n$ is a family of generators, since the tests on its own first moves are among the tests allowed here. Its low first moves are at most $n+1$. Thus $E$ is never contained in $S_n$ in the situation of §5.

**Fixed-left lemma.** There is a single proper $A$ with infinitely many visible inputs, and infinitely many increasing cutoffs $n$, with requests $B_n\in H_n$, $X_n\subset C$ finite, for which no lower-rank answer lies in $S_n$. The pair does not satisfy (2). Any preassigned finite set of lower-rank labels eventually fails to answer these requests. If $A$ starts low, the visible high outputs of $AB_n$ **other than the last visible output** escape every fixed finite set. That is, eventually each product has such an output outside the set, with another visible value following it.

**Proof.** Some member of the finite set $E$ fails membership infinitely often. Take $A$ of least rank among **all** labels failing infinitely often. Every label eventually belongs to $H_n$, so eventually a failure at $A$ supplies a request as stated. Each fixed lower-rank label belongs to $S_n$ for all sufficiently large $n$ by minimality. This proves the assertion about finite sets.

If $A$ has finite visible length $r$, the whole square and first-move problem it poses depends only on $B$ clipped at width $r$. There are at most $2^r$ possibilities. For each occurring request type take an available lower-rank answer on all inputs below $r$. The remaining equations are automatic by saturation. This finite collection contradicts the preceding paragraph. In particular $A$ is visible at every finite input.

Now let $A$ start low. Its low range is finite. If infinitely often all the nonfinal visible high outputs of $AB_n$ were confined to the same finite set, then the products on that subsequence would take at most a fixed finite number $q$ of visible values, allowing one more for the last. They saturate by input $q$. Necessarily $\delta B_n\le q$, since otherwise $AB_n(q)=A(q)$ is visible. There are only finitely many choices for the length, the product before its last visible output and the value $A(\delta B_n)$.

For each such type with a nonempty product choose the **least** occurring final output. Take a lower-rank answer for that representative on inputs through $q$. Monotonicity of $DA$ gives the entire saturated tail. By (3) this one answer works for every product of the type, including on arbitrary smaller or different test sets. Empty products need just one answer per first move. This finite set of answers contradicts the choice of $A$. $\square$

The failure really does propagate down to an immediate escape from $H_n$. Start at this $A\in H_n\setminus S_n$ and follow any failing request to any of its lower-rank answers still in $H_n$. Every such answer is outside $S_n$. Take a reachable label of minimum rank, allowing a path of length zero. It has a failing request all of whose lower-rank answers leave $H_n$. The intermediate right challenges need only belong to $H_n$. This explains why the fixed-left test is necessary and why it is not a converse.

In the example of §§1–4 **every fixed label eventually belongs to $S_n$**. The cut $P_\Omega$ is admitted at every cutoff, since (2) handles earlier first moves and the remaining challenges give identity. Every finite left list has only finitely many children under the rule of §2 over the entire union. Rank induction gives eventual membership for it too. Thus the new necessary condition distinguishes the example from a failure of extraction.

## 7. Two consecutive values in the first infinite interval

Here is a dichotomy in the family $\mathcal H$ of §5. At least one of the following occurs.

1. A label $F$ with $\delta F<\omega$ has $F(\omega)<s$. In this case $F(\omega)\ge\omega\cdot2$, since infinitely many finite inputs already have distinct high outputs.
2. There is a fixed $A$ starting low, visible on every finite input and saturated at $\omega$. Put $r=\min\{i:A(i)\ge\omega\}$. For some fixed $j$ with $j+1<r$ and a subsequence of the failing requests in §6, the following holds.
$$
  B_n(j)=y_n<z_n=B_n(j+1)<\omega,\qquad
  B_n(j+2)\ge\omega,\qquad y_n\longrightarrow\omega .          \tag{4}
$$
In particular, $r\ge2$. The first move of $B_n$ can be held fixed. With $p=A(j)$ and $q=A(j+1)$, a single pair of fixed finite inputs $p<q$ of every answer to the enlarged tests has to satisfy
$$
         D(p)=A(y_n)<D(q)\le A(z_n)<s.                          \tag{5}
$$
Both prescribed bounds here are high, after discarding finitely many terms. For an exact square we have $D(q)=A(z_n)$.

**Proof.** Assume alternative 1 fails. Then every high-starting label belongs to every $S_n$. Induct on its rank. With a low-starting right operand, (2) applies, as that operand saturates at $\omega$. With a right operand fixing all low positions the answer also fixes all low positions by the first-move law. Apply induction. Thus the $A$ of §6 starts low and has visible length exactly $\omega$.

A failing challenge has $\delta B_n<r$, since otherwise all its lower-rank answers fix the low positions. For any label $B$ with $\delta B<r$ we have
$$
                              B(r)\ge\omega.                     \tag{6}
$$
If $B(r)<\omega$, then $AB(r)<s$ and (2) cannot apply, as $\delta A\le r$. Test the square at $r$. The answer starts at $A(\delta B)<\omega$ and is visible at $A(r)\ge\omega$, even under (3). This contradicts failure of alternative 1.

Now $AB_n$ has length exactly the low list length $l_n$ of $B_n$, since $A$ is visible precisely on the finite inputs. By (6) this length is at most $r$. Pass to a subsequence with fixed length $l$ and fixed first move. Section 6 gives $l\ge2$ and forces $B_n(l-2)$ to tend to infinity. Indeed, a uniform finite bound infinitely often would confine every nonfinal product entry to the image of a fixed finite set under $A$. Take $j=l-2$. Enlarge the tests to include $0,\ldots,l$. Failure persists because (3) passes to subsets. This proves (4) and (5). $\square$

**A further restriction on the gap.** Still assuming alternative 1 fails, suppose a low-starting $D$ first reaches a visible high value at the finite input $a$. For every $F$ with $\delta F<a$,
$$
                          D(F(a))=s.                             \tag{7}
$$
Otherwise (2) is unavailable since $\delta D\le a$. Answer at $a$. The new label starts at $D(\delta F)<\omega$ and is visible at $D(a)\ge\omega$, impossible. The proof of (6) was this argument for $A$.

For an answer in (5) we have $\delta D=A(\delta B_n)<\omega$. Its first high input $a$ is at most $p$ and at least $\delta D$. Pass to a subsequence and choose answers so $a$ is fixed. Then **every** label starting below $a$ sends $a$ strictly beyond $q$, since $D(q)$ is visible. In particular, if $a>\delta A$, then $A(a)>A(j+1)$, so $a>j+1$. This can be used to reject proposed configurations without choosing the entire answer table.

These statements concern the first $\omega$ positions **after thinning**. The test at $\omega$ is on the order of the retained first moves. An ambient ordinal named $\omega$ does not play this role in the large-cardinal construction.

## 8. Why the last position matters

Here is an example with a fixed infinite left operand receiving arbitrarily large distinct high prescriptions at one input. Use visible order $\omega\cdot2$ with marker $s=\omega\cdot2$. Take all cuts and identity, all singletons $(u)$ for $0<u<s$, all $K_v=(0,v)$ for $\omega\le v<s$, and
$$
        T_i=(1,\omega,\omega+1,\ldots,\omega+i-1)\quad(i<\omega),
        \qquad T_\omega=(1,\omega,\omega+1,\ldots).
$$
Here $T_0=(1)$. Each proper label crosses. For positive finite $y$ the pair $T_\omega,(y)$ forces $D(1)=\omega+y-1$ with $\delta D=1$ in an exact square. There is no visible value of the product after that. A single answer $K_\omega$ suffices for all of them under (3).

For completeness, the example is fully ranked even with exact equations. Form a group for each visible $v$ by first putting the cut $P_v$ there, then $(v)$ if $v>0$, then $K_v$ if $v$ is high, then $T_{i+1}$ if $v=\omega+i$. Order these groups by $v$, put identity first overall and $T_\omega$ last. The following rules decrease that order at every proper left label.

* A cut uses the right list clipped at the cut when the right first move is earlier, and identity otherwise. A singleton $(u)$ uses $P_u$ when the right first move is zero and identity otherwise.
* $K_v$ against a right operand starting at zero gives $(v)$ if the right initial value is 1, and the empty list otherwise. Against first move 1 use $P_v$. Against any later first move use identity.
* For $T_i$ with $0<i\le\omega$, a right operand starting at zero gives $K_{T_i(b(0))}$ when $T_i(b(0))$ is visible, and $P_1$ otherwise. Indeed $b(1)$ is high or saturated for every such right operand. Against a right operand with positive first move $b_0$ use the cut at $T_i(b_0)$, interpreting the cut at $s$ as identity. Such an operand is a cut, a $K_v$ or identity.

Every finite selection is contained in a finite closed family. Keep identity and $T_\omega$, all finite-index cuts and positive singletons through $N+1$, and the high groups through $\omega+N$ for sufficiently large finite $N$. The answer rules stay within these bounds. In particular the varying prescriptions at one terminal input do not by themselves obstruct extraction.

There is a sharp limitation to a free change of the **penultimate** value. At width five the complete family in §6 of the thinning note contains $(0,2,4)$ and $(1,2)$. Increasing just the middle entry of the former to give $(0,3,4)$ would force an answer against $(1,2)$ with $D(0)=3$ and $D(3)=4$. Strict increase makes this impossible. The rule in §5 cannot be iterated backwards by freely raising individual entries.

## 9. Verification and decision

The accompanying Python script checks the finite stages independently by evaluating products, first moves, membership, prefix and last-entry closure and the directed graph of answers. It groups right operands by clipping at the left length. At $m=2,3,5,9,17,33$ there are respectively $13,24,53,154,567,2572$ finite lists. The last stage covers $6{,}615{,}184$ finite-list pairs in $549{,}065$ distinct requests and witnesses the required conflicts through cutoff 32. The induction in §§3–4 proves the statement for every finite cutoff. The script also verifies 75,772 ordered instances of the $J$ formulas against all masks at widths one through nine, the five-point counterexample, and finite truncations of the second example with up to 205 proper masks.

**Decision.** Stop trying to exclude a sequence of local conflicts by comparing adjacent cutoffs alone. The first example permits the whole sequence. The useful alternatives now concern a low-starting label still visible at the first limit, or one fixed infinite left operand with the paired variation (4)–(5) and the restriction (7). In the second case there is a finite bound on the number of inputs in each product of the failing subsequence even though its penultimate value escapes. The next question is whether the selection can control these pairs of outputs together. Merely making the final value larger is already free.

All reductions here after the ranked-family input are in ZFC. The auxiliary families and the two extra permissions change the proof of finite extraction only. The finite statement still requires both original equations at every input. There is no proof here that 2-hugeness rules out either remaining alternative, and no separation from LT.
