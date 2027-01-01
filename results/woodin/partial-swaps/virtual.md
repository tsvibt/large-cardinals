> **Provenance.** Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/virtual.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for three claims, which are checked by a second reader (Claude, claude-opus-5-6), assuming published results of Dimopoulos, Gitman and Nielsen: T_m proves P_m (section 3); ZFC proves that P_m implies Con(T_(m−1)) (sections 4 and 5); ZFC proves that P is equivalent to Con(T_fin) (section 6). Changes at import: 3 links remapped, description of internal commit searches restated. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-ps-virtually-woodin-summary.md](../../../reviews/2026-12-31-claude-ps-virtually-woodin-summary.md), for those three claims only.

# Partial swaps and virtually Woodin cardinals

31 December 2026 · Paper draft for review · No Lean verification

Can we move the letters of a block past its end while preserving a greedy independent set, if we only have to **extend a partial matching by one requested letter at a time**? Two different extensions can disagree. Their labels have to belong to one named family.

This is a variant of [Greedy Words with swaps][S]. It changes the proposed consistency scale from ordinary Vopěnka to **virtually Woodin**. The upper proof chooses the family before the requests. The lower proof uses that family as a forcing notion inside a reconstructed model. Asking for individually feasible finite requests would lose this argument.

## 1. Finite question

Given positive $m$, $n\ge 3$, $d\ge 2$ and a set $F$ of ordered triples of distinct positions in $[2d]$, find the following.

* A finite chain $A$ split into $m$ successive nonempty intervals. Each letter $a$ names a matching $M_a$ on earlier letters. Write $s_a$ for the permutation swapping its pairs, fixing all other letters, and $D_a$ for the set of moved letters.
* Nested sets $X_0\subseteq\cdots\subseteq X_n=A$ with all interval minima in $X_0$. In each interval $I$ the records $b_i=\max(X_i\cap I)$ must strictly increase. Put $X_{-1}=\varnothing$.
* A set $K\subseteq A^d$. Join two distinct words by reading their concatenation, lexicographically larger word first. They are neighbors if for **each** triple in $F$ some two letters read there agree or the first letter swaps the other two.

**Greedy rule.** For $l<n$ require $s_a(x)\in X_{l+1}$ for $a,x\in X_l$. For $w\in X_l^d$ require
$$
 w\in K\quad\Longleftrightarrow\quad
 w\text{ has no earlier neighbor in } K\cap X_{l+1}^d.
$$

**Partial swaps.** In each interval $I$, for $0\le i<j<n-1$ put $B=[b_i,b_j]$. Some $a\in X_{j+1}$ must have $D_a\cap X_{j+1}\ne\varnothing$ and satisfy both conditions.

1. For $b\in D_a\cap X_{n-1}$ every pair of $M_b$ joins a letter of $B$ to a letter of $I$ above $b_j$. Applying $s_b$ letterwise preserves membership in $K$ in both directions on words over
   $$
   X_{n-1}\cap\big(A_{<b_i}\cup (B\cap D_b)\cup X_{i-1}\big).
   $$
2. For $j+1\le l<n-1$, $b\in D_a\cap X_l$ and $x\in B\cap X_l$, some $c\in D_a\cap X_{l+1}$ satisfies
   $$
   M_b\subseteq M_c,\qquad x\in D_c .
   $$

Write $P_m$ for the assertion for all $n,d,F$ at this $m$, and $P$ for $\forall m\ge1\,P_m$. The index letter $a$ and the labels $b,c$ can be outside $I$.

**Example.** Take $m=1,n=4,d=2,F=\{(1,3,4)\}$, $A=\{0,\ldots,27\}$, $X_0=\{0,1\}$, $X_1=\{0,1,2\}$, $X_2=\{0,1,2,3,4,5,6,10\}$ and $X_3=A\setminus\{27\}$. Only $(0,0)$ is kept since every other word sees it. Here are all nonempty matchings.

| Label | Pairs |
| --- | --- |
| 5, 6 | $(1,3)$ for 5 and $(1,4)$ for 6 |
| 7, 8 | add $(2,4)$ to 5 for 7 and $(2,5)$ to 6 for 8 |
| 10 | $(5,6),(7,8)$ |
| 21, 22 | $(x,x+10)$ for $1\le x\le10$ |
| 23, 24 | $(x,x+10)$ for $2\le x\le10$ |
| 25, 26 | $(21,22)$ for 25 and $(23,24)$ for 26 |

The three family names in order are $10,25,26$. For block $[1,2]$, labels 5 and 6 give incompatible answers at 1, yet both extend to 2. 
A more sensitive test uses the same 28 letters and the same matchings with $F=\{(1,2,3),(1,2,4)\}$. The greedy set consists of $(0,0)$ and all $0<x<y<28$ as ordered pairs, 352 words in total. The two extensions send $(1,2)$ to $(3,4)$ and $(4,5)$, both kept. Changing label 8 to $\{(1,4),(2,3)\}$ still extends label 6 and covers 2, but now $(1,2)$ goes to the rejected $(4,3)$. This breaks preservation. The three chosen families have maximum destination counts $2,1,1$ in the original example. These are counts for this witness, with no claim of minimality.

Run [virtual_check.py](virtual_check.py) with Python 3 and assertions enabled. It checks both examples, including the stronger global preservation of §6, and rejects the reversed extension. The check is silent on the general implications.

## 2. Claim, size and controls

Let $T_m$ be ZFC plus at least $m$ virtually Woodin cardinals in the sense of [Dimopoulos, Gitman and Nielsen][DGN], Definitions 4.1–4.3. Put $T_0=\mathrm{ZFC}$ and $T_{\rm fin}=\bigcup_{m<\omega}T_m$ with separate numeral axioms. The paper arguments below propose
$$
 T_m\vdash P_m,\qquad
 \mathrm{ZFC}\vdash P_m\to\operatorname{Con}(T_{m-1}),\qquad
 \mathrm{ZFC}\vdash P\leftrightarrow\operatorname{Con}(T_{\rm fin}).
$$
The fixed-$m$ implications leave a one-cardinal gap. No reduction of the comparison base to PA is claimed.

**Thinning.** A primitive recursive bound for $|A|$ is $q_n$ where
$$
 q_0=2m,\qquad q_{l+1}=q_l+m+2H+(1+H)q_l^2+dq_l^d,\qquad H=mn^2 .
$$
Retain minima and first records, then form $Y_{l+1}\subseteq X_{l+1}$ by keeping $Y_l$, next records, swap images of pairs in $Y_l$, and one earlier kept neighbor for each rejected word over $Y_l$. For each jump with $j=l$ add its index and one starting member. For jumps already introduced and $l<n-1$ add one extending label for every current member and requested current point. Use original supports in making these choices. Restrict all matchings to $Y_n$ and keep the induced $K$ there. A retained support membership used in the construction involved two labels both present by $Y_{n-1}$, so the corresponding partner was kept at the next step. This also retains the new pair covering a requested point. Restriction preserves inclusion, and triples on retained letters are unchanged. Tested words and their needed images use the same letters as before, and a new earlier kept neighbor cannot appear. This proves the bound, yielding a $\Pi^0_1$ presentation for the diagonal.

**Controls.** If extension is dropped, use just empty members in each designated family. To see that the whole problem then has an elementary solution, first take all labels with empty matchings except a single label swapping two earlier labels with empty matchings. Start with all three in $X_0$, in the first interval. Use $\omega\cdot m$ with its natural intervals and the greedy set on all words, then sample by the greedy rule, increasing records each time. If preservation is dropped, the same countable alphabet works. Preassign a family of two duplicate full increasing block matchings for every finite block in each interval, taking fresh names above all relevant endpoints by a countable enumeration. Those matchings extend themselves. Sample as before. If all the partial matchings in each family were pairwise compatible, the union inside the lower proof would already be an actual map. The permission to disagree is the point of this variant.

## 3. Upper proof

We use [DGN, Proposition 4.4 and Theorem 4.5(iii)][DGN]. A virtually Woodin $\delta$ is inaccessible. For each predicate on $H_\delta$, there are unboundedly many $\kappa<\delta$ virtually extendible below $\delta$ for that predicate. For unboundedness one may add a named ordinal bound and use a source height above it, since moving $\kappa$ past that height would move the named bound if $\kappa$ were too small. In particular, for every $t\in[\kappa,\delta)$, in a set forcing extension there is an increasing map of $t+1$ into $\delta$ fixing all ordinals below $\kappa$, sending $\kappa$ above $t$, and preserving any prescribed finite list of relations on $\delta$ coded together in the predicate before choosing $\kappa$. Use a regular source height above $t$, coding the relations by tagged tuples and including a tag for the ordinals below $\delta$. The last tag ensures that all the images are below $\delta$ even if a target height is allowed to exceed it. The image of $t$ gives a bound below $\delta$ which can be decided by strengthening the forcing condition.

Take $m$ such cardinals, with largest $\lambda$. Use the ordinals below $\lambda$ split at the others. Before computing any greedy set, put into this alphabet a named family for **every nonempty bounded collection of finite matchings on a bounded set of letters**. For each matching in the collection take two fresh labels above its endpoints carrying exactly that matching. Take a further label swapping the two copies for each member. All unused labels carry empty matchings. There are only $\lambda$ collections since $\lambda$ is inaccessible and the matchings in any one bounded collection number fewer than $\lambda$. At each step fewer than $\lambda$ labels have been used, so the choices are possible. The index matching can be infinite at this stage.

Now compute the greedy independent set $K$ in lexicographic order on $\lambda^d$. Build the finite stages in the ground universe. Choose each record $b_i$ in an interval ending at $\delta$ above all provisional points there, using a good critical point for the following relations on $\delta$. Include $K$ restricted to that prefix and all its sections formed by fixing any coordinates to letters from $X_{i-1}$, even ones outside the prefix. There are finitely many, coded without using external letters as parameters in the embedding.

When $b_j$ has been chosen, for each earlier $b_i$ in that interval take a name for a virtual jump through $b_j$ as above. Fix a forcing condition deciding a bound on its range below $\delta$. In the ground universe take the collection of all finite parts of its graph on $[b_i,b_j]$ simultaneously forced by some stronger condition, viewed as matchings. The empty matching belongs to the collection. From every member and for every requested point of the block, strengthen its witnessing condition to decide that point. The result extends the member. Each finite part preserves the required $K$ bits on its covered letters together with the fixed prefix and earlier parameters, since a single condition witnesses the entire finite part. This is one of the collections already labeled.

At each step include the images required by the greedy rule, an earlier kept witness for each rejected current word, the new family labels and a starting member of each, and extending labels for every applicable current member and request. Choose next records last. This needs only finitely many choices at each step. Initially include the interval minima. Restrict to the final stage as in §2. The earlier-pair closure keeps the support memberships and new matching pairs needed through the penultimate stage. Thus all finite requirements hold in the ground universe. No generic jump itself was placed in the alphabet.

## 4. From the finite problem to a linear order with partial symmetries

We adapt the [swap coding][swap-proof] and [original greedy interpretation][GW]. Details are included because the distinction between an external family and an internally available one is essential. Work in ordinary ZFC metamathematics, assuming $P_m$.

For fixed $d,F$, take a nonprincipal ultraproduct of witnesses with $n$ tending to infinity and let $L$ be the union of the stages of standard index. Carry over the order, intervals, swaps and $K$. This union is closed under the swaps. The records at standard indices are cofinal without maximum in each interval. For each standard $i<j$ the designated family at those records exists in $L$, has a starting member, and preserves the indicated $K$ bits for words in $L$. For any of its members in $L$ and any point of the block in $L$, choose a common sufficiently late standard stage. The extension at the next stage belongs to $L$ and preserves all the old pairs visible in $L$. The greedy equation holds on all $L^d$ with neighbors sought anywhere in $L$. An omitted word has a witness one stage later, and a conflict between two kept words would already appear together at a standard stage. The order can be externally ill-founded.

### The formulas available from one graph

Write $D(u,v,w)$ for the ternary test in §1. We give the finite compilation used here. A finite number of first-order queries over $<,D$, and queries obtained by successively introducing relations defined by recursion referring to strictly smaller indices in $L$, can all be represented by designated words in **one** graph. What is asserted for recursion is the local defining equation, with no assumption of actual well-foundedness. Here are the details.

* With distinct fixed source tags, the conjunction $D(x,y,z)\land D(y,x,z)$ says that two entries agree, since on three distinct letters the two required swapping labels would each be larger than the other. Call this test $U$. Testing $U(x,y,p)$ for three distinct tags $p$ gives equality.
* To get $x=y$ or $z=w$, take five disjoint tag pairs $(p,q)$. For each pair introduce fresh existential letters $b,u,v$ with
  $$
  U(p,q,b),\ U(x,y,u),\ U(z,w,v),\ U(u,p,b),\ U(v,q,b).
  $$
  For $x=y$ take $(b,u,v)=(q,p,z)$, and for $z=w$ take $(p,x,q)$. If both fail a tag pair avoids all four arguments. Then $u,v$ are each among their corresponding two inputs, forcing opposite choices of $b$.
* A test $D(a,x,y)$ or $s=t$ becomes $D(a,x,z)$ and $(z=y\lor s=t)$ with a fresh $z$. Thus a disjunction of alternatives, each a conjunction of equalities and $D$ tests, is available. Take a chain of variables starting and ending at different tags with one link per alternative. For every atom of that alternative allow the atom or equality along the link. Some link must change, and a single successful alternative suffices. Put all auxiliary witnesses in a suffix of the second word. Repeated positions in a $D$ atom give a tautology and can be omitted.
* Use heads with slots for tags, phase, stage, gate, comparison, flag and data, followed by this suffix. A transition tests the source phase, gate and flag, copies all tags, and prescribes target slots by equalities except explicitly free data. Use increasing tags as control values and the least tag for padding. The source suffix is ignored. Every allowed transition changes the head, so whether its target is earlier is determined before the suffix. Thus at any correctly formatted head the greedy bit is independent of the suffix. It is the NOR of the bits at the allowed earlier target heads.
* Within a stage use decreasing gates. A terminal with no transitions is kept. A conditional transition to a lower terminal tests equality or $D$, with a negation to correct the sign. To test $x<y$ start with comparison slot $y$, allowing a target with the same gate but comparison slot $x$ and a higher terminal flag. This is earlier exactly on success. Existential quantification frees one target data slot and negates the NOR result. Boolean combinations use NOR. A call to a previously constructed relation decreases phase. A recursive call targets the highest gate of the same phase at the requested stage, from a lower gate. The earlier-target condition permits this precisely for a strictly smaller stage. Using negation around that transition gives the guarded positive reference. All root queries use only tags and their actual arguments. This implements a fixed finite collection of definitions and queries, with tags chosen in the first interval in $L$ after passing to the limit.
* Least elements for nonempty definable unary sections can be required in each finite fragment. For a requested formula $R(x,\vec p)$ introduce a new recursive query $C(x,\vec p)$ asserting $R(x,\vec p)$ and absence of earlier $C(y,\vec p)$. If $R$ holds somewhere, the equation gives a $C$ there or earlier. No earlier $R$ can precede this $C$, since it would in turn give an even earlier $C$.

For each finite list of the resulting tests, given any finite parameters and a bound in an interval, take a record $c=b_i$ above the bound and all tags from that interval with the parameters in $X_{i-1}$. For any subsequently specified $t\ge c$ in the interval take $j>i$ with $b_j\ge t$. Let $a$ be the family name for $i,j$. For $b\in D_a$ define the partial map
$$
 f_b(x)=s_b(x)\quad\text{on}\quad L_{<c}\cup([c,t]\cap D_b).
$$
It fixes $L_{<c}$, sends the covered block points above $t$ in the same interval, and preserves all the requested tests on that domain with the parameters kept fixed. Include order as one such test. Parameters above the interval are available because of $X_{i-1}$. Earlier parameters in the interval lie below $c$. From each $b$ every single $x\in[c,t]$ can be added by another member retaining all pairs on the old domain. This remains true if $t<b_j$, since we only restrict the maps. These facts about a nonempty $D_a$ are first-order assertions about $L$ and the swaps.

### Obtaining one structure

Use an ordinary language with $<,D$ and relations $Q,U_0,E$ for pairing, active letters and membership. Treat interval boundaries as extra point parameters, always below the chosen bound when used by a bounded coding instruction. We seek least elements for nonempty definable classes, the family assertion of the previous paragraph for every finite list of ordinary formulas with arbitrary parameters, and the bounded coding properties below. A jump may depend on the finite list. The formulas being preserved do **not** name the chosen records, or a special set of all good critical points.

Here is the finite satisfiability argument supplying the coding, following [GW §§6–7][GW].

1. Order pairs by maximum and then lexicographically. At stage $r$, put $Q(x,y,r)$ exactly when the earlier stages are all occupied and list exactly the predecessors of $(x,y)$. This uses only earlier references. The graph through each stage is an isomorphism between an initial segment of indices and an initial segment of pairs, allowing a tail of unoccupied indices. The induction follows by including the least failure query for this assertion. There is no missing pair. Otherwise minimize maximum and then the two coordinates to obtain the first missing pair. Choose a critical point $c$ in the top interval above both coordinates preserving $Q$. Each predecessor has index below $c$, since a unique index at or above $c$ could be moved by a partial map covering that index while fixing the two inputs. All occupied indices therefore lie below $c$. The first unoccupied one would have precisely the graph needed to list the missing pair. Write $p(x,y)$ for the resulting index. Conversely an index below such a $c$ has both components below $c$ by the same argument, extending a single member twice if needed, at an endpoint covering both components.
2. Reserve $o(r)=p(r,0)$ where $0$ is the least letter. These are strictly increasing and cofinal by inverse closure from step 1. In a second recursion at $\alpha=o(r)$ activate $\alpha$ with members exactly $o(s)$ for $s<r$. At nonreserved $\alpha=p(t,z)$ let $z$ decode, by iterated pairing, a nonzero instruction tag, a bound $u$ and parameters below $u$. Use a fixed finite list of instructions. Require $u<\alpha$, along with all necessary payload data below $\alpha$. For the instruction for $\phi$ the proposed members are the earlier active $x<u$ satisfying $\phi^{<u}(x,\vec q)$ with all quantifiers restricted below $u$. These are first-order tests in relational language and only earlier activation and membership bits enter. Skip invalid instructions, duplicates of earlier active rows, and sets consisting exactly of a downward closed set of reserved letters. The latter bounded initial segments are all supplied by the reserved rows by cofinality and least elements. Every payload can be used arbitrarily high by varying $t$ and inverse closure. All other rows are inactive with no members. The resulting active membership is extensional and lowers the letter. The recursion for membership can be computed directly from earlier rows and the current candidate test, without a same-stage recursive reference.
3. For any finite list of formulas and their subformulas choose a top critical point $c$ preserving, among other tests, the graphs of the corresponding least existential witnesses. For arguments below $c$ each such witness lies below $c$, since otherwise an extension covering it would move a uniquely determined output. Induction on formulas gives reflection to the segment below $c$. Consequently, for each requested bounded subclass of the active letters definable on the **whole** order, take such a $c$ above the parameters and the bound, then run its instruction using $u=c$. This codes the desired subclass by one active letter. The auxiliary formulas for this argument are only queried after the recursion. They do not need additional coding instructions in this fragment.

All uses of least elements and preservation above need only finitely many queries for each finite fragment, including the auxiliary induction queries. The input graph is chosen for this whole list before the witnesses are taken. The coding relations are interpreted by the finite compilation just proved, and the family assertions hold for arbitrary parameters by taking a late enough record. First-order compactness therefore gives one structure with all the indicated schemes. The abbreviation $U_0$ for the active predicate is unrelated to the repeated-letter test $U$ above.

## 5. The internal forcing and its consequence

Let $M=(U_0,E)$ in the compactness structure. For any finite list of ordinary definable functions there are arbitrarily high top critical points closed under all of them, by preservation of their graphs and extension to a unique output. The verification of ZFC in $M$ allows the surrounding order and swaps in definitions of bounded classes.

* Bounded coding gives Empty Set, Pairing, Union and Separation. Membership lowers the letter, so least elements give Foundation. Choosing least members gives Choice once Replacement is available.
* For Collection, put the given set and parameters below a top critical point closed under the relevant least-witness function. All its members are lower letters, hence all chosen outputs are bounded there and form a coded set. This also gives Replacement.
* For Power Set, fix $x$ below a top critical point $c$ preserving activity, membership and the subset relation. If an active $y\subseteq_M x$ lies at or above $c$, extend one member of a jump family through $y$ to cover $y$. It preserves $y\subseteq_M x$ while moving $y$. Every possible member of either subset is below $c$ and fixed **in that very same partial map**. This contradicts extensionality. Thus all subsets form a bounded definable class and can be collected.
* A top critical point above the empty set closed under successor gives a coded inductive set of active letters below it. This gives Infinity. The reserved letters represent exactly the ordinals of $M$. They are transitive with linearly ordered transitive members. A least unreserved ordinal would have as members a bounded initial segment of the reserved letters and hence coincide with a reserved one. Thus $o$ is an order isomorphism from $L$ onto the ordinals of $M$.

Consider an interval with next minimum $h$, and put $\delta=o(h)$. We claim that the following statement holds **inside** $M$.

> For every $R\subseteq\delta^5$ there are arbitrarily large $\kappa<\delta$ such that for every $\kappa\le\beta<\delta$, some set forcing adds an increasing map $g:\beta+1\to\delta$ preserving and reflecting $R$ on its domain, fixing ordinals below $\kappa$ and sending $\kappa$ above $\beta$.

Use the ordinary formula saying that the $o$-images of five arguments form a tuple in the parameter coding $R$. Choose the critical letter $c$ for this formula and order above an arbitrary lower bound, before the endpoint $t$. Translate $c,t$ by $o$ to $\kappa,\beta$. The family $\{f_b:b\in D_a\}$ of §4 in ordinal coordinates is a **set of $M$**. Indeed all the labels $b$ are below $a$, all inputs below $h$ and outputs below $h$. Choose a top critical point above $a,h$ closed under $o$ and the ordered pair and tuple operations in $M$. Bounded coding gives the ternary graph of $(o(b),o(x),o(f_b(x)))$ as well as the label set. Internal Separation and Replacement give the family. This uses no assumption of external well-foundedness. Every map in the family has the claimed properties where defined and every missing input can be added while retaining all previous assignments. The correspondence of letters and internal ordinals gives precisely these internal assertions, including for all members of the internal family.

In $M$ order this nonempty family by extension, larger domain stronger. For each input the members covering it form a dense set. The generic union is a function on all of $\beta+1$. A common stronger member of the filter covers any specified five inputs, so the union preserves and reflects $R$. Incompatibility across different filters is allowed. The proof works even if the partial maps are not finite **inside** $M$.

### Why this ordinal statement implies virtual Woodinness

The remainder is a ZFC argument internal to $M$. Successor as a padded relation forces arbitrarily high critical points to be limits, so $\delta$ is above $\omega$. If some $f:\xi\to\delta$ is cofinal for $\xi<\delta$, code its graph, take $\kappa>\xi$ and $\beta=f(i)\ge\kappa$. Preservation forces $g(\beta)=f(i)=\beta$, impossible. This proves regularity and cardinality. If $\delta$ injects into $\mathcal P(\xi)$ for $\xi<\delta$, code membership bits for the injection. For $\kappa>\xi$ the subsets at $\kappa$ and $g(\kappa)$ coincide, another contradiction. These contradictions use ground relations on ordinals, which are unchanged by forcing. Thus $\delta$ is inaccessible.

Given $A\subseteq H_\delta$, fix a bijection $e:\delta\to H_\delta$. Use a single $R$ with finite tags and padding to encode the following relations, each of arity at most four.

* For ordinal $\alpha<\delta$, the relation $e(u)=\alpha$ between $u$ and $\alpha$.
* Regular uncountable cardinals $\theta<\delta$, and $e(u)\in H_\theta$ for each such $\theta$.
* Finite tuples of $e$-indices, coded by ordinals below $\delta$ with an injective coding, with length and evaluation relations.
* Satisfaction of a formula with natural number code $r$ at a coded assignment $s$ in $(H_\theta,\in,A\cap H_\theta)$, as a relation on $\theta,r,s$.

Choose $\kappa$ above the tags and $\omega$ for this $R$. For each regular $\theta\in(\kappa,\delta)$ choose $\beta$ at least $\theta$ bounding all indices of $H_\theta$ elements and all codes of finite tuples of those indices. This is possible by inaccessibility. In a forcing extension take the promised $g$. Write $\mu=g(\theta)$, a regular cardinal of the ground universe. Strengthen a condition to decide this ordinal if needed. Then
$$
 e(u)\longmapsto e(g(u))\qquad(e(u)\in H_\theta)
$$
maps the ground $H_\theta$ into the ground $H_\mu$. Tuple evaluation and lengths ensure that assignments move coordinatewise. Formula codes are fixed. The satisfaction relation yields elementarity for the predicate $A$. The ordinal relation makes the action on ordinals exactly $g$ below $\theta$, so the critical point is $\kappa$ with image above $\theta$. In particular $\kappa$ is a cardinal in the ground universe, since an old surjection from a smaller ordinal onto it could not be carried to a surjection onto its image. The same $\kappa$ works for every required $\theta$. This proves [DGN Theorem 4.5(iii)][DGN]. All references to ground objects here are relative to the set forcing in $M$.

The $m-1$ proper boundaries give distinct virtually Woodin cardinals in $M$, proving the lower claim. For $m=1$ the construction through ZFC still applies.

## 6. Diagonal, comparisons and open checks

The lower argument in ZFC is uniform in the finite interval count. The compactness language can use indexed boundary constants and one list of ordinary formula codes. The finite compilation and the bounded-coding verification apply to an arbitrary finite sublist, and the internal argument for each proper boundary is the same fixed argument. Thus $P$ supplies consistency for every $T_m$ by using $P_{m+1}$. A proof from the union uses a bounded list of numeral axioms, giving $\operatorname{Con}(T_{\rm fin})$. Conversely the upper proof is one uniform proof for a given finite sequence of virtually Woodin cardinals. Inserting a numeral axiom yields a $T_{\rm fin}$ proof for each $P_m$. A failed instance would, by §2, give a finite computation refuting that instance in arithmetic. Consistency suffices. The proof uses no arithmetic soundness assumption.

**Strengthening.** One may require $K$ independent on all $A^d$ and impose condition 1 on **every** $b\in D_a$ and every word over $A_{<b_i}\cup(B\cap D_b)\cup X_{i-1}$, with no penultimate-stage intersection. This works in §3 because the sampled greedy set is globally independent and every retained member of the family is a restriction of a true finite part. Every pair actually tested by a covered input has both endpoints retained. The two fixed sets are untouched by every matching of the family. The same observation proves thinning in §2 for this strengthening. Thus the diagonal strengthening is equivalent over ZFC by the same calibration. No converse at a single fixed $m$ is needed or claimed.

**Comparison with the project's earlier work and the literature.** [Greedy Words with swaps][S] uses one actual matching, while the present rule demands a named family retaining old pairs with one point added. It does not ask for a common extension of all members. A family with pairwise compatible members would restore a single internal map at the key step. [Friedman’s kernel towers][F] use prescribed shifts and order-invariant graphs. Here the very matchings used to test adjacency specify both the allowable moves and which moves belong to a common family. [DGN][DGN] supplies the infinite virtual characterization, with no finite kernel statement in that result. Searches of the project's earlier work for “virtually Woodin”, “virtual Vopenka”, “remarkable” and “partial swaps” found nothing. Searches by virtual Woodinness, generic Vopěnka, finite kernels, partial embeddings and consistency found the cited neighbors without an exact calibration. This leaves priority open. [Wilson’s 2023 presentation](https://www2.fields.utoronto.ca/talks/Virtual-Woodin-cardinals-and-partition-relations) is particularly close. The partition characterization uses finite homogeneous sets on an infinite cardinal, and the tree statement uses trees of that cardinality. Neither is a numerical finite matching question. For the effect of limiting the number of destinations, and an upper proof from $0^\sharp$, see [How many destinations?](destinations.md).

**Status.** Continue as a candidate for this region. Independently check the finite compilation, the coding of the whole forcing family in §5 and the uniformity of §6. A possible objection under the first criterion is that the word test can implement arbitrary recursion. The witness itself supplies matchings and a greedy independent set for one graph under a single operation. There is no separately required diagram, truth relation, or supply of arbitrary sets. The coding belongs to the adverse graph used in the reversal. If even this use of the greedy rule is judged too close to a model test, use this as a calibration benchmark for a simpler matching problem. No Lean verification has been done.

[DGN]: https://arxiv.org/pdf/2109.06079#page=13
[F]: https://fomarchive.ugent.be/2010-July/014861.html
[S]: ../../vopenka/greedy-words-swaps/README.md
[swap-proof]: ../../vopenka/greedy-words-swaps/swaps.md
[GW]: ../../unf/copying-jumps/Vopenka-greedy-words.md
