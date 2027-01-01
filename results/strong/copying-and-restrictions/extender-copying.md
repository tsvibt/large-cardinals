> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/extender-copying.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# When can one extender copy another?

Strong cardinals · Research draft for review · 26 December 2026  
[Research agenda](../../program/questions-by-cardinal/README.md#strong) · [Previous calculation](strong-word-traces.md) · Companion program `check-extender-copying.py`

**The operation is partial.** A copied extender belongs to a particular target model. That model may contain a second extender as a set, may even be able to use it on every subset of its base, or may lack it entirely. For the family below there is an exact word rule for all three cases. The rule gives the actual image of the second code whenever it is present.

**The most consequential calculation is the completion problem.** Take all copy histories up to length $d$, leaving an entry blank precisely when the relevant code is missing. Collapse longer outputs to an identity. Allow a completion to add elements, and require left distributivity and a left identity that is also a right zero.

| Question | Result |
|---|---|
| Can one generator be completed at every depth? | Equivalent to unbounded first-row periods in the classical Laver tables (LT). |
| How many elements are needed at depth two for $h$ generators? | Exactly $(h+1)^2$. A completion with linear critical-point comparison attains this. |
| Does the same comparison work with two generators at depth three? | Impossible, even with infinitely many extra elements. |
| What if the comparison is dropped at depth three? | The obstruction forces incomparable elements. Existence of a finite completion in that generality is unresolved here. |

The actual copying rule follows from one strong cardinal, and even from a suitable chain of normal measures. The finite partial tables themselves have an elementary construction. **No implication from one strong cardinal to the completion principle or to LT is claimed.** The cutoff by word length is an extra choice to make the completion question finite.

## 1. The finite rule

Use the nonempty words on $1,\ldots,h$ of length at most $d$, together with $e$. A string like $121$ means three letters. Let $e*y=y$ and $x*e=e$. To compute

$$
(ua)*(vb)
$$

separate the last letters $a,b$. Scan $v$ from the left, trying to match $u$ in order. At each step compare the input letter with the next required one. **Skip smaller, match equal, fail on larger.**

* If all of $u$ matches, insert $a$ into $vb$ immediately after the last match. For empty $u$, insert at the beginning.
* If the scan fails, leave the entry blank.
* If $v$ ends with some of $u$ still required, return $vb$ unchanged if $b$ is strictly smaller than the next required letter. Otherwise leave the entry blank.

Replace any output longer than $d$ by $e$. Call this partial table $P(h,d)$. We also use its unbounded version on finite words without replacing any outputs.

**Examples.** In the unbounded table, $21*1=1$, since the required $2$ is still pending when we reach the final $1$. But $21*2$ is blank. Also $21*12$ is blank, whereas $21*121=1211$. The preceding $1$ is skipped, the $2$ is matched, and the new $1$ is inserted before the final $1$.

At two letters and depth two the whole table is

| $*$ | $1$ | $2$ | $11$ | $12$ | $21$ | $22$ | $e$ |
|---|---|---|---|---|---|---|---|
| $1$ | $11$ | $12$ | $e$ | $e$ | $e$ | $e$ | $e$ |
| $2$ | $21$ | $22$ | $e$ | $e$ | $e$ | $e$ | $e$ |
| $11$ | — | — | $e$ | $e$ | — | — | $e$ |
| $12$ | — | — | $e$ | $e$ | — | — | $e$ |
| $21$ | $1$ | — | $11$ | — | $e$ | $e$ | $e$ |
| $22$ | $1$ | — | $11$ | — | $e$ | $e$ | $e$ |
| $e$ | $1$ | $2$ | $11$ | $12$ | $21$ | $22$ | $e$ |

In particular, a dash and $e$ are different. The former leaves a free entry for a completion. The latter is a required value.

## 2. What the words mean

Use a strong cardinal $\kappa$ and one embedding $J:V\to M$ strong through a sufficiently high rank. Take the first $h$ of the canonical hulls from the previous calculation. Here is the setup so the dependence on that calculation is explicit.

Choose $\theta_i$ recursively as the least beth fixed point of cofinality $\kappa^+$ above the preceding successor, starting above $\kappa^+$. Take $J(\kappa)$ and the rank contained in $M$ above all $\theta_i^+$. Let $E_i$ be the extender derived from $J$ with seeds in $V_{\theta_i}$ and base $V_\kappa$. Write $j_i:V\to M_i$ for the embedding obtained by collapsing the hull of all $J(g)(s)$ for $g$ on $V_\kappa$ and $s\in V_{\theta_i}$. Use ordinary set codes including the underlying base and supports. Put $c_i=j_i(\kappa)$.

The facts we need are the following.

1. $V_{\theta_i}\subseteq M_i$, and $M_i$ is closed under $\kappa$-sequences from $V$. Indeed a sequence of $\kappa$ seeds is another permissible seed by cofinality, and the sequence of images of the functions is obtained by restricting the image of their sequence. See [Hamkins, *Gap forcing*, Lemma 9](https://arxiv.org/pdf/math/9808011).
2. $\theta_i<c_i<\theta_i^+$, and the rank of $E_i$ is below $c_i$. The ordinal $c_i$ is inaccessible in $M_i$. Inside $M_i$ the defining recursion for the first $i$ fixed points, with parameter $\kappa$, finishes below $c_i$. Its $i$-th value cannot be below $\theta_i$, by rank agreement. Hence $c_i$ is above $\theta_i+\omega$. For the upper bound count representatives for ordinals below $c_i$, using $|V_{\theta_i}|=\theta_i$ and $\theta_i^\kappa=\theta_i$. The extender code can be taken of rank below $\theta_i+\omega$.
3. **$E_i\in M_j$ exactly when $i<j$.** The positive direction is rank agreement. If $E_i$ belonged to $M_i$, that model could compute its ordinal ultrapower at $\kappa$. Its answer would be $c_i$, since it has all the functions on the finite powers of the base into $\kappa$ and hence the same ordered representatives. But internally the code, base and all those representatives together have size below the inaccessible $c_i$. Contradiction. A longer $E_j$ in $M_i$ would yield $E_i$ there by restriction to the seeds in $V_{\theta_i}$, since the extenders derive from the same $J$.

### Targets and actual codes

Write $j_{uv}=j_u\circ j_v$ with $j_{\varnothing}$ the identity. Define $M_{\varnothing}=V$ and $M_{av}$ to be the model obtained by interpreting the definition of $M_v$ inside $M_a$ with the images of its parameters. Thus $j_{av}:V\to M_{av}$ is elementary. In particular $M_{uv}\subseteq M_u$. These are finite iterations, so references to a class image mean the image of its defining formula and set parameters.

The code named by the nonempty word $ua$ is

$$
F_{ua}=j_u(E_a).
$$

Its natural home is $M_u$. In that model it induces an embedding
$$
K_{u,a}:M_u\longrightarrow M_{ua},\qquad
K_{u,a}(j_u(z))=j_u(j_a(z)).
$$
For $x=ua$ and $y=vb$, our operation means the actual set $K_{u,a}(F_y)$ when $F_y\in M_u$. This is why merely treating the copied code as a full extender on $V$ could give a wrong answer.

Every $M_w$ is $\kappa$-closed. Inductively $M_{aw}$ is closed under $c_a$-sequences inside $M_a$, and $M_a$ is $\kappa$-closed externally. Also $M_{aw}$ contains $(V_{c_a})^{M_a}$, by applying $j_a$ to the corresponding agreement below $\kappa$.

### A useful stripping lemma

Suppose $N=M_w$ for nonempty $w$ beginning with $b$, and $i<b$. Then $E_i\in N$, since it belongs to $M_b$ below $c_b$. For every set $X$,
$$
j_i(X)\in N\quad\Longleftrightarrow\quad X\in N.
$$

For the forward construction from $X\in N$, the internal $E_i$-ultrapower of $N$ agrees with $j_i$ on $N$. In fact all functions on a finite power of $V_\kappa$ with values in $N$ are in $N$ by closure. The collapse below the image of any $X\in N$ therefore has exactly the same representatives and membership comparisons. This also gives $j_i(N)\subseteq N$ for the image of the defining class. To see the last assertion directly, a representative for an element of $j_i(N)$ can be modified on an irrelevant set to have all values in $N$, then belongs to $N$ by closure.

Conversely suppose $j_i(X)\in N$. Induct on rank. For $z\in X$, $j_i(z)\in N$ by transitivity, so $z\in N$ by induction. Now separate $X$ inside $N$ from a sufficiently high rank of $N$, testing whether the internally computed $j_i(z)$ belongs to $j_i(X)$. This proves the reverse implication.

## 3. Exact domain and image of the operation

**Claim.** The unbounded rule of §1 gives precisely the partial operation on these actual codes.

First ask whether $F_{vb}\in M_u$. An empty $u$ always gives yes. For a nonempty target $u=it$, consider the first letter of $vb$.

* If it is smaller than $i$ and is in $v$, strip it by the lemma. If it is the final letter, its original extender belongs to $M_u$.
* If it equals $i$ and is in $v$, strip both initial letters by elementarity of $j_i$. If it is the final letter then $E_i\notin M_i$, hence not in $M_u$.
* If it is larger, say $k>i$, the answer is no. For the final letter use fact 3. Otherwise $M_v$ contains $E_i$ below $c_k\le j_v(\kappa)$. The base of $F_{vb}$ is $(V_{j_v(\kappa)})^{M_v}$, so a transitive model containing the code would contain $E_i$, impossible for $M_u$.

This proves the membership rule. For the image, matching initial letters lets us transport the entire calculation by elementarity. A skipped letter $k<i$ commutes past the copying operation on the remaining set $X\in M_u$ by the identity
$$
K_{u,a}(j_k(X))=j_k(K_{u,a}(X)).
$$
Indeed $K_{u,a}$ fixes the low code $E_k$, and the internal calculations of $j_k$ on the two sides agree with the external ones by closure of $M_u$ and $M_{ua}$. A final smaller letter is fixed for the same rank reason. Once all required letters have been matched the remaining operation is $j_a$, which inserts $a$ at that spot. This proves the stated product, including the unchanged outputs.

### Having the set versus using it as a full extender

For a code in $M_u$, say it is **total there** if its component ultrafilters decide all subsets of the corresponding finite powers of its base in $M_u$. Then
$$
F_{vb}\text{ is total in }M_u
\quad\Longleftrightarrow\quad
u=v\quad\text{or}\quad u=vi t\text{ with }b<i.
$$

Strip an initial common prefix. When the code is original and the next target letter is larger, the target has the full powers of the base by closure, and the old extender is available. If instead the code begins with a skipped letter $k$ in its copying history, the receiving model has $E_k$ while the code's home is contained in $M_k$, which lacks $E_k$. The same applies when the target history has ended but the copying history still begins with $k$. The base in the code's home omits $E_k$ although its rank is below the base height. Take a set of least rank belonging to the receiving model below that height and missing in the home. It is a subset of the base. Neither it nor its relative complement can occur in the home ultrafilter. This proves failure of totality. An initial larger letter or a final equal letter was already excluded by membership. Totality in both home models now shows that equal codes have identical copying histories, and injectivity of the common embedding then identifies the last letter. Thus **all nonempty words really do name different sets**.

For instance $j_1(E_1)$ is in $M_2$ but is not total there. In contrast $E_1$ itself is total in $M_2$. Neither fact entitles us to apply an arbitrary element of $M_2$ as an embedding of $V$.

### How much strongness was used?

Even a finite Mitchell-increasing chain of $h$ distinct normal measures on one cardinal suffices for these word and totality rules. Assume every earlier measure is in the ultrapower by each later one. Recode all measures on the common base $V_\kappa$ by one bijection, available in the targets by $\kappa$-closure. The ultrapowers do not change. All the codes have low rank and hereditary size below the critical image in each target where they occur. Membership of a code in a target forces its critical image to be strictly below the target's critical image, by the same internal counting and closure argument as in fact 3. This excludes loops and reverse membership. The remaining proofs use just these properties, including the stripping lemma. This is a separate sufficient hypothesis for the realization, with no claim of optimality.

## 4. A tree picture of all the targets

For each prefix of $w$, record its weak right-to-left maxima in their original order, retaining ties. Equivalently start at the empty list and whenever a letter arrives erase strictly smaller letters from the end and append it. Call the set of visited lists $S(w)$, including the empty list, and the last list $r(w)$. Lists are ordered lexicographically with prefixes first. The visited lists strictly increase and form a prefix-closed tree. Every finite rooted subtree of the weakly decreasing lists occurs exactly once. Read the last letters of its nonroot nodes in lexicographic order to recover the word.

For $y=vb$ and $Y=r(y)$ the exact formulas are
$$
\begin{aligned}
F_y\in M_w &\iff S(w)\cap(-\infty,Y]\subseteq S(v),\\
F_y\text{ total in }M_w &\iff S(w)\cap(-\infty,Y]=S(v),\\
M_v\subseteq M_w &\iff S(w)\subseteq S(v).
\end{aligned}
$$

For the first formula compare the first letters in the scan. A smaller initial letter of $v$ contributes only visits below the first nonempty node of $S(w)$, until an equal or larger letter erases it. An equal initial letter of $w$ and $v$ applies the same strictly increasing transformation to the remaining visits on both sides, so can be canceled. This transformation prepends the common letter if it is at least the first entry of the remaining list and otherwise leaves the list unchanged. A larger initial letter of $v$ misses the first required node forever. At the last letter of $y$ the test is strict, since the node $Y$ itself is excluded from $S(v)$. This proves the first formula. Equality says that the visits of $v$ are exactly the initial visits of $w$ through $Y$, excluding $Y$ itself. This recovers the criterion for totality.

For the model formula, $S(w)\subseteq S(v)$ says precisely that scanning $v$ finishes $w$ with no overshoot. For each skipped letter $i$, use $j_i(M_w)\subseteq M_w$ from the stripping lemma with the current remaining target. A matched letter transports containment by elementarity. This proves sufficiency by induction. Conversely, if $M_v\subseteq M_w$ then $F_{vb}$ is in $M_w$ for any $b$ larger than every letter in both words. One may choose an extra factor, or just take $b=h$ for the original alphabet. Unless the match finished during $v$, the last letter fails. This proves necessity.

Thus on this family, adjoining all the visited positions from two histories and reconstructing the corresponding word gives the **largest target in the family contained in both**. For the collection of named codes, the codes it contains are exactly the intersection of their two collections, by the first formula. No equality between the full set-theoretic intersection and that target is needed or asserted.

This explains why identical final critical points conceal different copying behavior. For example $r(12)=r(2)=2$, but $S(12)$ has the extra node $1$. The model $M_2$ contains $E_1$ and $M_{12}$ does not.

## 5. The precise distributive law

In the unbounded operation, and also in $P(h,d)$, if $x*y$, $x*z$, and $y*z$ are defined, both sides below are defined and equal.
$$
x*(y*z)=(x*y)*(x*z).
$$
This is a conditional law. For example in the unbounded operation $11*(1*1)$ is defined while $(11*1)*(11*1)$ is not.

Here is a word proof. Call an application active if it inserts and passive if it fixes. In matching a required word $u$ within $v$, the string of skipped letters immediately before each matched letter is strictly smaller letter by letter than that matched letter. Consequently successful matches compose. If $u$ matches in $v$ and $v$ in $t$, the match of $u$ in $t$ occurs at exactly the corresponding matched letters. A partial match ending in a smaller final letter remains partial when such smaller skips are inserted.

Write $x=ua$, $y=vb$ and $z=tc$.

* Suppose $x*y$ and $y*z$ are active. The insertion of $a$ in $t$ comes no later than the insertion of $b$. On the left insert $b$ first, then $a$ before it if the spots coincide. On the right, matching the modified $v$ in the modified $t$ matches the inserted $a$ to itself, so the same $b$ is put in the same place.
* Suppose $x*y$ is passive and $y*z$ active. At the point where $b$ is inserted into $t$, $u$ is still waiting for a letter larger than $b$. Thus $b$ is skipped. Any insertion by $x$ comes later and leaves the match of $v$ intact. The two sides agree, including when $x$ fixes $z$.
* Suppose $y*z$ is passive. Its scan ends in an unfinished match of $v$ with $c$ smaller than the pending letter. If the match of $u$ in $v$ finishes within the part matched in $t$, the same $a$ is inserted in both matched parts. If it finishes later, only $v$ receives the insertion, beyond the unfinished match. If $u$ never finishes in $v$, neither string receives an insertion. In each case the modified $y$ still fixes the modified $z$.

These arguments use the order of actual matches, without assuming skipped strings are disjoint. To pass to the cutoff, every unbounded product has length at least that of its right argument. If the left argument is longer than the right, a defined product must fix the right. Thus replacing long words by $e$ respects every defined product. Triples involving $e$ are immediate. Equivalently, among visible codes this gives a multiplication table with a length bound, preserving all previously defined equalities. It does not decide all the blanks.

## 6. A finite completion problem with two sharp boundaries

A completion is a **finite** set with a total left-distributive operation, a distinguished $e$ with $e*t=t$ and $t*e=e$, and distinct representatives for all entries of $P(h,d)$ including $e$, preserving each defined product. Extra elements are allowed. For $L_p(t)=p*t$ define
$$
p\preceq q\quad\Longleftrightarrow\quad (\exists m\ge1)\ L_p^m(q)=e.
$$
Call the completion comparable if every pair compares in at least one direction. No additional axioms for critical points or any particular linear ordering are needed below. In a finite table the check takes at most the size of the table many steps for each pair.

### A. One generator recovers the Laver period problem

Write $a_i$ for the word of $i$ ones, $1\le i\le d$, and $a_{d+1}=e$. The prescribed products among proper elements are exactly
$$
a_i*a_j=a_{j+1}\quad(i\le j).
$$
The following two statements are equivalent.

* Every $P(1,d)$ has a finite completion.
* The periods of row $1$ of the classical Laver tables are unbounded.

The key external input is [Drápal, *Finite left distributive algebras with one generator* (1997)](https://doi.org/10.1016/S0022-4049(96)00071-0). A finite monogenic left-distributive algebra with a left identity is a classical Laver table. In any completion, the subalgebra generated by $a_1$ contains all $a_i$ and $e$, so the theorem applies. Its generator corresponds to $1$, since a positive row below the last in a classical table returns only larger numbers, and the last row acts identically. A generator different from $1$ could never produce $1$.

Conversely in $A_n$ start at $a_1=1$, iterate $a_{j+1}=1*a_j$ until first reaching the last element $e=2^n$. All earlier terms are distinct, and all the required products hold. Apply the endomorphism $L_1^{i-1}$ to $1*a_{j-i+1}=a_{j-i+2}$.

For clarity let $D(n)$ be the number of proper terms before reaching $e$, with $D(0)=0$. Write $2^{p(n)}$ for the first-row period in $A_n$. Then
$$
D(n)=1+D(p(n))\qquad(n\ge1).
$$
In fact the row map factors through reduction modulo $2^{p(n)}$ followed by an injective homomorphism $A_{p(n)}\to A_n$ carrying the last element to the last element. The first period is strictly increasing up to that last value. This is the usual Laver row calculation, see [Dougherty–Jech, §3](https://arxiv.org/pdf/math/9209202) and [Biane, §2](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf). Applying this map to the tower in the smaller table gives the tower from its second term onward in the larger table.

Here $p(1)=0$, $p(n)<n$, and $p(n+1)$ equals $p(n)$ or $p(n)+1$. If $p$ is bounded, the displayed recurrence bounds $D$. If $p$ is unbounded, it takes every nonnegative integer value. Starting with $D(0)=0$, the recurrence then realizes every depth exactly. This proves both directions. For any fixed $h$, completions for every $d$ would also imply LT by restriction to words using one letter. A proof of the equivalence in ordinary mathematics is intended here, with no separate formalization of Drápal's theorem in a weak base.

### B. Depth two has exact minimum $(h+1)^2$

Use $g_i=i$ and $B_{ij}=ij$. For any completion there must be $h$ extra elements $t_i=B_{ii}*g_i$. Indeed
$$
g_k*t_i=(g_k*B_{ii})*(g_k*g_i)=B_{ki},
\qquad t_i*t_i=B_{ii}*B_{ii}=e.
$$
The first equation distinguishes the $t_i$ and separates each from all old elements except possibly $g_i$. The second separates it from $g_i$ as well. This proves the lower bound.

Here is a completion using exactly those extras. Take $e$ as required and write $z_j$ for either $g_j$ or $t_j$.

| Left argument | Right $z_j$ | Right $B_{jk}$ |
|---|---|---|
| $g_i$ | $B_{ij}$ | $e$ |
| $t_i$ | $e$ | $e$ |
| $B_{i\ell}$ | $z_j$ if $i>j$, otherwise $t_j$ | $B_{jk}$ if $i>j$, otherwise $e$ |

For a direct check of distributivity, $L_{t_i}$ is constant $e$. Each $L_{g_i}$ sends the two kinds of single labels to the same row of pairs and kills all pairs. When the middle argument is a single label, the two resulting pairs on the right have the same first index and their product is $e$. When the middle argument is a pair, its left action preserves the index of a single label and sends a pair to a pair or $e$, as needed. Finally $L_{B_{i\ell}}$ fixes all smaller-index labels, turns each remaining $g_j$ into $t_j$ and each remaining pair into $e$. This respects the $g_j$ row by the first index of its outputs. It respects the pair rows because for $j<i$ the two threshold actions commute, while for $j\ge i$ applying the $i$ threshold after the $j$ threshold has the same effect as applying the $i$ threshold alone. The cases involving $e$ follow from its two rules.

The $g_i,t_i$ tie at the bottom, then the rows of pairs come in order of first index, and $e$ is last. In fact comparison is given by $L_p^2(q)=e$. Thus the minimum already admits linear comparison.

### C. Two generators at depth three force incomparability

Take $h\ge2$, $d\ge3$. Use $x=1$, $y=2$, $C=y*x=21$, and let $P$ be the word of $d$ ones. The table prescribes the three facts below.
$$
C*x=x,\qquad x*C=121\ne e,\qquad x*P=e.
$$

Since $L_C$ fixes $x$, it fixes every term in $x$, in particular $P$. Thus $C\not\preceq P$. On the other hand for every $z$,
$$
x*(P*z)=(x*P)*(x*z)=e*(x*z)=x*z.
$$
Consequently $x*L_P^m(C)=x*C\ne e$ for every $m$, so $P\not\preceq C$. This argument applies to any completion, finite or infinite, and uses only the displayed facts, $P\ne e$ and $P$ being a term in $x$.

**What does the work?** It is the conjunction of an earlier operation surviving untouched in a later target, $C*x=x$, and the reverse copy surviving as a proper element, $x*C\ne e$. The termination of the single-generator tower makes that pair incompatible with linear comparison. Removing the second generator gives A. Removing the third depth gives B. In particular a completion strategy that simply imposes a critical-point chain has no chance at the first genuinely mixed depth.

## 7. Do the copied embeddings preserve the old finite board?

There are two different answers depending on whether the copies can themselves be copied.

Write $c_v=j_v(\kappa)$. From the previous calculation, $c_v=c_{r(v)}$, the decreasing lists order the critical images lexicographically, and $j_a$ fixes $c_{sv}$ for $s>a$ and decreasing $sv$. Recall also the extra positions $p_s^t$ for $1\le s\le t<h$, between $\theta_s$ and $c_s$. Every $j_a$ with $a<s$ fixes those positions. For any strictly increasing ordinal action $g$ put $L_g^{\rm ord}(y)=\min\{z:g(z)\ge y\}$. This notation is separate from the left multiplications in §6.

**One round preserves the board.** Take the action $K_{a,b}$ of $j_a(E_b)$ in $M_a$. Its critical point is $c_a$. On any ordinal $z$,
$$
L_{K_{a,b}}^{\rm ord}(j_a(z))=j_a(L_{j_b}^{\rm ord}(z))
$$
by elementarity of the minimum definition. Below $c_a$ it fixes every input. A list beginning with $a$ is the $j_a$-image of its tail, and a list beginning above $a$ is the $j_a$-image of itself. On decreasing lists the backward $j_b$ strips an initial $b$, fixes a higher initial letter, and otherwise returns the root. Reapplying $j_a$ therefore never increases the original visible length. On a pair $p_s^t$ with $s\le a$ the copied action fixes it. For $s>a$ use $j_a(p_s^t)=p_s^t$ and the formula, obtaining either $p_s^t$ or $c_a$. Thus all the once-copied backward maps can be iterated without leaving the old finite board.

**A second round already escapes.** For $q\ge1$ write $1^q$ for $q$ repeated letters. The operator from the code $F_{1^q2}$ satisfies
$$
L_{K_{1^q,2}}^{\rm ord}(c_{21})=c_{1^{q+1}}.
$$
Indeed $K_{1^q,2}$ takes $j_{1^q}(c_1)$ to $j_{1^q}(j_2(c_1))=c_{21}$ because $j_1$ fixes $c_{21}$. Strict increase gives the minimum. For $q=2$ the input is on the board of depth two, the critical point of the operator is also on it, but the output has depth three.

The same identity shows that if the rule allows another copy along each newly reached $1^q$, a fixed starting input $c_{21}$ gives an infinite strictly increasing sequence of answers. This does not conflict with finite closure under any fixed finite list of backward maps. The list is itself growing. It explains why the length cutoff in §1 cannot be silently replaced by closing the old finite board.

## 8. Assessment and references

The strongest negative result for the agenda is already local. An earlier operation is fixed by a later copy, yet acts nontrivially on that copy. That combination cannot occur with the terminating tower and linear comparison of §6. The partial copying rule avoids the contradiction precisely because it leaves some products undefined.

For a **strong-cardinal-specific** phenomenon, I would retain the shared restrictions of the extenders in addition to their copying actions. For the original factors $j_i(A)$ and $j_j(A)$ agree below $\theta_i$ for $i<j$ and every old relation on $\kappa$ of any finite arity. In the normal-measure imitation, they can disagree already at $\kappa$. Transporting this agreement to new seeds selected by copies is a concrete source of extra equations absent from the word table. I have no finite reversal from those equations. A different algebraic question, interesting independently, is whether $P(2,3)$ has any finite completion with the forced incomparable pair.

Background checked for this investigation includes the following.

* [Mitchell, *Embeddings of Iteration Trees*](https://arxiv.org/abs/math/9204209) studies copying and embedding tree iterations. The family in this note consists only of the specified finite iterates.
* [Goldberg, *Rank-into-rank embeddings and Steel's conjecture*](https://math.berkeley.edu/~goldberg/Papers/RankIntoRankEmbeddingsAndSteel%27sConjecture.pdf) discusses internal relations and Mitchell order. The membership and totality tests here are literal statements about the chosen codes. They are not definitions of Goldberg's internal relation.
* [Van Name, *Generalizations of Laver Tables*, §2](https://arxiv.org/abs/1812.02761) studies permutative systems and comparison by iterated left translations. The obstruction above uses only pairwise comparability by the stated test.
* [Drápal (1997)](https://doi.org/10.1016/S0022-4049(96)00071-0), [Dougherty–Jech](https://arxiv.org/abs/math/9209202), [Biane](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf) and [Hamkins](https://arxiv.org/abs/math/9808011) supply the particular background results indicated above.

I did not find this exact partial word table and completion problem in the targeted search. That does not establish originality. The proofs are drafts for review.

Run `python check-extender-copying.py` with assertions enabled. It compares the scan with the tree rule, checks the conditional distributive law before and after truncation on 891,080 triples of proper words across four parameter choices, checks the depth-two constructions through nine generators, calculates the one-generator depth recurrence through $A_{10}$, and tests the ordinal list manipulations. It does not verify any assertion about infinite models or an unbounded sequence of tables.
