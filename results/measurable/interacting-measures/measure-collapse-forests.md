> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/measure-collapse-forests.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Coherent measures, collapsing functions and a forest countdown

*Research note · December 24, 2026*

A moving measure index recovers the Bachmann–Howard order. A second construction that reuses earlier answers across several ranges gives Buchholz’s rule for labelled trees. Making the labels themselves be forests leads to a further fixed point. The familiar ordinal systems and independence theorems are cited below. The realizations by measures, the feedback construction and the countdown reductions are my arguments here. I have neither formalized them nor established priority. Section 7 gives a substantial limitation.

## 1. The finite rule

A forest is a finite multiset of trees. Write $D_i A$ for a tree with label $i$ and child forest $A$. Write $0$ for the empty forest. Identify a tree with the singleton forest in comparisons.

- Compare trees by label first, then by child forest. Compare forests lexicographically after sorting greatest first. A proper prefix is smaller.
- At a vertex $D_i A$, explore the trees of $A$. On reaching $D_j B$ with $j<i$, skip that entire branch. Otherwise demand **$B<A$**, and continue into $B$ with the same threshold $i$. Apply this rule separately at every vertex.
- A position is a forest passing every test whose outermost roots all have the least label $0$. Inner labels are unrestricted.

The comparison concerns forests of children. For example $D_1(D_0(D_2 0))$ passes. Adding a root labelled $0$ above it fails because the new root sees $D_2 0$ as the child forest of the inner $0$, and this exceeds $D_1(D_0(D_2 0))$.

**Countdown.** For natural-number labels charge $i+1$ for a vertex labelled $i$. Start with the greatest position of cost at most $n$. Increase the allowance by one, then take the greatest strictly smaller position that fits. Stop if none exists. Does this stop for every $n$?

One can add a single top label $\infty$ of cost one. More interestingly, let each label itself be a position, with the empty forest as least label. Use finite expressions only. Compare labels recursively, check them separately for legality and never descend inside them during the branch test. Charge one for every vertex, including those in labels.

| Labels | Order of positions |
|---|---|
| Only $0$ | $\varepsilon_0$ |
| Natural numbers | $\psi_0(\Omega_\omega)$ |
| Natural numbers and a top label | $\psi_0(\varepsilon_{\Omega_\omega+1})$ |
| Positions themselves | Least positive fixed point of the order-type operation in §5 |

The middle rows use Buchholz’s 1986 conventions. The countdown in the second row is already unprovable in $\Pi^1_1\text{-}\mathsf{CA}_0$. The third gives unprovability in $\mathsf{ID}_\omega$. The last contains both as proper initial segments. See §§5–6.

## 2. A single moving measure index

Assume a coherent sequence $\mathcal U$ of normal measures [1], with length $o(x)$ at $x$, zero if empty. The ultrapower by $U(x,i)$ sees $\mathcal U$ unchanged below $x$ and cut off at $i$ at $x$. In particular $[y\mapsto o(y)]_{U(x,i)}=i$. Normality gives $[y\mapsto y]_{U(x,i)}=x$. Identify ultrapowers with their transitive collapses. We use substantial extra hypotheses on the lengths.

First assume $o(\kappa)\ge\varepsilon_{\kappa+1}$. For $\alpha<\varepsilon_{\kappa+1}$ write its hereditary base-$\kappa$ expansion
$$
\alpha=\kappa^{\alpha_1}a_1+\cdots+\kappa^{\alpha_l}a_l,\qquad
\alpha_1>\cdots>\alpha_l,\qquad 0<a_i<\kappa.
$$
Let $k(\alpha)$ be the largest coefficient at any depth, with $k(0)=0$. For an uncountable cardinal $x>k(\alpha)$, replace the base by $x$ everywhere, keeping the coefficients. Write $\alpha[x]$ for the result. Lexicographic comparison is unchanged whenever both expressions fit. This follows recursively from uniqueness of base expansions. For such a base $x$ the first fixed point of $a\mapsto x^a$ above $x$ is $\varepsilon_{x+1}$.

Define
$$
C_\alpha=\{x<\kappa:x\text{ an uncountable cardinal},\ k(\alpha)<x,\ \alpha[x]<o(x)\},\qquad d(\alpha)=\min C_\alpha.
$$
For $\alpha=a<\kappa$ this is the earlier operation taking the first point above $a$ carrying a measure of index $a$. Now one can ask for index $x$, $x+a$ or $x^x$ at the candidate $x$ itself.

At $U(z,i)$ with $k(\alpha)<z$, the function $y\mapsto\alpha[y]$ represents $\alpha[z]$. Each coefficient is below the critical point, the base represents $z$, and ordinal arithmetic is absolute. Fill undefined values arbitrarily off the measure-one domain. At $\kappa$ use $i=\alpha+1$ to obtain existence. At $z=d(\beta)$ use $i=\beta[z]$. For $\alpha<\beta$ this gives
$$
\boxed{\quad d(\alpha)<d(\beta)\quad\Longleftrightarrow\quad k(\alpha)<d(\beta).\quad}
$$
Indeed when the coefficients fit, $C_\alpha\cap z$ belongs to this local measure and has a witness below $z$. Otherwise $d(\alpha)>k(\alpha)\ge z$. Also $o(d(\alpha))=\alpha[d(\alpha)]+1$, since a further measure would reflect the same strict inequality below the minimum.

**Exactly Bachmann–Howard.** Generate small values from zero by finite natural sums of $d$-outputs. Allow as inputs to $d$ hereditary expansions with positive generated coefficients. These are mutually inductive finite expressions. In the countable interpretation replace the base by $\Omega=\omega_1$ and $d$ by the $\vartheta$ of [2, Definitions 10–12]. This $\vartheta(\alpha)$ is the least power of $\omega$ strictly above $k(\alpha)$ and above every $\vartheta(\beta)$ with $\beta<\alpha$ and $k(\beta)$ below that power. It obeys precisely the boxed comparison [2, Lemma 2]. Both kinds of output are additively principal, so natural sums compare as sorted lists. Simultaneous induction on expression sizes preserves and reflects every comparison. Coefficients also change under translation. For example the first measure-bearing cardinal $d(0)$ becomes $1$.

The small values in the countable interpretation fill the initial segment below $\eta=\sup_n\vartheta(\Omega_n[1])$, where $\Omega_0[1]=1$ and $\Omega_{n+1}[1]=\Omega^{\Omega_n[1]}$. For the upper bound induct on the construction, choosing a high enough tower above the argument whose collapse dominates its finitely many coefficients. For the reverse inclusion induct on $p<\eta$. Split nonprincipal $p$ into smaller principal summands. For principal $p>1$ choose the least $\alpha$ with $k(\alpha)<p\le\vartheta(\alpha)$. The towers show existence. Minimality makes $p$ itself a candidate in the definition of $\vartheta(\alpha)$, giving equality. Its coefficients are available by induction. Also $1=\vartheta(0)$. This is the Bachmann–Howard ordinal, the ordinal of KP and $\mathsf{ID}_1$ [2,3].

## 3. Multiple ranges and an actual measure test

Take increasing cardinals $\kappa_i$ with $o(\kappa_i)\ge\kappa_i^+$. For ordinary labels use a nonempty countable ordinal of indices. For labels made of positions take all $i<\kappa_0$. Put $b_i=\sup(\{\omega\}\cup\{\kappa_j:j<i\})$, $I_i=(b_i,\kappa_i)$, and $\Lambda=\sup_i\kappa_i$. The gaps exist by regularity. These assumptions follow, for instance, from a single coherent sequence with $o(K)>K^+$. In the ultrapower by $U(K,K^+)$, the length at $K$ is $K^+$ and this successor cardinal is computed correctly because all relations on $K$ are present. Thus unboundedly many $x<K$ satisfy $o(x)=x^+$. Take the required initial part of their enumeration.

An **address** is a finite weakly decreasing list of ordinals below $\Lambda$, ordered lexicographically. Its support is the set of entries. Addresses are well ordered by the representation $(a_1,\ldots,a_l)\mapsto\sum_{k=1}^l\omega^{a_k}$. The immediate successor $s^+$ appends a zero, an auxiliary raw entry. Work with all addresses before considering any finite trees.

By recursion on $s$ perform the following construction simultaneously for every $i$.

1. For infinite $y\le\Lambda$, let $H_s(y)$ be the least set containing every ordinal below $y$ and closed under the following operation. For $t<s$ and label $j$, add the **retained** answer $p_j(t)$ whenever all entries of $t$ are present. For countably many labels allow every $j$. In the version with $\kappa_0$ labels require $j<y$.
2. Put $B_s(y)=\{t<s:\operatorname{supp}(t)\subseteq H_s(y)\}$ and let $r_s(y)$ be its order type. Thus the request is for room in the measure sequence for all visible earlier addresses in order, followed by one more measure.
3. Set $p_i(s)=\min\{x\in I_i:o(x)>r_s(x)\}$. At $x=p_i(s)$ use the measure $U(x,r_s(x))$. **Retain** this answer precisely if the measure contains
$$
\{y<x:y\ge\omega,\ \operatorname{supp}(s)\subseteq H_s(y)\}.
$$

Every step of the closure uses earlier addresses. It can use answers in higher ranges and then apply a low-range operation to them. Only the starting segment is bounded by $y$.

### Why the local rank is represented correctly

The sets $H_s(y),B_s(y)$ have size at most $|y|$, increase with $y$, and at limits are unions of earlier sets. This follows by finite derivations, since addresses have finite support and at most $|y|$ labels are allowed. For any measurable $z$ and normal measure $U$ on $z$,
$$
[\,y\mapsto r_s(y)\,]_U=r_s(z).
$$
Indeed, if $B_s(z)$ is nonempty take a surjection $e:z\to B_s(z)$. On a club of $y<z$, $e[y]=B_s(y)$, writing brackets for direct image. For each earlier stage bound both the enumeration indices needed to list its members and the stages needed to include its enumerated elements. Regularity and continuity give equality at limit closure points. In the ultrapower $j(e)[z]=j[B_s(z)]$, order-isomorphic to $B_s(z)$ in the image order. The empty case is immediate. This matters because addresses may contain ordinals far above $z$.

Now $r_s(\kappa_i)<\kappa_i^+$. Reflect at index $r_s(\kappa_i)+1$ to obtain existence in step 3. At the minimum $x$ the same argument gives
$$
o(x)=r_s(x)+1.
$$
The selected measure sees $o(y)=r_s(y)$ almost everywhere. By finite support and continuity, retention holds exactly when $\operatorname{supp}(s)\subseteq H_s(x)$. If it holds, it already holds on a tail below $x$. If it fails, it holds nowhere below $x$.

### The observable change

For fixed $i$, $p_i$ is nondecreasing since the closures and ranks increase with the address. In fact
$$
\boxed{\quad p_i(s)\text{ is retained}\quad\Longleftrightarrow\quad p_i(s)<p_i(s^+).\quad}
$$
At $x=p_i(s)$, if $s$ is visible, $B_{s^+}(x)$ contains $B_s(x)$ followed by at least $s$. The exact length at $x$ is insufficient. If $s$ is invisible, no closure step at $s$ can start from $H_s(x)$, so the hull and rank are unchanged there. This proves both directions. In particular an answer that is retained differs from **every later answer in its range**.

Here is a second membership calculation. For $s\le t$, $x=p_i(t)$, let $X_s=\{y\ge\omega:o(y)>r_s(y)\}$ within the ambient bound. Then
$$
X_s\cap x\in U(x,r_t(x))\quad\Longleftrightarrow\quad p_i(s)<p_i(t).
$$
Membership says $r_s(x)<r_t(x)$ and gives a witness below $x$. Conversely if the ranks agree, no address in $[s,t)$ is visible in $H_t(x)$, since any such address comes after all of $B_s(x)$. Then no new closure step is possible at any $y\le x$ and both minima coincide. Thus an earlier request can itself be tested by a measure selected by a later request.

## 4. Why the branch test is exact

First fix countable labels. Interpret the empty forest as the empty list. Interpret a forest by sorting the values of its trees greatest first, and $D_i A$ by $p_i(s)$ with $s$ the list for $A$. Keep a tree only when its children have been kept and its own answer is retained.

On retained trees, order is exactly label first and then address. Different labels land in disjoint ordered ranges. Within a range every retained answer is strictly smaller than all later answers. Thus for forests constructed so far the abstract comparisons are correct, by induction on pairs of trees.

Consider the next root $D_i A$ at $x=p_i(s)$. A child $D_j B$ with $j<i$ automatically has value below $x$ and is available. If $j\ge i$, write $t$ for the address of $B$. When $t\ge s$ the output is at least $x$ by monotonicity and range separation. It cannot be introduced into the hull by an earlier retained answer, because distinct retained answers have distinct values. When $t<s$, its value belongs to $H_s(x)$ exactly if all entries of $t$ do. For $j>i$ it lies above $x$ and has only its own generating rule. For $j=i$ it lies below $x$, and the entries of $t$ are already available because retention at $t$ gave them in $H_t(p_i(t))\subseteq H_s(x)$.

Repeating inside each unblocked branch gives exactly the test in §1, with the original threshold $i$ and comparison target $A$ kept throughout. Conversely the test gives a finite derivation in the hull by working up from the leaves. This proves both directions, including the potential problem of a smaller output becoming available as a raw parameter. No branch test was used in defining the measure operation.

The argument also works with a countably presented dilator $D$ in place of the list operation. Use addresses in $D(\Lambda)$, finite support in the sense of [5], and its order instead of list order. There are at most $|y|$ addresses supported by a set of infinite size $|y|$, by the countable trace and finite supports. At a last address take the cut immediately after it when proving strictness. The retained finite terms then have precisely the range condition of [5, Definition 1.4], by the same support argument. The uniform statement for **all** dilators is equivalent over $\mathsf{RCA}_0$ to $\Pi^1_1$-recursion along the given infinite label order [5, Theorem 1.6]. This is a separate, higher-type result. The fixed finite countdown makes no universal assertion about dilators.

## 5. How far the order rises

Write $F(\nu)$ for the order type of the positions with labels $i<\nu$, for a positive countable ordinal $\nu$. Section 7 gives an ordinary ZFC proof of well-foundedness. With one label the branch test is automatic by induction, since a forest is larger than the child forest of any of its trees. The usual hereditary Cantor forms give $F(1)=\varepsilon_0$.

With $\omega+1$ labels the grammar and order are Buchholz’s OT, and the branch test is exactly his $G_i(A)<A$ [4, pp. 200–201]. The positions are the terms below $D_1 0$, of type $\psi_0(\varepsilon_{\Omega_\omega+1})$ by Lemma 2.3(c). With only natural-number labels they are exactly the terms below $D_0(D_\omega 0)$. Indeed a root $D_0 A$ below that bound has $A<D_\omega 0$. Every deeper child forest is smaller still than $A$ by the test at the root. No node labelled $\omega$ can occur. The converse follows by comparing outer labels and then child forests. Lemmas 1.7 and 2.3 give $F(\omega)=\psi_0(\Omega_\omega)$.

More generally, for $0<\mu<\nu$, the $\mu$-positions form the proper initial segment cut out by $D_0(D_\mu 0)$ in the $\nu$-positions, by the identical argument. At limit label orders the positions are the union of the earlier systems since every expression is finite. Thus $F$ is strictly increasing and continuous on the positive countable ordinals.

**Using positions as labels.** Let $L_0$ consist only of the empty forest. Let $L_{n+1}$ consist of the positions with labels from $L_n$. Each is an initial segment of the next, starting with the least element of $L_1$. Their union is exactly the finite recursive syntax in §1. Its order type is
$$
\lambda=\sup_{n<\omega}F^n(1),\qquad F(\lambda)=\lambda.
$$
Monotonicity gives the least positive fixed point. This identifies the order without assigning it an unverified name from a stronger ordinal analysis. Already $L_2$ has type $F(\varepsilon_0)>F(\omega+1)$. In particular, the final system uses the strength of its own earlier outputs to supply the labels.

This feedback can also be interpreted directly in §3. Encode each position used as a label by $\sum_k\omega^{a_k}$ with $a_k$ the values of its outer trees in decreasing order. The code is below $\kappa_0$ because the outer range is $I_0$. Use the code as the new range index. The only extra condition is that a label used in $H_s(x)$ be below $x$. At a positive index $x>\kappa_0$, so this is automatic. At a root $D_0 A$ consider a nonempty label $B$ inside $A$. For a legal root, $B$ is strictly smaller than the singleton $D_0 A$ since it belongs to an earlier stage $L_n$ and the singleton first enters later. For every outer tree $D_0 C$ in $B$ we therefore have $C<A$. By induction the address of $C$ is smaller than $s$, and its retained value is strictly below $x=p_0(s)$. The finite ordinal sum coding $B$ is below the uncountable cardinal $x$. This proves sufficiency, using only comparisons of completed subexpressions. For necessity, the extra label restriction cannot enable a new generating rule, and the uniqueness and earlier-retention argument of §4 still applies. These inductions can be organized by total size for existence and by combined size for comparisons of completed legal terms.

## 6. The arithmetic lower bound

Write $\mathrm{PRWO}$ for the assertion that no primitive recursive sequence of position codes is strictly descending forever, using the indicated notation system. For each of the last three rows of §1 I get equivalence over PA between this assertion and universal termination of the countdown. Here are the coding details needed for the less immediate implication.

If the countdown fails to halt it gives a primitive recursive descent, since all single steps search a bounded set of finite strings. Conversely a descent of cost at most $n+t$ at step $t$ is bounded above by the greedy countdown with initial budget $n$, by induction. It suffices to slow any primitive recursive descent to that rate.

Put $e=D_0 0$ and write $e^d$ for a forest of $d$ copies. For fixed $d$, change **each outer tree** $D_0 A$ to $D_0(A+e^d)$ using multiset union. This is a strictly increasing map $W_d$ on positions. Appending the same number of least entries preserves lexicographic comparison even in the prefix case. All old branch tests at that outer root become easier, and any new leaf has empty child forest. Every resulting outer tree is at least $D_0(e^d)$. Cost multiplies by at most $d+1$.

Suppose $a_i$ is a primitive recursive descent with costs $s_i$. Run a fixed counted-loop program on input $i$ computing $s_{i+1}$, followed by at least that many dummy steps. Include one initial dummy step. Use zero, successor, copy and loops with repetition counts frozen on entry. These programs implement primitive recursion. At each step execute the first atomic command or expand the first loop into the prescribed number of copies of its body. Assign pending commands depth zero for atomic commands, and one plus the maximum body depth for a loop. Count each unexpanded loop as one command. The multiset of trees $D_0(e^l)$ for pending depths $l$ strictly decreases at each step, since a removed command is replaced only by smaller ones. At local time $j$ its cost is at most $C(i+j+1)$. Indeed register values grow by at most one per step, there is at most one active loop frame per depth, and body lengths and the maximum depth are fixed.

Take $d$ above every program depth. Append each nonempty pending multiset in run $i$ to $W_d(a_i)$. The result decreases within runs and across boundaries, since all clock terms are smaller than all wrapped outer trees. At global time $t$ the previous run has already spent at least $s_i$ steps when $i>0$, and $i+j\le t$. Thus cost is at most $K(t+1)$ for some integer $K\ge1$ absorbing the first term. This defines a primitive recursive descent $z_t$ by bounded simulation. Finally replace each $z_t$ by $2K$ terms $W_1(z_t)+e^{2K-1-r}$ for $0\le r<2K$. At time $2Kt+r$ cost is at most $2Kt+4K$. This suffices. Termination of a single counted-loop run is proved by induction on loop depth and repetition counts. The proof is intended uniformly for program codes in PA and has not been machine-checked.

Buchholz [4, Theorem 3.1 and corollary] proves unprovability of the two relevant $\mathrm{PRWO}$ assertions in $\mathsf{ID}_\omega$ and $\Pi^1_1\text{-}\mathsf{CA}_0$ respectively. Translation here simply lists the same sorted terms. To embed $\omega+1$ labels into the last row, use $e^n$ for $n$ and the singleton $D_0(e)$ for the top. This primitive recursive relabelling preserves all tests. Consequently termination for the last row is unprovable in either theory. The argument gives no exact reflection equivalence for the last row.

## 7. Two limitations

**Eliminating the measures.** Choose instead any appropriately spaced regular uncountable cardinals, with $\kappa_0$ many ranges for the recursive labels. Keep the same hulls, and define
$$
q_i(s)=\min\{x\in I_i:\omega^x=x,\ H_s(x)\cap\kappa_i\subseteq x\}.
$$
Here hulls use earlier $q$-answers. Retain an answer just when the address is supported in the hull there. Use ordinal candidates $x$ that are epsilon numbers. Start above $b_i$ and repeatedly choose a larger epsilon number below $\kappa_i$ bounding the part of the current hull below $\kappa_i$. This is possible by regularity and the size bound. At the supremum after $\omega$ steps, continuity gives closure. The supremum is still an epsilon number, so all finite label codes from smaller exponents fit below it.

For the ZFC version $q_i$ is nondecreasing. If $s$ is visible at $x=q_i(s)$ then $x$ itself is added to $H_{s^+}(x)$, breaking closure there. If invisible, the hull is unchanged. Thus the same strict-change criterion holds, and §§4–5 give exactly the same comparison and retention rules. In particular the finite result is provable in ZFC. 

**Finite quotients.** Even with two labels there is no single finite compositional summary recognizing legality of all expressions. Put $v=D_1(D_1 0)$, $u_n$ the forest of $n$ copies of $v$, $T_n=D_1(D_0 u_n)$. All $T_n$ are legal because the inner $0$ blocks the outer $1$. But
$$
D_0(u_m+T_n)\ \text{passes exactly when}\ n\le m.
$$
Indeed $v>T_n$ and the decisive test compares $u_n$ with $u_m+T_n$. Thus every pair of $T_n$ can be separated by a context. This rules out a finite recognizer that decides legality at one level. It leaves open an approximation losing precision at each operation.

## Checks and references

Enumeration for the self-labelled version gives counts $1,1,2,5,14,42,134,441,1496,5194$ at exact costs zero through nine. I checked the ordering of label-depth stages, the strict label bound and the padding maps for $d=1,2,4$ on these 7,330 positions. I also checked the two-label separation example for $m,n<8$. The tests do not check the infinitary or metamathematical arguments.

1. Golshani and Poveda, [The tree property at double successors of singular cardinals of uncountable cofinality with infinite gaps](https://apoveda.scholars.harvard.edu/sites/g/files/omnuum10651/files/apoveda/files/1808.06390-2.pdf), Definition 2.1.
2. Van der Meeren, Rathjen and Weiermann, [An order-theoretic characterization of the Howard–Bachmann hierarchy](https://eprints.whiterose.ac.uk/105924/1/An-order-theoretic-characterization-of-the-Howard-Bachmann-hierarchy---Van-der-Meeren%2C-Rathjen%2C-WeiermannA.pdf), Definitions 10–12 and Lemma 2.
3. [Proof Theory, Appendix D](https://plato.stanford.edu/entries/proof-theory/appendix-d.html), Theorem D.1.
4. Buchholz, [A new system of proof-theoretic ordinal functions](https://epub.ub.uni-muenchen.de/3841/1/3841.pdf), Annals of Pure and Applied Logic 32 (1986), 195–207, especially pp. 200–204.
5. Freund and Rathjen, [Well ordering principles for iterated $\Pi^1_1$-comprehension](https://doi.org/10.1007/s00029-023-00879-2), Definitions 1.1 and 1.4, Example 1.5 and Theorem 1.6.
