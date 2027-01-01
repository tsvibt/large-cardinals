> **Provenance.** Imported 2026-12-31. Source: branch cardinals/two-history-copying, commit ca70cfa997c5, path jobs/2026-12-27-two-history-copying/ABBA-full-table.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped, one working word changed. Not peer reviewed.

# The full two-history table

Supercompactness program · 26 December 2026 · Proof draft  
Follows *Breaking ABBA with two normal measures* · [Project criteria](../../../method/criteria.md)

## 1. The answer and the reason to change direction

For the varying-sum pair of the previous draft, let $G_w$ denote ordinary composition in written order, rightmost letter acting first. Let $g_i$ be the ordinal graph of letter $i$ on a sufficiently large common fixed ordinal. Write $x_v=G_v(\kappa)$ and
$$
 C_i(u,v)=[G_u(g_i)(x_v)>x_v].
$$

**Theorem.** For *all* words $u,v$, including the empty word,
$$
 \boxed{C_A(u,v)=[K(u)\le_{\rm lex} K(v)],\qquad
        C_B(u,v)=[u\text{ is a prefix of }v].}
$$
The key $K$ of $B^{d_0}AB^{d_1}\cdots AB^{d_k}$ is $(k,d_0,\ldots,d_k)$. A prefix can be the whole word. Equivalently, the first column tests the order $x_u\le x_v$.

| Graph history $u$ | Point history $v$ | $C_A$ | $C_B$ |
|---|---|---:|---:|
| $A$ | $BA$ | 1 | 0 |
| $A$ | $B^{100}$ | 0 | 0 |
| $AB$ | $BA$ | 1 | 0 |
| $BA$ | $AB$ | 0 | 0 |
| $B$ | $ABBA$ | 1 | 0 |
| $B$ | $BABA$ | 1 | 1 |

Thus a copy by $A$ of the $A$ graph moves the point $Bv$ exactly when $v$ contains at least one $A$. A copy by $A$ of the $B$ graph never moves such a point.

**Which part actually needs the measures?** The $A$ column follows from the point order alone for any such pair with common critical point. Below $x_u$ the copied graph fixes everything. Above or at $x_u$, the sequence $x_{uA^n}$ starts at $x_u$ and eventually exceeds any prescribed word point by counting $A$'s. The copied graph sends each term to the next. Hence it moves every word point in every half-open interval $[x_{uA^n},x_{uA^{n+1}})$. The same proof for $B$ covers a smaller interval. The points $x_{uB^n}$ stay below $x_{uA}$. The real issue is why the $B$ graph fixes points in other branches even far above that cut.

There are three stronger conclusions.

* In the entire family of finite schedules defined in §2, the two observations $C_A(B,A)=1$ and $C_B(B,A)=0$ alone force both formulas and the order of the point words. This is a rigidity theorem **within that family**.
* Even if a copied graph supplies the next point, every comparison of outputs has a finite calculation. For example, $B(g_A)(A(\kappa))$ lies strictly above every $BAB^n(\kappa)$ and strictly below $BBA(\kappa)$. No ordinary word supplies it. The calculation including these new points fits below $\varepsilon_0$. Allowing all schedules gives order type exactly $\varepsilon_0$.
* Using only the original two maps and applications of their copied ordinal graphs, one point can encode **any subset of the words of a given length** for the $B$ copies to read. Section 6 gives an explicit construction.

The distinction between the two families matters. The original word orbit has order type $\omega^\omega$. The full schedule family is an enlargement. I do not claim that repeatedly applying the original copied graphs reaches every schedule value.

**Program decision.** This resolves the uncomputed entries for the construction. The two-bit tests have a direct finite explanation, including under many changes of the measures. The larger calculation gives a fixed ordinal bound in ZFC. I would stop seeking independence from these schedules alone. Section 8 gives a concrete test for a genuinely different pair.

## 2. One finite operation

A **schedule** is a finite string of nonnegative integers. A zero makes a new draw. A positive integer $j$ refers to the $j$th zero of this string, counting from 1, and that zero must have occurred earlier. Call the reference a replay. It may be delayed or repeated. When concatenating schedules, renumber the draws and references of the second one so that they are fresh.

For the original two letters use $B=(0)$ and $A=(0,1)$. Thus $BA=(0,0,2)$ and $AB=(0,1,0)$.

**Comparison.** Scan two schedules from the left, making a single list of output draws. Each input draw will have a number in this common list.

1. A draw has priority 0. A replay has the number assigned to its referenced draw in the common list.
2. Emit the smaller priority and advance that side, advancing both on a tie. An emitted zero makes one new common draw, assigned to both sides if they tied.
3. Stop as soon as a side runs out. The first to run out is smaller. Simultaneous exhaustion means equality.

**Copy calculation.** Use the same scan for graph history $s$ on the left and point history $t$ on the right. Keep the emitted string. If the point runs out strictly first, return that string. Otherwise append the schedule $c$ for the original graph with fresh draw numbers, then finish emitting the unread point suffix. References to earlier draws retain their common numbers, and new draws receive fresh numbers in order. Denote the result by $I(s,c,t)$.

For $s=B$, $c=A$, $t=A$ the initial draws tie. The graph history ends, so we insert a new draw and its replay before the point's outstanding replay. The answer is $(0,0,2,1)$.

This operation terminates by the number of unread symbols. Its output length is at most $|s|+|t|+|c|$. The question is how much order structure these scans encode, and how they compute the action of real copies.

## 3. Why the scan computes ultrapowers

Take a normal measure $D$ and normal measures $U_i$ for $i<\kappa$ on $\kappa$, with $D\triangleleft U_i$ for all $i$ and $U_i\triangleleft U_j$ for $i<j$. Write $B=j_D$ and $L_i=j_{U_i}$. The relation $P\triangleleft Q$ means $P\in M_Q$. Put $\rho=(2^\kappa)^+$.

Interpret a schedule as iterated almost-everywhere quantifiers in written order, the leftmost outermost. A zero samples a new index $i$ by $D$. A replay of that draw samples by $U_i$ and **does not change** the saved index. This gives a $\kappa$-complete ultrafilter on a finite power of $\kappa$. Write $J_s$ for its ultrapower, using the identity for the empty schedule, and $y_s=J_s(\kappa)$. For a suffix, earlier indices can be fixed as parameters.

Every such map fixes $\rho$ by counting functions below $\rho$ and continuity at $\rho$. Put $g_c=J_c\upharpoonright\rho$ on ordinals. A leading draw acts on an argument $X$ as
$$
 [i\mapsto J_{\text{suffix}(i)}(X)]_D .
$$
Here the suffix has access to the newly saved $i$. A leading replay of an already saved $i$ acts by $L_i$ on the remaining value. Both formulas follow by currying representatives. For the first, the $D$-classes of families of elements of the section ultrapowers form a transitive submodel of $M_D$, since the section models are transitive. Representatives can be chosen section by section. This gives the same collapse on sets, including graphs. In particular concatenation with fresh indices acts by ordinary composition on ground arguments.

**The needed absorption is on graphs as well as ordinals.** For a normal ultrapower $e$ at $\nu<\kappa$ and any of these $J$, we have $eJ=Je$. The map $J$ fixes the smaller measure and its target has all the $\nu$-sequences needed to compute the smaller ultrapower on that target. Also $e$ fixes $\kappa$ and $\rho$.

The ordinal graph $g=J\upharpoonright\rho$ satisfies $e(g)=g$. Indeed write any $\xi<\rho$ as $e(h)(\nu)$ with $h:\nu\to\rho$. Since $g\circ h=J(h)$,
$$
 e(g)(\xi)=e(J(h))(\nu)=J(e(h))(\nu)=J(\xi).
$$
It follows that $e$ fixes every argument $X$ of the form $J_t(\kappa)$ or $J_t(g_c)$, including suffixes with saved parameters. This uses commutation with the particular ultrapower $J_t$. It does not require that $e$ fix the saved parameters.

Whenever $P\triangleleft Q$ are among our normal measures, we therefore have
$$
 j_P(j_Q(X))=j_Q(X) \tag{1}
$$
for these arguments. In $M_Q$, represent $P$ by normal measures $P_\nu$ on $\nu$ almost everywhere. This uses normality of $Q$. The internal $P$-ultrapower fixes $j_Q(X)$ by Łoś and the preceding invariance. Closure under $\kappa$-sequences makes the calculation agree with the external one.

**Verification of the two scans.** In any fixed finite scan, successive common draws are strictly increasing almost everywhere. This requires only that each new draw exceed finitely many saved indices. The priority ordering of replay measures is consequently their Mitchell ordering.

* Two initial draws use the same outer $D$ for comparing or evaluating representatives. Two equal replays factor out the same $L_i$.
* With two unequal replays the smaller map fixes the entire other value by (1). Thus for comparison we cancel the smaller map on both sides. For evaluation we put it on the output, using preservation of evaluation whether it acted on the graph or on the point.
* With a draw against a replay the replay value is fixed by $B$, again by (1). Represent it by the constant family in the outer $D$-ultrapower. Only the draw side advances, and the emitted draw is retained in the evaluation.

At exhaustion a nonempty suffix always moves $\kappa$, since its product is nonprincipal and $\kappa$-complete with critical point $\kappa$. If the point ends strictly first, the residual graph first moves the image of $\kappa$ under the residual graph history, so it fixes $\kappa$. If the graph history ends first or simultaneously, apply the original graph by prepending $c$ to the remaining point. Induction on unread length proves both the comparison and
$$
 J_s(g_c)(y_t)=y_{I(s,c,t)}. \tag{2}
$$
The scan itself depends only on the ordering of the finitely many draws, so the induced comparison is constant on the required measure-one sections.

## 4. A finite tree for every value

Write $\phi(z)=\omega^{z+1}$. Use finite rooted trees written as
$$
 x=\phi(z_1)+\cdots+\phi(z_k)+n,\qquad z_1\ge\cdots\ge z_k,\quad n<\omega.
$$
The children are themselves such trees. The terminal number is allowed at every node. Compare the child lists lexicographically, shorter first for a proper prefix, then compare the terminal numbers. This is just comparison in Cantor normal form. Denote the set of terms by $H$.

To compute $r(t)$ start at 0. On a draw save the present term $z$ and add 1. On a replay of its register add $\phi(z)$ on the right. Equivalently discard the terminal number and all trailing children strictly smaller than $z$, then append $z$ as the last child and set the terminal number to zero.

**Order lemma.** The scan compares $r(s)$ and $r(t)$ exactly. Consequently $y_s\le y_t$ if and only if $r(s)\le r(t)$.

Here is an invariant that deals with the changing register numbers. Write $m$ for the rank of the emitted prefix and $a$ for the rank of either consumed input prefix. If the next symbol on that side has weight $w$ (1 for a draw and $\phi(z)$ for a replay), then
$$
 m=a+d\quad\text{for some }d<w.
$$
Each saved register has the same term in its original input and in the output, with its translated draw number. Initially both assertions hold. In particular a side about to draw has $a=m$, so the saved term agrees. Successive common draws save strictly increasing terms, hence weight order is priority order. When a side advances, $d+w=w$ and it catches up exactly. On a waiting side the emitted smaller weight added to $d$ stays below $w$ by additive indecomposability. At exhaustion the finished side has rank $m$ and an unfinished side must end strictly higher. This proves the lemma. It also shows that continuing with the unread point suffix alone, without inserting anything, would recover the original point rank.

**Concatenation.** Define $P_a(n)=a+n$ for a finite term. At a node with children replace each child $z$ by $P_a(z)$ recursively and retain the terminal number. Then
$$
 r(st)=P_{r(s)}(r(t)). \tag{3}
$$
Indeed this substitution is strictly increasing and takes values at least $a$. For finite inputs its values are below $\phi(a)$, while a term with children maps to at least $\phi(a)$. Comparison of nonempty lists reduces to comparison of the children. Thus substitution preserves the discarding rule on a replay. At the first replay the new power swallows the previous finite increment and the initial $a$. This proves (3) by following the schedule.

**Range.** All of $H$ occurs. For any target term list its distinct subterms including itself and zero in increasing order. Start at zero, and at each listed value other than the last make a draw to save the value. From the resulting successor one can reach the next value by appending the required suffix of its Cantor normal form. More explicitly, if the child lists match, add the difference of terminal numbers by draws. Otherwise append the target children after the longest common initial list, then its finite tail. The first appended power absorbs any smaller remaining summands. Every needed child was listed earlier, so its register is available. Extra draws do no harm.

These terms all lie below $\varepsilon_0$. Conversely map an ordinary Cantor normal form below $\varepsilon_0$ to a tree by replacing each summand $\omega^z$ by $\phi(\bar z)$ recursively, including repetitions and exponent zero, with $\bar 0=0$. This preserves strict order. Hence the quotient of **all schedules** by equality of their points has order type exactly $\varepsilon_0$. This use of the full family permits delayed and repeated references.

## 5. Actual outputs of copies

Put $\alpha=r(s)$, $b=r(c)>0$, $\delta=P_\alpha(b)$ and $x=r(t)$. We will compute the rank of (2) without using a schedule representative. Define $F(x)$, with $\alpha,b$ fixed, by the following rules.

| Condition | Answer |
|---|---|
| $x<\alpha$ | $x$ |
| $\alpha\le x<\phi(\alpha)$ | $\delta+q$ where $\alpha+q=x$ |
| $x\ge\phi(\alpha)$ | Replace each child $z$ of $x$ by $F(z)$ and retain the terminal number |

The remainder $q$ is unique. It is computed by the suffix procedure of §4. For the two original graphs $\delta=\phi(\alpha)$ for $A$ and $\delta=\alpha+1$ for $B$.

**Proof.** First, $F$ is strictly increasing and $F(x)\ge x$. In the middle interval this follows from $\delta>\alpha$ and strict increase of ordinal addition in the right argument. Its outputs are below $\phi(\delta)$ by additive indecomposability. The top interval has a first child at least $\alpha$, hence the new first child is at least $\delta$ by induction. Comparison there reduces to shorter trees. For inflation in the middle interval use weak monotonicity of addition in the left argument. These arguments can be made simultaneously by induction on height.

For $x<\alpha$ the graph fixes the point. Otherwise run the scan until the graph history ends. Its emitted prefix has rank $\alpha$. All registers created so far have addresses strictly below $\alpha$. Inserting $c$ changes the rank to $\delta$ and leaves all earlier registers available. Without insertion, completing the remaining point would give $x$ by the order lemma.

Follow the remaining point simultaneously with and without the insertion. As long as replays use only old registers, the same increments are added to $\alpha$ and $\delta$. Their finite sum is below $\phi(\alpha)$. This gives precisely the middle rule. A register saved in the remaining suffix at rank $z\ge\alpha$ now saves $F(z)$ by induction on the suffix. Its first replay of this kind adds $\phi(F(z))$, swallowing all earlier terms below $\phi(\delta)$, just as $\phi(z)$ swallows everything below $\phi(\alpha)$ on the original side. Thereafter the two lists update in parallel. Small children below $\alpha$ are unchanged, large ones are transformed by $F$, and strict increase preserves each deletion comparison. This gives the top rule and proves the formula.

**Movement.** Define $\Sigma(x)$ by visiting every node of the tree, including its root. At each node include its whole subtree with the terminal number replaced by each integer from zero through its actual terminal number. Take the union over nodes. Then
$$
 [F(x)>x]=
 \begin{cases}
 [\alpha\le x] & b\text{ infinite},\\
 [\alpha\in\Sigma(x)] & 0<b<\omega .
 \end{cases} \tag{4}
$$
For infinite $b$, $\delta\ge\phi(\alpha)$, so the middle interval moves throughout. For finite positive $b$, $\delta=\alpha+b$, so movement there means exactly that $q$ is finite. In that interval every child is below $\alpha$. In the top interval terminal truncation of the root cannot give $\alpha$, and movement is equivalent to movement of at least one child. This proves (4).

**Example outside the word orbit.** Put $Z=B(g_A)(A(\kappa))$. The schedule in §2 gives
$$
 r(Z)=\omega^2+\omega,\qquad
 \omega^2+n=r(BAB^n)<r(Z)<r(BBA)=\omega^3.
$$
Here $r$ denotes the rank label of a point, justified by §4, and a word in $r$ denotes its expansion from §2. Ordinary word terms have at most one child per node, so none equals this two-child term. The graph $BA(g_B)$ fixes $Z$, because $\Sigma(r(Z))=\{0,1,\omega^2+\omega\}$ omits $\omega^2$. The graph $BA(g_A)$ moves it. This is a concrete test on the output of another copied graph.

## 6. Why two bits force the entire binary answer

First take the original letters. Appending $B$ to a history adds 1 and appending $A$ sends $x$ to $\phi(x)$. Thus ordinary words have one path of children, of length the number of $A$'s. Read its terminal numbers from the innermost node outwards to obtain the run lengths in $K$. Longer paths come later. Among equal lengths, the first differing run from the inside decides. Truncating the terminal number at any node gives precisely the ranks of all word prefixes. This proves the two formulas of §1 from (4). The words with $k$ occurrences of $A$ have order type $\omega^{k+1}$, hence all words have type $\omega^\omega$.

Now let $A,B$ stand for the ultrapowers of **any two nonempty schedules**, of ranks $a,b$ respectively. Use fresh indices on each concatenation. Assume only
$$
 C_A(B,A)=1,\qquad C_B(B,A)=0. \tag{5}
$$
The first bit requires $a\ge b$. Equality would make both bits one. If $b$ were infinite, the second bit would be one by (4). If $a$ were finite, all smaller natural numbers would occur in $\Sigma(a)$. Therefore (5) is equivalent to
$$
 a\text{ infinite},\qquad b\text{ positive finite},\qquad b\notin\Sigma(a).
$$

**Point order.** Let height mean maximal path length, starting at zero for a finite term. The height of $P_a(x)$ is the sum of the heights. Thus different numbers of $A$'s compare as in §1. For equal numbers cancel the common initial word by strict increase. A proper extension is larger. In the remaining case compare $Au$ and $Bv$ with equally many $A$'s in total. For a fixed height $h$ of the input $z$, follow the first child $h$ times in $P_a(z)$. The result is $a+n$ for some finite $n$. In $P_b(P_a(z'))$ for any $z'$ of the same height the corresponding result is $P_b(a)+n'$. Since $a$ is infinite and $b>0$, $P_b(a)$ strictly increases the first child of $a$, so $a+n<P_b(a)+n'$ for all finite $n,n'$. Thus $Au$ comes before every $BAu'$ with the same count of $A$'s, and extra leading $B$'s can only increase the latter. This proves the key rule and therefore the $A$ column.

**The prefix column.** The relation $d\in\Sigma(x)$ is reflexive and transitive by its subtree description. For any $c,z$ we have

1. $c\in\Sigma(P_c(z))$.
2. Below $c$, the sets $\Sigma(P_c(z))$ and $\Sigma(c)$ agree.
3. If $d\ge c$ belongs to $\Sigma(P_c(z))$, then $c\in\Sigma(d)$.

For finite $z$, $P_c(z)=c+z$ and the claims follow by truncating the terminal number. Otherwise use induction on the children. Truncations at the root are at least $\phi(c)$ and keep a child whose support contains $c$.

For a prefix, the first property proves the required movement. A proper extension of the point word as graph history gives zero by the rank comparison. Otherwise cancel the common prefix by preservation of evaluation. Every rank of a word beginning with $B$ contains $b$ in its support. No rank of a word beginning with $A$ contains $b$ there, by the second property and (5).

* If the graph word begins with $B$ and the point begins with $A$, membership of the graph rank in the point support contradicts transitivity.
* If the graph word begins with $A$ and the point begins with $B$, the graph rank is at least $a>b$. Its membership would contradict the third property with $c=b$.

Thus (5) determines all entries. This uses the particular family of variable sums. The argument gives no such implication for arbitrary incomparable normal measures.

### Every subset of a level can be read from one point

Here we return to just $A=(0,1)$ and $B=(0)$, allowing their ordinary copies to act in succession. Fix $n\ge1$ and any $S\subseteq\{A,B\}^n$. There is a point $z$ obtained from $\kappa$ using at most $2n+|S|$ graph applications, all with history length at most $2n$, such that
$$
 [G_w(g_B)(z)>z]=[w\in S]\qquad(|w|=n).
$$
For an ordinary word point there would be at most one positive answer on this level. With copied outputs allowed, the number of possible answer vectors is the full $2^{2^n}$.

For the empty set take $\kappa$. Otherwise pad each selected word $w$ on the right by as many $A$'s as there were $B$'s in $w$. Each padded history has exactly $n$ occurrences of $A$, so each rank has height $n$. Order these histories $u_1,\ldots,u_m$ by strictly increasing ranks $a_1<\cdots<a_m$. Start at $x_{u_1}$ and apply $G_{u_j}(g_A)$ for $j=1,\ldots,m$ in that order. The first application gives rank $\phi(a_1)$. After $j$ applications the rank is
$$
 \phi(a_j)+\phi(a_{j-1})+\cdots+\phi(a_1).
$$
For $j>1$ the old sum has height $n+1$, hence exceeds $a_j$, and its largest child is below $a_j$, so the sum is below $\phi(a_j)$. Adding $a_j$ on the left would be absorbed by the first power. The middle rule of §5 therefore prepends exactly $\phi(a_j)$. The terminal truncations at the new root have height $n+1$ and cannot be queried by any length-$n$ word. All other members of its support come from the children and are precisely the ranks of prefixes of the selected padded words. At length $n$ these give exactly $S$. The initial ordinary applications use empty graph history.

For $S=\{AB,BA\}$, the padded histories in order are $ABA,BAA$. Start at $x_{ABAA}$, which already includes the first copied move by preservation of evaluation. Apply $G_{BAA}(g_A)$ once. In the order $AA,AB,BA,BB$ the four $B$ copies now read $0,1,1,0$.

This stronger coding result has a direct construction on finite trees. It does not require that all schedules be reachable by the original copies.

## 7. Normalization, common origin and checks

**Forcing.** The calculation up to here is in ZFC given the Mitchell chain, with the ground schedule ultrapowers. As in §4 of the preceding draft, under $2^\kappa=\kappa^+$ use [Woodin's Fast Function Theorem 1.5 in Hamkins, *The Lottery Preparation*, arXiv v1](https://arxiv.org/pdf/math/9808012#page=7) in a single extension. Every nonempty finite schedule is a measure on a domain of size $\kappa$. Lift with its own generating seed as the value of the fast function at $\kappa$ so the full lift is a normal ultrapower. There are only countably many schedules to choose lifts for. They agree with their respective ground embeddings on ground arguments. The bounded ordinal graphs, their images under these embeddings and all their point outputs are ground objects. Thus the computations persist, including when a concatenated word is interpreted as a composition of lifted letters. Equality of two maps on new arbitrary sets is not needed.

The earlier reduction from one supercompact uses a [Laver function](https://arxiv.org/pdf/math/0211419#page=7) to anticipate each previous sequence of measures. Factoring through the derived normal measure preserves the anticipated families of subsets of $\kappa$ because both models have the true power set and the factor fixes its elements. This yields the chain. If necessary one first prepares indestructibility and collapses the size of the power set to $\kappa^+$ with $<\kappa^+$-closed partial functions. Fast Function Theorem 1.8 preserves supercompactness. This remains a forcing result.

**Two images of one source.** For the optional common-source construction of the earlier §5, strengthen the reflected property $R(\mu)$ at the outset to require the formulas for all finite programs of copied moves from the two original letters, including comparisons between their outputs. This is still a set property of a pair on $\mu$, witnessed here at $\kappa$ and computed correctly by a sufficiently closed target. Use that property in the same synchronized selection of local pairs. Merely reflecting the earlier three-row table would not by itself justify the new assertion.

For clarity, the small earlier product $H$ in that construction also fixes every new local point. With the notation of that section, on the cutoff $\theta$ it fixes the ordinal graphs $l_i$ of the local maps $L_i$. Indeed write an ordinal below $\theta$ as $H(h)(s)$ using a finite tuple of earlier seeds. Each coordinate of $s$ is below $\mu$ by smallness of the entire earlier system. The domain of $h$ is a product of finitely many index sets, all in $V_\mu$. For $h$ into $\theta$ on that domain, $l_i\circ h=L_i(h)$. Hence $H(l_i)(H(h)(s))=L_i(H(h)(s))$ by commutation and $L_i(s)=s$. The same commutation gives $H(L_u(l_i))=L_u(l_i)$. By induction on applications, $H$ fixes every point generated locally from $\mu$.

In the earlier calculation the full copied graph on $\theta$ was $H^{|u|}(h_0\circ L_u(l_i))$ for $h_0=H\upharpoonright\theta$. On the points just considered the outer copies and the postcomposition leave the **output itself** unchanged, since both input and output are fixed by $H$. Thus finite programs also transfer. This paragraph uses the product and synchronization arguments of the previous draft. They are independent of the local scan proof.

**Finite checks.** Run the companion Python file with assertions enabled. The direct merge and recursive tree computation are implemented separately.

| Check | Result |
|---|---:|
| Schedules of length at most 6, including the empty one | 279 schedules, 97 ranks |
| Ordered pairs through 6, both original copied letters | 155,682 outputs |
| Lengths through 4 versus through 8, both directions | 508,416 outputs |
| Original graph and point words through length 8 | 522,242 entries |
| Nonempty replacement schedules through length 5 | 5,625 ordered pairs |
| Replacement pairs satisfying (5) | 305 |
| Their graph and point words through length 3 | 137,250 entries |
| Four applications, graph histories through length 2 | 473 output schedules, 228 ranks |
| Every subset of each level from 1 through 4 | 65,812 subsets, 1,050,696 individual answers |

The program also checks the first escape and 100 lower comparisons for it. Counts can overlap across tests. These computations do not check the set-theoretic or forcing arguments.

## 8. Boundaries and next steps

**Finite question answered.** Given two histories and an original letter, does the insertion scan change the comparison class of the point? For the ordinary binary encoding, and for every replacement passing (5), §1 gives the complete answer. The proofs of the scan identities and rigidity can use finite ordered trees with induction on list length and tree height in PA. Well-foundedness of all schedules modulo comparison is a separate assertion. In ZFC it follows from §4 with the exact bound $\varepsilon_0$. This yields no consistency or soundness lower bound beyond ZFC.

I checked the project's [copy trees](../finite-operations/supercompact-copy-trees.md), [lift tables](../finite-operations/supercompact-lift-tables.md), the two earlier drafts in this line, and searched by ordinal action, variable sums, commutation and word notation systems. The relevant comparisons include [Goldberg on ultrapower products](https://math.berkeley.edu/~goldberg/Papers/OnProductsOfUltrafilters.pdf), [Dougherty on critical points](https://arxiv.org/abs/math/9205202), and [formalized ordinal arithmetic](https://www.ccs.neu.edu/home/pete/pub/ordinal-arithmetic-algs-mech.pdf). The ordinal scale is classical. The distinctive calculation here is the synchronized scan and the rigidity criterion for these particular sums. I did not find the same calculation in the material checked. Priority remains open.

**Redirect.** Erasing the measures leaves a finite tree computation, including when outputs feed later copies. No hidden model fragments are needed. No comparison with LT over a weak base is claimed. The next useful test outside this family is whether a pair of normal measures at the same critical point can have the same ordinary order and the previous three prefix rows, yet have $C_B(A,BA)=1$. More generally, do those data force the full table for arbitrary normal pairs? A positive deviation would require escaping the absorption argument or the synchronized ordering of saved indices. Constructing ever longer schedules under the present rules cannot do it.

