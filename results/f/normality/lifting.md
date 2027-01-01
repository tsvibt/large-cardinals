> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normality/lifting.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Covering two fixed transitive ZFC models

This is a consequence of the predicate-family theorem [T, §4][T] in the recovered ZFC universe. It extends the maps to models containing new subsets at each endpoint. It also isolates an obstruction to weak amenability for the extended maps. It does not prove reflection for a huge cardinal.

## 1. Statement

Take one pair $a<b$ satisfying $P_*(a,b)$ in [the predicate-family theorem][T]. Both are inaccessible. At $t=a,b$ write $s(t)$ for the first inaccessible $d>t$ with $V_t\prec V_d$. Recall the families
$$
 V_t\subseteq B_t\subseteq\mathcal P(V_t),\qquad |B_t|=t.
$$
They are closed under codes for sequences of length less than $t$, and under definable subsets of $V_t$ in $V_{s(t)}$ using $t,B_t$ and finitely many members of $B_t$. In particular $t,V_t\in B_t$. Every $z\in B_b$ is hit by an $H:B_a\to B_b$ such that, for all formulas and tuples from $B_a$,
$$
 V_{s(a)}\models\varphi(a,B_a,\vec x)
 \quad\Longleftrightarrow\quad
 V_{s(b)}\models\varphi(b,B_b,H\vec x).                         \tag{1}
$$
Its open restriction $h:V_a\to V_b$ has critical point $r$ and $h(r)=a$.

**Theorem.** There are two fixed transitive set models $X_a,X_b$ of ZFC satisfying
$$
 |X_t|=t,\qquad {}^{<t}X_t\subseteq X_t,\qquad V_t\cup\{t,B_t\}\subseteq X_t,
 \qquad X_t\models |B_t|=t.
$$
For every $y\in X_b$ there is an elementary
$$
 j:X_a\to X_b,\qquad j\restriction B_a=H,\qquad j(B_a)=B_b,
 \qquad \operatorname{crit}(j)=r,\quad j(r)=a,\quad j(a)=b,       \tag{2}
$$
with $y$ in its range, for some $H$ as in (1). Every list of fewer than $a$ target elements can be hit simultaneously and the critical point can be required to exceed any prescribed ordinal below $a$. In addition, every $H$ as in (1) extends to at least one (2) between these same models.

The families $\mathcal P(V_t)\cap X_t$ strictly extend $B_t$. The models $X_t$ retain their own power sets and well-orders of those power sets. They need not be correct about the ambient power set at $t$.

## 2. A uniformly coded hull closed under short sequences

All constructions in this section take place in $U=V_{s(t)}$, with parameters $t,B=B_t$. This is a full inaccessible rank. The set $B$ is transitive. Let $R$ be the class of hereditarily definable sets allowing ordinals, the set $B$, and finitely many members of $B$ as parameters. Here definability uses the ordinary local convention, unique definition over a rank $V_\eta^U$ with the parameters and a formula code. Use the class predicate for $R$ defined in $U$.

We detail the facts about this variant of HOD. Local definability is equivalent to definability in $U$ with the same allowed kinds of parameters, by reflection in one direction and set satisfaction in the other. Thus definitions can be composed. The class $R$ contains all ordinals, $B$ and all its members. It satisfies ZF by the ordinary relativization argument. For example the internal power set of $x\in R$ is the set of all subsets of $x$ in $R$, definable from $x,B$ and hereditary because all its members belong to $R$. For Replacement use the relativized formula in $U$ and the same argument for its image. Pairing, Union, Infinity, Separation and the remaining axioms follow by transitivity and the corresponding operations. For every nonempty $x\in R$ there is in $R$ a surjection
$$
                     \alpha\times B^{<\omega}\longrightarrow x       \tag{3}
$$
for some ordinal $\alpha$. Indeed bound the ordinal codes of local definitions sufficient to represent its elements, including the defining rank and the formula, leaving the finite $B$-tuple variable. Decode the good definitions with value in $x$ and use one fixed member as default. The decoder so obtained is definable from the allowed parameters and is hereditary. Ordinal codes here can be ordered first by the largest ordinal needed and then by length and lexicographic order.

Choose the least $\delta>t+\omega$ of cofinality at least $t$ in $U$ such that
$$
                    D=V_\delta^R\models\mathrm{ZF}
                 +\text{(3) for every nonempty set}.
$$
This requirement uses only satisfaction for a set, including the test on all ZF codes. For existence reason externally. The computation of $R$ is a set in the ambient universe, of height $s(t)$. The heights with $V_\delta^R\prec R$ include a club in $s(t)$ by closing under bounds on witness ranks for the set satisfaction relation. Each proper rank has size less than $s(t)$ there. Choose such a height of cofinality $t$. All the tests for this candidate agree in $U$. The choice of the least candidate and the resulting $D$ are therefore first-order definable in $U$. This does not use a truth predicate for $U$ in $U$.

We construct an elementary submodel $L\prec D$ with a uniform system of codes from $B$. Include $t,B$ and every member of $B$. For each existential formula with parameters already in the hull, if there is a witness in $D$, choose the least ordinal code of a local definition in $U$ that gives such a witness for some finite tuple from $B$. Include the outputs of this code for all successful tuples. The code names a definition over a rank of $U$, with $B$ allowed. The least-code operation is uniform, since truth in $D$ and in the local defining ranks uses set satisfaction. Also close under forming sequences of length below $t$.

Here is a precise verification that these instructions are simultaneous and stay in $D$. Use well-founded expression trees of size less than $t$. Nodes are constants, the preceding witness operations with a formula and a finite tuple from $B$, or sequence formation with children indexed by an ordinal less than $t$. Use only successful witness operations. The tree shape, node types, child orders and ordinals can be presented on an ordinal below $t$ by a code in $V_t$. A list of all its $B$-labels is coded by a member of $B$, and both pieces together have one such code. This follows from the short sequence and definable closure assumptions, using tagged tuples below $t$. All evaluations are uniform in $U$ from $t,B$ and the code.

Induct on tree rank. At a sequence node the list of values is definable in $U$ from the expression code and the allowed parameters. Its members are in $R$ by induction, so it belongs to $R$. Its rank is below $\delta$ by the cofinality bound. This proves the required membership in $D$. Conversely any ambient list of fewer than $t$ values can be made into one expression by choosing their trees and grafting them at a sequence node, using regularity of $t$. The same argument applies to the witness operations. Thus the range $L$ of evaluations is closed under all such sequences and is elementary by the witness test. Its size is $t$.

Collapse $L$ transitively to $N_t$. It satisfies ZF and (3), is closed under ambient sequences shorter than $t$, and the collapse fixes $t,B$ and every member of $B$. For sequence closure take the list of inverse images, use closure of $L$ and collapse it, noting that its length and every index are fixed. Moreover
$$
                         \mathcal P(V_t)\cap N_t=B.                \tag{4}
$$
Indeed the inverse image of a subset of $V_t$ is itself a subset of $V_t$ by elementarity and hence is unchanged by collapse. Every hull element is definable in $U$ from $t,B$ and a member of $B$. Apply definable closure.

The construction of $L,N_t$ and the evaluation followed by collapse is uniform in $U$. Write $E_t:B_t\to N_t$ for the resulting surjection, using a fixed default on invalid codes. By (1) the rule
$$
                   j_0(E_a(c))=E_b(H(c))
$$
is well-defined and elementary, by applying (1) to satisfaction in the set models $N_t$. It extends $H$ and takes $a,B_a$ to $b,B_b$. Every target element of $N_b$ can be hit, jointly with any specified finite tuple, by covering codes.

## 3. Recovering Choice with a fixed source generic

In $N_t$ use $P_t$ consisting of sequences from $B_t$ of length below $t$, ordered by end extension. This contains every such ambient sequence and is externally closed under descending sequences of length below $t$. For the closure assertion take the union, using regularity and closure of $N_t$. It is the same definition at both heights, so $j_0(P_a)=P_b$.

Choose a single $N_a$-generic $g$ for $P_a$ by meeting at most $a$ dense sets in a descending construction. For any $p_0\in P_a$ an automorphism in $N_a$ moves $g$ to a generic $g'$ containing $p_0$ without changing $N_a[g]$. Indeed the initial segment of the generic sequence of the desired length belongs to $N_a$. At each of those positions use the transposition of its value with the corresponding value of $p_0$. Act identically at the remaining positions.

For a $P_b$-name $\tau\in N_b$ and $p\in P_b$, take $j_0$ as above hitting $(p,\tau)$ with preimage $(p_0,\tau_0)$. Move the source generic to $g'$ containing $p_0$. The union of the conditions in $j_0\,''g'$ is a condition $q\in P_b$ extending $p$. This uses $|g'|\le a<b$, regularity of $b$ and closure of $N_b$. Any target generic containing $q$ admits the evaluation lift from $N_a[g']=N_a[g]$ with $\tau$ evaluated in its range.

For each of the at most $b$ target names take this dense requirement on $q$, in addition to the dense sets from $N_b$. The requirements are ambient sets. A descending construction of length $b$ gives a single $N_b$-generic $G$ meeting all of them. Put
$$
                           X_a=N_a[g],\qquad X_b=N_b[G].
$$
The ordinary evaluation lifts give the claimed coverage by (2). To lift an arbitrary specified $H$, form the master for $j_0\,''g$. Now use an automorphism in $N_b$ moving $G$ to a generic containing this master. This keeps $X_b$ unchanged, with no simultaneous requirement on the name of a target element in this last argument.

The sizes are $a,b$ by counting names. Closure under short ambient sequences passes to each extension by collecting a short list of names in its ground model. The generic enumerates $B_t$ by $t$. By (3) it therefore well-orders every old set, and evaluation of sets of member names suffices for Choice on all new sets. The heights $t$ are still inaccessible internally by ambient regularity and agreement below $t$. Coding the generic enumeration as a tagged subset of $V_t$ gives a new predicate by (4) and Cantor's theorem in $N_t$. For simultaneous coverage of a list of length $\xi<a$, use closure of $X_b$ and hit the list together with $\xi$ and any prescribed ordinal below $a$. Every ordinal below $a$ in the range must have preimage below $r$ and so is fixed. Thus $r>\xi$, and evaluation hits the individual entries.

## 4. The seed and weak amenability

For any (2) let $I=\{x\subseteq a:\operatorname{otp}(x)=r\}$ and $S=j\,''a$. The domain $I$ is correct in $X_a$ by regularity of $a$ and agreement on $V_a$. The seed $S$ belongs to $V_b$. In the ambient universe set
$$
                  U_j=\{A\in X_a:A\subseteq I,\ S\in j(A)\}.
$$
This is a fine normal ultrafilter for the predicates and selectors in $X_a$, complete even for ambient lists of its members of length below $r$ by short sequence closure. For a selector $f$ the value $j(f)(S)$ lies in $S$, so one constant fiber is large. The other tests are the usual Boolean, singleton and fixed-index intersection tests. Also $U_j\in V_b$ by transitivity and the size of $X_a$. Even $j$ itself belongs to $X_b$ by closure there under $a$-sequences of its elements.

Call $U_j$ weakly amenable here if for every $a$-sequence of subsets of $I$ in $X_a$, the set of indices of its large members belongs to $X_a$. An exact test is
$$
      \forall F\in X_a\quad
      (F:I\to\mathcal P(r))\ \Longrightarrow\ j(F)(S)\in X_a.         \tag{5}
$$
Given a sequence $\langle A_i:i<a\rangle$ take
$$
              F(x)=\{\operatorname{otp}(x\cap i):i\in x,\ x\in A_i\}.
$$
Then $j(F)(S)$ is exactly the set of indices selected, since $S$ enumerates the $j(i)$ in order. Conversely for a supplied $F$ use $A_i=\{x\in I:i\in x,\ \operatorname{otp}(x\cap i)\in F(x)\}$. These transformations are available in $X_a$.

Applying (5) to constant functions gives the necessary condition
$$
                    j\,''\mathcal P(r)\subseteq X_a.              \tag{6}
$$
For $z\subseteq r$ use the sequence
$$
                  A_i=\{x\in I:\operatorname{otp}(x\cap i)\in z\},
                  \qquad i<a .
$$
It is in $X_a$ and the indices selected are exactly $j(z)$ because $\operatorname{otp}(S\cap j(i))=i$. In particular take any $x\subseteq a$ outside $X_a$. Such an $x$ exists by size and belongs to $V_b$. A lift covering $x$ has $x=j(z)$ for some $z\subseteq r$, so fails (6). This holds even for a lift hitting $x$ jointly with any prescribed short list. In particular requiring any fixed such list in the range cannot guarantee weak amenability for all the maps satisfying that requirement.

There is a canonical obstruction to putting the source model in the range. Suppose $C=\mathcal P(a)\cap X_a$ belongs to the range of $j$. This follows in particular if $X_a$ belongs to its range, since $a=j(r)$. In $X_b$ we have $|C|=a$ by ambient size and agreement on $V_b$. The preimage $C_0$ thus has size $r$ in $X_a$ and is a subset of $\mathcal P(r)$. Choose $z\subseteq r$ outside $C_0$ by Cantor's theorem. Now $j(z)\notin C$, violating (6). The argument works even for a range element of size $a$ containing $C$. Thus **every** map capturing the source model fails weak amenability.

## 5. The obstruction for the concrete maps

There is a stronger test that does not need $X_a$ in the range. Suppose
$$
                              B_a\in\operatorname{ran}(H).
$$
Here $B_a$ is one element of $V_b$, distinct from the assertion $j(B_a)=B_b$. Let $\theta=\operatorname{Ord}\cap N_a=\operatorname{Ord}\cap X_a$. We claim
$$
                         \theta\in\operatorname{ran}(H).
$$
Indeed $V_a\prec V_b$ by the usual critical restriction and transfer, so $s(a)\le b$. In $V_{s(b)}$ the ordinal $\theta$ is uniformly definable from $a,B_a$ by running §2 inside the set $V_{s(a)}$ and taking the height of the collapse. All these tests agree since $s(a)\le b<s(b)$. Write $a=H(r)$ and $B_a=H(C)$. Apply (1) to the assertion that the definition from the two supplied parameters yields a unique ordinal below $b$. On the source side this gives $\theta_0<a$, hence $\theta_0\in B_a$, and (1) applied to its defining property gives $H(\theta_0)=\theta$.

Since $|\theta|=a$, we have $|\theta_0|=r$ by open-rank elementarity. Choose a well-order on $r$ of type $\theta_0$, coded by $z\subseteq r$ using a fixed definable ordinal pairing. Then $H(z)=j(z)$ codes a well-order on $a$ of type $\theta$. This is impossible for any member of $X_a$. In a transitive ZFC model containing that code, its actual well-foundedness implies internal well-foundedness and the internal collapse has the actual order type. Thus (6) fails. The argument applies to **any** transitive ZFC model of that same height containing $V_a\cup\{a\}$ and any elementary lift agreeing with $H$ on $V_a$. Changing the generic while preserving the height cannot repair this problem.

One can dispense with the specific definition of $\theta$. For any such transitive ZFC source $X$ with $V_a\cup\{a\}\subseteq X$, the well-order test gives
$$
          U_j\text{ weakly amenable}\quad\Longrightarrow\quad
                    \sup h\,''(r^+)\le (a^+)^X .                   \tag{7}
$$
Every ordinal below $r^+$ has a well-order code on a subset of $r$, and a code on a subset of $a$ belonging to $X$ has order type strictly below $(a^+)^X$. In particular the obstruction persists whenever the height of $X$ has size $a$ and is definable over $V_{s(a)}$ from $a,B_a$ and finitely many members of $B_a$, **even if those members are outside the range**. For the fixed definition bound all uniquely defined ordinals below $a^+$ as the finite tuple varies. There are at most $a$ such ordinals. Their supremum plus one is below $a^+$ and uniformly definable from $a,B_a$ using set satisfaction in $V_{s(b)}$. It is in the range of $h$ by the argument above, with preimage below $r^+$. Thus (7) fails.

For the concrete maps obtained by the regular direct-limit construction in [T, §3.3][T], the extra range hypothesis holds automatically. Write $a=\kappa$, $b=\lambda$ there, and let $e:V_a\to V_b$ be the ground open map with critical point $r$ and $e(r)=a$. The iteration agrees at $r,a,b$ by [K, §4][K]. In the ground $V_a$ take the canonical $Q_r$-name for $B_r=\mathcal P(M_r)\cap X_*[G_r]$ as in [T, §3.1][T]. This is a bounded-stage name for the lift at $a$. Concretely, use every relation on the tags below $r$ as a predicate name, with the usual translation of bounded names along complete inclusions, and put all these names into one name with top condition. All the codes, the translations and the set of codes belong to the ground $V_a$. The definition from $r$ over that rank transfers by $e$ to the same definition from $a$ over the ground $V_b$. It uses all the target codes there. The open-rank lift acts by evaluation on this bounded-stage name, by [F, §5][F]. Therefore
$$
                              H(B_r)=B_a.
$$
It follows that **none of the lifts of these particular maps through the models of §§2–3 has a weakly amenable seed ultrafilter**. This is a limitation of the chosen model heights and the indicated maps. It does not exclude other heights or another measure.

[T]: ../columns-and-reflection/F-truth-above-the-image.md

[K]: ../columns-and-reflection/F-coverage-and-endpoint.md
[F]: ../columns-and-reflection/F-full-rank.md
