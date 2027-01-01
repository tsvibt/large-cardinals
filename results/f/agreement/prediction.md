> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement/prediction.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 9 links remapped; one phrase reworded neutrally. Not peer reviewed.

# Varying the map while fixing the lower choices

For the inclusion in [agreement](../bounded-reflection/agreement.md), §4 gives one map meeting $r$ tests at each of $r$ prescribed points. Sections 1–3 identify exactly which bounded requests can be met if weak reflection fails and give an obstruction to averaging.

## 1. One sequence predicts all counterexamples

Use [prediction §2](../normality/prediction.md) and the lifts $j:X\to Y$ of [lifting](../normality/lifting.md) at $a<b$. For stationarily many $r<a$ we may fix one $g:r\to\mathcal P(r)$ such that $h(g)(r)$ ranges over all subsets of $a$ as the open maps $h=j|V_a$ of critical point $r$ vary. The models stay fixed. Write $W$ for the weak reflection property in [agreement](../bounded-reflection/agreement.md), with the stated single-valued finitary tests.

There is a **single** choice of the lower sequence $\vec C$ obeying the rule there such that
$$
 \{h(\vec C)(r):h\text{ as above}\}
 =
 \begin{cases}
 \{\mathcal P_r(a)\} & W(r,a),\\
 \{D\subseteq\mathcal P_r(a):D\text{ weakly stationary, reflecting nowhere at order type }r\}
      & \neg W(r,a).
 \end{cases}                                                     \tag{1}
$$

Use an absolute decoder independent of $h$. Choosing auxiliary bijections at the lower height and applying $h$ to them could make the decoding depend on the map.

An arbitrary candidate $D\subseteq\mathcal P_r(a)$ has hereditary size at most $a$. Code the membership relation of its transitive closure with a marked root, on a subset of $a$, by a subset of $a$. Use a fixed ordinal pairing by increasing maximum and then lexicographic order, including tags for the domain and the marked point. The same definition works at every inaccessible cardinal. A well-founded extensional code with unique marked point decodes by collapse to its actual value in either of the full ranks used in the prediction. Invalid codes yield the empty set. No auxiliary bijection is required.

At inaccessible $q<r$ decode $g(q)$ at $r$. Use the decoded value when it is a valid witness to failure at $(q,r)$, and otherwise use any such witness if there is one. Use the full set when reflection holds, and empty defaults at other indices. All choices are made in $V_a$. By elementarity the same priority rule holds for $h(\vec C)$ at $r,a$ in $V_b$. Thus every valid counterexample is attained by prescribing its code at $h(g)(r)$. This proves (1). If desired, one can simultaneously prescribe any further subset of $a$ by splitting the predicted bits into two columns before decoding. Changing the lower choices on a bounded set of indices also leaves (1) intact because each map fixes those indices and the changed part does not reach $r$.

## 2. Exact local freedom

Fix this sequence and suppose $W(r,a)$ fails. A family $D\subseteq\mathcal P_r(a)$ will be called nonreflecting if it reflects weakly at no subset of order type $r$, without requiring global stationarity. Let $D^+,D^-$ be disjoint lists of positive and negative queries, each of size less than $a$. Then
$$
 \exists h\quad D^+\subseteq h(\vec C)(r)
       \quad\land\quad D^-\cap h(\vec C)(r)=\varnothing
       \quad\Longleftrightarrow\quad D^+\text{ is nonreflecting}.       \tag{2}
$$
Necessity follows by downward closure. For sufficiency choose $\beta<a$ containing the union of the query sets as a subset. With $C_*$ any actual counterexample put
$$
          D=D^+\cup(C_*\setminus\mathcal P_r(\beta)).
$$
It is weakly stationary because any global closure test can be combined with the requirement to contain $\beta$. At a tested $x\subseteq\beta$ use the nonreflection of $D^+$. At every other tested $x$ combine a test excluding $C_*$ with the requirement to contain a member of $x\setminus\beta$. Tests can be combined using the marker argument in [lift §2](../bounded-reflection/lift.md). Thus $D$ is a counterexample meeting all requests, so (1) applies.

Equivalently the closure of the attainable outputs in the topology of fewer than $a$ queries is precisely the class of nonreflecting families. A reflecting family has a forbidden neighborhood because all queries on $\mathcal P_r(x)$ for one $x$ of order type $r$ number less than $a$. The converse follows from (2).

Fix the coding set $E$ of [agreement §2](../bounded-reflection/agreement.md). It is the same set for all maps since the bijection $w$ may be chosen once in $X$. For any $x\in E$ set
$$
                    D_x=\{e_x\,''y:y\in C_{q_x}\}.
$$
This family has size $r$. Its union is $x$ by weak stationarity at $q_x,r$, and regularity of $r$ precludes a smaller size. The upper bound follows from inaccessibility of $r$. It reflects at $x$ by pulling tests back. Thus its $r$ positive queries cannot be realized together. **Every pattern on fewer than $r$ queries can be realized**, even if some arbitrary further negative requests fewer than $a$ are added without conflict. Indeed the union of fewer than $r$ positive queries has size less than $r$, so at any tested point a constant outside this union excludes the positive family. This also proves the minimality of $r$ for an inconsistent set of requests under the failure assumption.

## 3. What a fine average can lose

Assume in addition $a$ is measurable, as at the supercompact endpoints of the earlier argument. The empty output is in the closure computed in §2. It can be realized by averaging genuine measures at the cost of losing normality even on an old selector.

For $\xi<a$ let $A_\xi$ be the old positive query that the point $x$ lies in $E$, $w(\xi)\subseteq x$, and $e_x^{-1}[w(\xi)]\in C_{q_x}$. Its decision by the seed for $h$ is exactly $w(\xi)\in h(\vec C)(r)$. For each $\gamma<a$ use (2) to choose $h_\gamma$ giving negative decisions for $\xi<\gamma$. Take the full fine $r$-complete extension $U_\gamma$ of that seed supplied by [prediction §5](../normality/prediction.md) at the supercompact endpoints. With a normal measure $M$ on $a$ put
$$
       U=\{A\subseteq I:\{\gamma:A\in U_\gamma\}\in M\}.
$$
Then $U$ is fine and $r$-complete and contains $E$, but no $A_\xi$ belongs to $U$. On $E$ the least index in $x$ for which $x\in A_\xi$ exists by the defining coding property and nonemptiness of $C_{q_x}$. Taking the minimum of $x$ off $E$ completes this to a selector in $X$. Its fiber at $\xi$ intersected with $E$ is included in $A_\xi$, so it has no constant fiber in $U$. Each component measure did handle that same selector. This does not preclude a more selective choice of maps or a different average.

## 4. Unconditional agreement covering every small subset

The same construction can align **$r$ many** tests at a given point, cofinally under inclusion. Use the supercompact endpoints of [the trace lemma](../selector-lists/reflection.md), so $r$ is supercompact up to $a$. Refine the priority rule of §1 by giving preference, wherever $q$ is supercompact up to $r$, to counterexamples belonging to every normal fine $q$-complete measure on $\mathcal P_q(r)$. If reflection fails at such a pair, a counterexample of this kind exists by [reflection §1](../selector-lists/reflection.md). Decode the predicted candidate first when it meets this stronger requirement, otherwise use any such counterexample. Keep the full default when reflection holds. This is still a rule computed correctly in the two ranks. At $(r,a)$ under failure its outputs are exactly the counterexamples with the additional measure property. Calculation (2) is unchanged. Indeed deleting $\mathcal P_r(\beta)$ preserves membership in every normal fine measure by fineness at $\beta$.

The set $E'$ of $x\in E$ for which $q_x$ is supercompact up to $r$ belongs to each old seed. The assertion on $x$ is absolute by $V_a$ agreement, and on $S$ the needed assertion is precisely supercompactness of $r$ up to $a$, correct in $Y$.

**Proposition.** Fix this refined sequence. For every $x\in E'$, writing $q=q_x$, there is a map $h$ at the fixed critical point $r$ such that
$$
          \{y\in C_q:e_x\,''y\in h(\vec C)(r)\}
$$
is cofinal under inclusion in $\mathcal P_q(r)$.

Indeed $C_q$ is cofinal by fineness and completeness, or by its full default. Enumerate $\mathcal P_q(r)$ as $\langle t_i:i<r\rangle$. Recursively choose $\alpha_i\in r$ outside the union of the previously chosen $y_j$, possible by regularity, then take $y_i\in C_q$ containing $t_i\cup\{\alpha_i\}$. Put $z_i=e_x\,''y_i$ and $D^+=\{z_i:i<r\}$. This family reflects nowhere. At any tested $z$ of order type $r$, for each $i$ with $z_i\subseteq z$ assign the singleton $\{e_x(\alpha_i)\}$ a value in $z\setminus z_i$. These assignments have distinct arguments and forbid every $z_i$ contained in $z$ from being closed. Fill unused inputs arbitrarily in $z$. Now apply (2) if $W(r,a)$ fails. If it holds, any map works because the upper set is full. This proves the proposition without assuming either outcome.

One may also prescribe that the agreeing members meet any preassigned list of $r$ finitary closure tests on $r$. In the recursion choose $y_i$ closed under the $i$th test in addition to the requirements above. This holds on a measure-one set by normality, or directly in the full default. Since the constructed positive family has an explicit local test excluding it, the procedure is short of *all* closure tests at once. In particular it does not prove the desired inclusion.

The map can be common to **any at most $r$ prescribed points** of $E'$ with up to $r$ specified tests per point. Combine all triples of a point, a small set to cover there and a test there in one enumeration of length $r$. Choose the new marker in the current point outside the union of the earlier image sets, then take its preimage under that point's enumeration in the construction above. There are still fewer than $r$ earlier sets at each stage. Distinctness of the image markers is exactly what the nonreflection argument requires.
