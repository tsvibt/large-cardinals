> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/delayed-deletion-large-cardinal-bound.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A large-cardinal lower bound for delayed deletion

Research draft · December 24, 2026

**Claim under review.** The original delayed-deletion principle DD implies uniform arithmetic $\Sigma_1$ reflection for ZFC with a separate finite-arity stationary partition axiom for each $n\ge2$. The proposed proof works over PA. It is an adaptation of Boyang Hu's finite-trial proof. The main change is a comprehension argument which avoids putting a transported transformation in a record. Sections 3–5 give the details of that change. Neither this adaptation nor its formalization in PA has been independently verified.

## 1. Statement

A mask keeps selected items of a list, in order. Close up the list before applying another mask. All masks have width $s$, and shorter lists use the corresponding prefix. Test on the list $0,\ldots,s-1$. For each ordered pair $A,B$ on the board there must be an answer $C$ on the board such that

- $A$ then $B$ and $C$ then $A$ produce the same list.
- $C$ starts deleting at the first item kept by $A$ and lost to $B$. If there is no such item, $C$ keeps everything.

DD says that for each $k$ there is such a finite board with a mask starting in 0 which still leaves a nonempty list after $k$ passes. Starting with just that mask and adding answers from the board gives the equivalent generation formulation.

For $n\ge2$, write $P_n(\kappa)$ for the assertion that $\kappa$ is regular uncountable and each two-coloring of its increasing $n$-tuples is constant on the $n$-tuples of some stationary subset of $\kappa$. A stationary set meets every closed unbounded set. At arity two this is the stationary partition formulation of ineffability. This is the stationary Ramsey property of order $n$ in [Friedman’s terminology](https://u.osu.edu/friedman.8/files/2014/01/MITLogicSem110309-19etq2c.pdf), with regular uncountability explicit. Indexing higher ineffability varies, so the displayed arity is the convention throughout.

Let $T$ be ZFC plus, for each $n\ge2$, the axiom that there are arbitrarily large $\kappa$ satisfying $P_n$. The argument gives the stronger version in which, for every pure formula defining a closed unbounded class of ordinals with parameters, that class contains such a $\kappa$. This is a recursive **scheme**, with a separate assertion for each arity and formula. We do not assert one cardinal works for all internal finite arities.

The proposed bound is

$$
\mathrm{PA}\vdash
\mathrm{DD}\ \longrightarrow\ \mathrm{RFN}^{\mathrm{arith}}_{\Sigma_1}(T).
$$

This says that every $T$-proof of a numerical existential sentence with a bounded test yields a true sentence. In particular DD implies $\mathrm{Con}(T)$. Section 9 gives a second consequence. The least successful width eventually dominates every computable function provably total in $T$. The earlier upper bound $\mathrm{LT}\Rightarrow\mathrm{DD}$ uses only the action of classical Laver rows. No new upper bound is claimed here.

### Proof dependencies

[Hu, *Classical Laver tables and the Wholeness Axiom*, version 1](https://hexagonmath.org/pdf/2612.03816v1) is the main reference. Section and equation numbers prefixed with H below refer to that paper. This note gives a proof by modifying its argument. It does not invoke Hu's equivalence for the lower bound, which would run in the wrong direction.

| Part of Hu's proof | Use here |
|---|---|
| H§3, row identities | Keep H(3.2)–(3.3) with arbitrary witnesses. Drop H(3.4). |
| H§§10–12, production of trials | Use a longer starter orbit instead of a bound at one period threshold. |
| H§§5–6, columns, commands, label enumeration | Same definitions on the mask monoid. Only individual transports are needed. |
| H§7, recording a formula evaluated at an image | Replace with the two-input comprehension construction below. |
| H§8, names, truth and shift | Keep pairings. Use the new records and simpler readiness condition. |
| H§9, interpretation of sets | Use through H(9.2). Stop before collecting an embedding graph. |
| Final step | Use the constructible universe and an external large-set test at the critical point. |

The endpoint is related to [Corazza's basic theory of elementary embeddings](https://www.sciencedirect.com/science/article/pii/S0168007205000953). [Taranovsky, §3](https://taranovsky.github.io/BTEE.html) relates this strength to the finite subtle-cardinal scheme. The proof below derives the partition assertions directly. It needs neither a conservativity theorem nor a satisfaction predicate for arbitrary formulas in a language containing the embedding.

## 2. The actions and the supply of trials

Use lowercase functions to enumerate 1s, with the missing-value marker $s$, fixed by every action. Write $JK$ for composition with $K$ acting first, $d(J)$ for the first position moved, and $\operatorname{Fix}(J,u)$ for fixing all positions strictly below $u$. The identity has $d=s$. Each action is strictly increasing up to saturation. The board rule is precisely

$$
\forall J,K\;\exists D\qquad DJ=JK,\qquad d(D)=Jd(K).
\qquad (1)
$$

Call $D$ a transport of $K$ by $J$. In particular $\operatorname{Fix}(K,u)$ implies $\operatorname{Fix}(D,Ju)$. We can close the board under composition and identity. Transporting a product on the right uses the product of the answers, since $d(KL)=\min(d(K),d(L))$. Transport by a product on the left uses two successive transports. There are at most $2^s$ actions. No chosen binary operation on them is needed.

A column $S$ of height $H\ge6$ is a strictly increasing tuple of $H+1$ positions below $s$. An edge $S\to T$ requires $S_H<T_0$ and for each $1\le r\le H$ a witness $Q$ with

$$
\operatorname{Fix}(Q,S_0),\qquad QS_i=T_i\ (i<r),\qquad QT_{r-1}\le T_r.
$$

Whenever the last images are visible, applying $J$ transports the edge using (1) on each witness. Edges compose. For the same index $r$ take $Q$ for $S\to T$ and $D$ for $T\to V$. A transport of $Q$ by $D$ works, since $D$ fixes $S$, and $DQ T_{r-1}\le DT_r<DV_{r-1}\le V_r$.

Use the initial orbit column $B$ of the starter. A column is available if $B\to T$. For the remaining construction use actions in the monoid $M$ fixing $B$ pointwise. It is closed under answers by (1). Edges between available columns have witnesses in $M$.

A positive cell consists of coordinates $B_H<p_c<a_c=A^c_0<\cdots<A^c_5<t$ at time $t$. A cell lies strictly below $c$ if its last coordinate is below $p_c$, with the bottom cell below every positive one. At a column $T$ with $T_0=t$, eligibility of $c$ requires a $Q\in M$ fixing positions below $a_c$, with $QA^c_i=T_i$ through index 5 and $QT_5\le T_6$. Eligibility transfers along edges. The bottom cell is always eligible.

A trial needs a chain of available columns, a single $P\in M$ taking each column to the next, and two eligible cells $c<d$ at the first column with $\operatorname{Fix}(P,p_c)$ and $Pc=d$. As in H§5, we want arbitrarily long trials of arbitrarily large height.

### Producing a trial directly from DD

Fix a desired length $\ell\ge1$ and $H\ge\max(6,\ell)$. Let $\alpha_i=K^i(0)$ on a sufficiently long surviving starter orbit. Put $B=(\alpha_0,\ldots,\alpha_H)$. Put $R_0=K$ and take $R_{j+1}$ to be any transport of $R_j$ by $K$. By $R_{j+1}K=KR_j$ and the first-move rule we have $R_j$ fixing all positions below $\alpha_j$ and shifting $\alpha_i$ to $\alpha_{i+1}$ for $i\ge j$ on the available orbit. Use the synchronization calculation of H§12 with

$$
u_0=H+1,\qquad u_j=\sum_{a<j}u_a-1\quad(1\le j\le H),\qquad
\Delta=\sum_{j=0}^H u_j.
$$

Take an orbit through index $H+(\ell+4)\Delta$. Put $L=R_0^{u_0}\cdots R_H^{u_H}$, with higher indices acting first. On $B_i$ the displacement in orbit indices is $\sum_{a\le i}u_a$. For position $r$ the product stopping just before factor $r$ maps the first $r$ entries to those of $LB$ and maps $(LB)_{r-1}$ to $(LB)_r$ by the recurrence. Thus $B\to LB$. Transport repeatedly by $L$ to obtain $C_i=L^iB$ with consecutive edges through $i=\ell+3$. The extra orbit margin covers the calculations on the last column.

Take $P$ to be any transport of $L$ by $L$. Then $PL=LL$, $d(P)=(C_1)_0$, and $PC_i=C_{i+1}$ for $i\ge1$. In particular $P\in M$. Let $c$ consist of the first seven entries of $C_1$, with the first as $p_c$, and $d=Pc$ of those of $C_2$. These satisfy the desired order and fixing conditions.

For eligibility first use, before restricting to $M$,

$$
Q=R_1^{u_0-1}R_2^{u_1}\cdots R_6^{u_5}.
$$

It fixes positions below $B_1$, takes $B_{i+1}$ to $(C_1)_i$ for $0\le i\le5$, and $Q(C_1)_5\le(C_1)_6$. Indeed if $e=\sum_{i\le5}u_i$, the last two indices being compared are $4+2e$ and $5+2e$. Transport $Q$ by $L$ to witness eligibility of $c$ at $C_2$. This witness is in $M$ since it fixes below $(C_1)_1$. Transport once more by $P$ for $d$ at $C_3$. Both are eligible there. The chain from $C_3$ to $C_{\ell+3}$ is the trial. The construction of a chain of columns works for any length at a fixed $H\ge6$. The requirement $H\ge\ell$ applies to the retained trial, so extra initial edges discarded before the trial need no increase in height.

For reflection of a closed existential sentence the input parameter of Hu's failing trials can be fixed at zero. If desired, any specified bottom number $x$ is present after starting the chain $x+1$ edges later, increasing the initial length accordingly. There is no demand for a uniform level bound in terms of a Laver period.


## 3. What is used of the finite semantics

Here are the interfaces from H§§5–6, with the checks needed when row indices are replaced by actual functions. For the full enumeration and syntax recursion see H(5.2)–(6.5).

- A parameter at time $t$ has slots $(v,J)$ for $Jt\le v<s$. The slot acts by $J$ and then extends to time $v$. Consecutive slots compose by ordinary function composition. If $J$ fixes below $t$, its effect at $v$ is just extension. These are H(5.3).
- A test of rank $r$ sees the first $r+1$ entries of a column. It persists under simultaneous action on data and positions and under enlargement of the last entry. A command $[z;\Gamma]$ rejects the simultaneous truth of its premises for any fresh tuple $z$ after any action keeping its final bound visible. Its rank is one above the maximum premise rank. Write $KA$ for rejection of a single test with no fresh variable.
- Tests pass across edges. For rank $r>0$ use the $r$th edge witness, then enlarge the final coordinate. The same argument works when the old final coordinate was enlarged to any point before the next starting time. If temporary premises with fresh $z$ lead to contradiction within $m$ edges, one can assert the command rejecting them within $m+1$ edges. Indeed a counterexample at the far end pulls back by applying the composite edge witness followed by the counterexample action to the earlier chain. The earlier parameters agree by the slot laws. This is H Lemma 5.4. Extra data carried along must survive simultaneous action and forward truncation and be independent of $z$.
- Labels have two rank-zero bits $S_1,S_2$ and two rank-two readings $R^+,R^-$ on pairs of lower labels. Use the low qualifications $H_X=(KS_1(X),S_2(X))$ and full qualifications $G_X=(H_X,E_{\mathrm{cell}(X)})$, where $E$ is eligibility. Compare labels in the same cell by $X\preceq Y$ when in every slot and for all queries each reading of $X$ implies the corresponding reading of $Y$. The order on pairs is componentwise. Bottom labels are numbers with equality for this preorder.
- H§6.1 enumerates the possible labels by decreasing time and, at each time, increasing cell endpoint. Keep the slot and test laws, monotonicity in inputs, H(6.2), and the two exclusion conditions on readings for fully qualified arguments. H(6.2) requires that acting on a label by a map fixing below $a_c$ gives no additional readings over its plain extension, at the same time and on the same inputs. The enumeration is finite and uses the monoid only. If $J$ fixes the cell of $X$, then $JX\preceq X$ at the same later time, with extension understood. At a further slot $I$, use any transport of $J$ by $I$ in H(6.2). Its composite with $I$ is $IJ$ and it fixes below $Ia_c$. This proves H Lemma 6.1 without a coherent transport operation.
- Formulas of the auxiliary language of cells, numbers, labels and $R$ have two monotone signs $D_\varphi^\pm$ by H(6.3). With fully qualified parameters both signs together close within a bounded number of edges, as do both rejections together. The bound is uniform in the board. H Lemma 6.2 proves this by syntax induction and command compression.
- For a pair $u$ of low-qualified input labels, let $E$ be the two cell eligibility tests. Use the guarded signs $B^+=K[E,D_\varphi^+]$ and $B^-=[E,KD_\varphi^-]$ from H(6.4). They are complementary on low-qualified pairs. On fully qualified pairs each conflicts with the opposite formula sign. In particular, for some uniform $m$, $B^\sigma(u)$ and $KB^\sigma(w)$ close in $m$ edges if $u\preceq v\succeq w$ with all pairs low-qualified. This is the two-comparison case of H§6.3. In detail, rejection passes from a larger argument to a smaller one immediately. In the other direction, temporarily assert the sign at the larger argument, derive rejection of its opposite by compression, and pass that rejection to the smaller argument. The two rejections there conflict. Compress again to pass the original rejection upward.

All transports here are separate uses of (1). In particular labels have slots indexed by actual actions. The equality of two composites used for a slot is always equality of those actions, available on the whole board.

## 4. Ordinary comprehension without an embedding graph

We aim for the following statement in the eventual auxiliary structure, for every positive cell $c$ and auxiliary formula with arbitrary parameters:

$$
R(Z,x,y)\quad\longleftrightarrow\quad
x<c\ \land\ y<c\ \land\ \varphi(\vec p,x,y)
\qquad (2)
$$

with $Z$ in cell $c$. Here $x<c$ compares the cell of $x$ with $c$. There is no occurrence of the future external embedding applied to an input. This is the crucial change to H(6.1).

### The record

Choose $b$ larger than 6 and the ranks of both $KB^\sigma$. The source at column $O$ consists of $\lambda=(O_{\le b},\vec p,c)$, with cutoff $r(\lambda)=O_b$. Parameters and $c$ are fully qualified when the source is introduced. Include all images of such prefix data. Acting by $J$ acts on the displayed data directly. There is no row index stored in $\lambda$.

At $v>O_b$ form a proposed record $Z(\lambda,v)$ with slot $(w,J)$ equal to $Z(J\lambda,w)$. Outside the lower cells the readings are constantly false and true respectively. On inputs $u=(x,y)$ in the lower cells, at the query $(v,t_1,t_2)$, the reading of sign $\sigma$ holds if some $W\in M$ satisfies

$$
\operatorname{Fix}(W,a_c),\qquad WO_0=v,\qquad WO_1=t_1,\qquad WO_b<t_2,
\qquad (3)
$$

and the following command on $WO_{\le b}$ with terminal bound $t_2$ succeeds. After every action $J$ with $Jt_2<s$, forbid low-qualified pairs $v_1,v_2$ at $Jv$ with

$$
Ju\preceq v_1\succeq v_2,\qquad KB^\sigma(JW\vec p,v_2)\text{ on }JWO_{\le b}.
\qquad (4)
$$

Only the two fresh pairs need the qualification tests in this command. A common enlarged bound is allowed as in H(7.1). The output is a rank-two test on the query, regardless of $b$.

**Slot checks.** For covariance by $L$ take any $I$ with $IL=LW$ and $d(I)=Ld(W)$. It fixes below $La_c$ and witnesses (3) for $L\lambda$. The command passes by composition and the inputs are simply $Lu$. Monotonicity follows from the first comparison. For H(6.2), a witness $W$ for $L\lambda$ with $\operatorname{Fix}(L,a_c)$ yields $WL$ for $\lambda$ on unchanged inputs. The source column and parameters in the command agree exactly. The same calculation works at any time after both cutoffs. If $L$ fixes below $v$, then $L\lambda=\lambda$ as data because $O_b<v$ and the old parameters have slots at $O_0$. This gives equality in every future slot as well. There is no place where two masks independently transported around a square have to be equal.

### Bits and admission

Use the storage method of H§7.2. With fresh lower inputs qualified only by $H$, write

$$
L_0=[x,y<c; R^+,R^-],\qquad
D_1=K L_0,\qquad D_2=[x,y<c;KR^+,KR^-].
$$

Set $S_i(Z(\lambda,v))$ if some $W$ fixing below $a_c$ has $O_b<WA^c_0$, $WA^c_5<v$, and $D_i$ on the prefix $WA^c$ for the record with the same source at the earlier time $WA^c_0$. Only readings of this record are used in $D_i$.

For clarity, the following details check compatibility with the changed source.

1. Each reading appears under two rejections in $D_i$. Thus for $L$ fixing below $a_c$, truth of $D_i$ for $L\lambda$ implies truth for $\lambda$ at a common admissible prefix. After an additional action $J$ the same implication uses a transport of $L$ by $J$ fixing below $Ja_c$. Lower input ranges are unchanged. The slot checks for (3)–(4) suffice.
2. The stored bits extend and are covariant, using a transport of their witness. Fixed slots agree because the source data already agree. If $E_c(T)$ and $O_b<T_0$, then $D_i$ at $T$ stores $S_i$ after one edge, using the eligibility witness $Q$.
3. Conversely a stored $S_i$ at $T_0$ prevents $KD_i$ there. For the storage witness $W$ we have $QWA^c_5<QT_0\le QT_5\le T_6$. Transport the stored test by $Q$ and change the source from $Q\lambda$ to $\lambda$ by step 1. A transport $I$ of $W$ by $Q$ fixes below $Qa_c=T_0$ and sends $T_j$ to $QWA^c_j$ through $j=5$. Thus $I$ acts on the source by plain extension and witnesses failure of $KD_i$.
4. On fully qualified inputs, two readings give $D_1$ by carrying those inputs to every action. A successor would store $S_1$, contrary to the record's low qualification. Two rejected readings give $KD_2$, contrary to $S_2$ by step 3. This verifies the two exclusion conditions. Descending on time, future slots are legal labels, and their compositions agree since the sources compose. This is the finite enumeration argument of H Proposition 7.3.
5. Once $E_c,L_0,D_2$ hold, full qualification follows after at most two more edges. Store $S_2$ and derive $KD_1$ by compression of the conflict with $L_0$. By step 3 that precludes $S_1$, and another compression gives $KS_1$.

In step 4 both rejections concern the same inputs. For queries outside the lower cells the two constant signs already satisfy the exclusions. No test in this construction consults its own bits to define them.


## 5. The comparison that replaces H Proposition 7.4

Retain an edge $O\to T$ and the source parameters, extended to $T$. Use full columns of height at least $b+1$, and high enough for the compression inferences. Let $u$ be a low-qualified pair at $T$ in the required lower cells. Write $B^\sigma$ for the guarded sign with the extended parameters and $R^\sigma$ for the reading. We prove two uniform closures.

**First closure.** $B^\sigma$ and $KR^\sigma$ close after $m+1$ edges. Take

$$
T=T^0\to\cdots\to T^m\to F.
$$

Choose the position-two witness $W$ of the composite edge $O\to F$. It fixes below $O_0$ and has

$$
WO_0=F_0,\qquad WO_1=F_1,\qquad WT^m_H<WF_0\le WF_1\le F_2.
$$

So (3) holds at $F$, including $WO_b<F_2$. If the command failed, take the counterexample action $J$ with $JF_2<s$. Its pairs and rejection at $JWO$ pass across the edge to $JWT$. The whole segment through $JWT^m$ exists. At $JWT$ we have the transported guarded sign on $JWu$ and the original parameters transported by $JW$. The parameters based at $O$ were merely extended by $W$.

To check the first comparison, $W$ fixes the cells of $u$, since both lie below $c$ at $O$. Hence $Wu\preceq u$ at $WT_0$, by H Lemma 6.1 with extension understood. The query starts at $F_0=WO_0\le WT_0$. Acting by $J$ and extending its first comparison gives

$$
JWu\preceq Ju\preceq v_1\succeq v_2
$$

at $JWT_0$. The leftmost and two fresh pairs are low-qualified. Absorb the middle comparison by transitivity. The $m$ remaining edges contradict §3. Thus the command succeeds at $F$, contradicting the rejection carried from $T$.

**Second closure.** $R^\sigma$ and $KB^\sigma$ conflict immediately. Let $W$ be a witness for the reading at $T$. Take a position-$(b+1)$ witness $Q$ of $O\to T$. It is an allowed action for testing (4) since $QT_2\le QT_b\le T_{b+1}<s$. Choose transports

$$
IQ=QW,\qquad DQ=QQ,\qquad d(I)=Qd(W),\qquad d(D)=Qd(Q).
$$

For all $i\le b$ we have $IT_i=QWO_i$. At $i=0,1$ these values also equal $QT_i=DT_i$, by (3) and $QO_i=T_i$. Further, $D$ fixes below $T_0$, since $Q$ fixes below $O_0$. Hence the low qualifications at the first two positions transport by $Q,D,I$ to the **same** first two positions, for the pairs $Qu$, the plain extension $\bar u$, and $Iu$ respectively. The actions $Q$ and $I$ fix the cells of $u$, the latter because $d(I)\ge Qa_c=a_c$. We obtain

$$
Qu\preceq\bar u\succeq Iu.
$$

Act on the hypothesized rejection at $T$ by $I$. The prefix is $QWO_{\le b}$, the input is $Iu$, and the parameters there are $QW\vec p$ since $Q$ merely extends the parameters from $O$ to $T$ and $IQ=QW$. Taking $J=Q$, $v_1=\bar u$, $v_2=Iu$ now violates (4).

**Consequences.** As in the last part of H Proposition 7.4, compress the first closure to obtain $KR^\sigma\Rightarrow KB^\sigma$ after a uniform delay. The second gives $R^\sigma\Rightarrow KKB^\sigma$. Thus two rejected readings close by guarded complementarity. Two positive readings of opposite signs also close, by branching on the two guarded signs and using rejection of the opposite sign. The word “close” here allows a bounded number of edges. Bound the costs by the sums of the two comparison costs, the corresponding guarded complementarity costs, and one edge per compression. All these numbers are obtained by ordinary arithmetic recursion on the formula.

Abstract the two fresh low-qualified arguments to get $L_0,D_2$ and use the bit argument to qualify the record. The hypotheses carried through compression are the earlier edge, the source data, and a sufficiently long continuation. Applying an action preserves them by (1), and moving the starting column forward composes the earlier edge. No retained data depend on the two fresh variables. Finally on fully qualified arguments a reading conflicts with the opposite formula sign, since that sign yields rejection of the corresponding guarded sign by compression.

This is the key simplification. A single comparison through the unaltered extension handles both arguments. There is no comparison of the action of two different lifts of the trial shift on a newly supplied label.

## 6. From arbitrary trials to adjacent models of ZF

We spell out how to use the rest of Hu's proof so the scope of the adaptation is explicit.

**Names and pairings.** Use H§8.1 with trials of arbitrary length from §2. The numerical counterexample condition H(8.1) may be omitted. For a fixed alleged false existential sentence one can also keep the condition that there is no bounded witness below the level, since that holds at every level under the allegation. Use zero as the irrelevant input. A condition is a finite set of named data and tests realized on arbitrarily long trials. Keep the pairing requirement $PX=X'$ at the next column, extending the right-hand side. Replace the record requirement by an earlier source $O$ with $O\to U$ for the current column $U$, the extended parameters and the value $Z(\lambda,U_0)$.

Start with the trial cells $c,d$ paired, the bottom cell, zero and a bottom name for the input. These requirements persist on deleting an initial part of a trial, keeping a positive length. Under action by $J$ take **one** transport $P'$ satisfying $P'J=JP$ for the shift of the entire trial. It preserves all old pairings and the chain. The transformed records need no reference to this choice. Thus the compression and open-extension argument of H§8.1 applies.

For a command either add it or add fresh names realizing its premises. If the witness extension fails at some length, compression forces the command after a bounded initial segment of any sufficiently long realization. For a pairing take the actual shift image and advance one edge. For a record request use the current column as $O$ and discard the bounded initial segment from §5. The only readiness requirements for the record are the parameters and a positive target cell. In particular no paired argument or comparison with its cell is needed. Least-code search for open extensions gives the same arithmetic selection procedure as H§8.1. Every finite list of selected facts has arbitrarily long common realizations.

**Truth and the external shift.** H(8.2), the sign recursion and the interchangeability quotient of H§8.2 give the auxiliary structure $\mathcal H$ with arithmetic satisfaction. Pairing induces an elementary map $h$ on it. To see elementarity, compare a selected sign moved by $P$ with the sign on the paired tuple extended to the next column. The parameters there are identical. The two signs cannot disagree. This argument applies to the equivalence defining the quotient as well. The trial cells yield $hc=d>c$. Every cell below $c$ is fixed, and so is every label there by H Lemma 6.1 and monotonicity of signs in a common realization. For (2), put a record and any later arguments in a common realization. Section 5 excludes disagreement with the selected formula sign. This proves comprehension even for arguments named after the record.

H Lemma 8.2 applies unchanged. Number availability uses the least endpoint of a chain of shorter columns from the truncated base. Its transfer in H Lemma 5.2 uses (1) separately for each witness. This gives induction on bottom numbers with auxiliary parameters, and agreement of bounded arithmetic predicates with their actual numerical tests in common finite realizations.

**Adjacent segments.** Put $c_i=h^ic$ and $B_i=\{x:\mathrm{cell}(x)<c_i\}$ in $\mathcal H$, now using $B_i$ for label segments rather than column entries. Define $x\mathrel{\epsilon}X$ by $R(X,0,x)$, adding numerical membership between bottom labels. The segments are transitive for $\epsilon$. By (2) each entire segment is the row of an object in the next one. Both $h$ and inclusion are elementary from $B_i$ to $B_{i+1}$ in the language of equality, $\epsilon$ and $R$. For inclusion at the first level use that $h$ fixes $B_0$ pointwise. For later levels transfer the universally closed agreement between the two relativizations for each formula by $h^i$.

For every $s\in B_i$, every externally parameterized auxiliary definition on the row of $s$, or on its square, has a code in $B_i$. For $i=0$ apply $h$ to the desired existence statement. Since $s$ is fixed, (2) in cell $c_0$ supplies the code for the transformed parameters in $B_1$ and existence reflects back. Universally close over parameters and transfer to the other levels. This replaces the last use of H(6.1) in H Lemma 9.1.

Now apply H§§9.1–9.2. Internally well-founded representatives modulo coded bisimulation give $N_i$ with elementary inclusion and elementary $h:N_i\to N_{i+1}$. The availability of definable binary relations on a row's square is what justifies the bisimulation quotient. The old segment is transitive and is the membership extension of a set $Y_i$ of $N_{i+1}$. Separation there bounds the image of a definable function on an old set by $Y_i$ since unique values on old inputs are old. Every new subset of an old set already has an old representative by the parameterized row property above. These give replacement and power set by elementary inclusion. The remaining ZF axioms and identification of the bottom numbers with $\omega$ are as in H Lemma 9.2 and the last paragraph of H§9.3.

In particular, by H(9.2), in the next segment

$$
Y_i=V_{\kappa_i},\qquad \kappa_i=Y_i\cap\mathrm{Ord},
\qquad h\kappa_i=\kappa_{i+1}>\kappa_i.
$$

The membership extension of $Y_i$ remains exactly the old segment under further inclusions. We only need the first few levels. The map fixes $N_0$ pointwise. We stop here, before Hu's construction of an internal graph on a rank.


## 7. Getting stationary homogeneous sets without collecting a graph

Write $L_i$ for the constructible universe computed in $N_i$. These are interpretations in the arithmetic satisfaction predicates of §6. All uses of rank, ordinals and transitivity below are internal to the indicated interpretations. No external well-foundedness is assumed.

The usual constructibility interpretation of ZFC in ZF gives ZFC in each $L_i$. Both inclusion and the shift restrict to elementary maps $L_i\to L_{i+1}$, since constructibility is given by a fixed pure formula and we can relativize before applying either map. Inclusions are transitive. Put

$$
\kappa=\kappa_0,\qquad j=h\!\upharpoonright L_1:L_1\longrightarrow L_2.
$$

Thus $j(\kappa)=\kappa_1>\kappa$. Every ordinal below $\kappa$ is fixed, as is every element of $L_1$ of rank below $\kappa$. This follows from $Y_0=V_\kappa$ and the pointwise fixing of $N_0$. Also $\omega<\kappa$.

**The crucial return of small sets.** Every element of $L_2$ of rank below $\kappa_1$ belongs to $L_1$. It belongs to $N_1$ by $Y_1=V_{\kappa_1}$ in $N_2$. Since it is constructible in $N_2$, elementary inclusion makes it constructible in $N_1$. In particular this applies to relations on finite tuples from $\kappa$ with values in $2$. Their ranks are bounded by $\kappa+\omega+\omega$, which is below $\kappa_1$ since that ordinal bound itself is computed in $N_1$. Finite tuples from ordinals strictly below $\kappa$ individually have rank below $\kappa$, by their bounded finite range and the corresponding closure at the lower level.

In $L_1$, $\kappa$ is regular uncountable. Otherwise take a cofinal map $q:\mu\to\kappa$ with $\mu<\kappa$, allowing a surjection if $\kappa$ is not a cardinal. In $L_2$, $j(q)$ has domain $\mu$ and the same values, since $j$ fixes both inputs and outputs. Its range is bounded by $\kappa$, contradicting elementarity.

For $A\subseteq\kappa$ in $L_1$, use the external test

$$
A\text{ is large}\quad\Longleftrightarrow\quad \kappa\in j(A).
$$

Finite intersections of large sets are large. Every club $C$ in $\kappa$ is large because $j(C)$ is closed in $\kappa_1$ and $j(C)\cap\kappa=C$ is unbounded in $\kappa$. Unboundedness here is absolute under the transitive inclusion. A large set must be stationary in $L_1$, since it intersects every such club. This reasoning does not require the collection of large sets to be a member of $L_1$ or $L_2$.

**Induction on arity.** For each $n\ge1$ in the surrounding arithmetic, every coloring $f:[\kappa]^n\to 2$ in $L_1$ has a large homogeneous set there. We use increasing tuples and the numeral for $n$.

For $n=1$ take the color of the singleton $\kappa$ under $j(f)$. The fiber of that color under $f$ is large, identifying singleton tuples with their entries.

Suppose the result holds at $n$. Given $f$ of arity $n+1$, form in $L_2$

$$
g(t)=j(f)(t^\frown\langle\kappa\rangle),\qquad t\in[\kappa]^n.
$$

The return of small sets puts $g$ in $L_1$. The two structures have the same domain of tuples here by elementary inclusion and transitivity. Take a large $H$ homogeneous for $g$ with color $i$. Define **in $L_1$**

$$
B=\{\beta\in H:\ \forall t\in[H\cap\beta]^n\
 f(t^\frown\langle\beta\rangle)=i\}.
$$

Then $B$ is homogeneous for $f$ by considering the last entry of a tuple from $B$. Moreover $\kappa\in j(H)$ and $j(H)\cap\kappa=H$. Consequently the condition for $\kappa\in j(B)$ is precisely that $g$ be constantly $i$ on $[H]^n$. This holds. Thus $B$ is large and the induction is complete.

The general external ultrafilter argument is also described in [Taranovsky, §3](https://taranovsky.github.io/BTEE.html). Here the rank comparison justifies its use with two different structures. This is the step where the lower bound gains a full finite-arity scheme. Only a single section of the lifted coloring has to return to the smaller model at each step.

**Reflection down one level.** For any ordinal $\alpha$ in $L_0$, we have $\alpha<\kappa$. The model $L_1$ therefore has a witness above $\alpha$ for $P_n$, namely $\kappa$. Elementary inclusion reflects existence to $L_0$.

More generally, suppose a formula with parameters from $L_0$ defines a closed unbounded class of ordinals there. In $L_1$ the same formula defines a closed unbounded class. Below $\kappa$ it agrees with the class in $L_0$ by elementary inclusion, so it is unbounded below $\kappa$. Closure puts $\kappa$ in the class. Reflect existence of a member satisfying $P_n$ to $L_0$. This proves every instance of the stronger scheme of §1.

## 8. Why the conclusion is arithmetic soundness

The preceding constructions are intended uniformly on codes in PA, following the internal syntax convention of H§§8–9. Three details matter.

1. The interpreted structures have arithmetic satisfaction predicates obtained by substitution, relativization and quotient from the selected signs. Induction on a formula code gives the truth equations. The passage to $L$ uses the usual syntactic proof transformation for the constructibility interpretation. In particular the ZF proof that each instance of separation or replacement holds in $L$ is produced uniformly from the instance, using reflection for the finite list of its subformulas. This uses the ZF axiom codes already verified in §6.
2. The induction in §7 is **PA induction** on the formula about those satisfaction predicates, the arity numeral and the map on representative codes. The numeral denotes the same natural number at all levels. This verifies every axiom code needed by an arbitrary supplied proof, including a proof whose arity indices are not externally standard. It does not give induction in $L_1$ for formulas containing $j$. In particular the proof does not assert a single internal universal quantifier over all arities in the conclusion.
3. Induction on the lines of a supplied $T$-proof proves satisfaction of its conclusion in $L_0$. Suppose the conclusion translates a closed arithmetic sentence $\exists\vec y\,\theta(\vec a,\vec y)$ with bounded matrix. The natural numbers and arithmetic of $L_0$ agree with those of $N_0$ by the constructibility interpretation. By §6 and H Lemma 8.2 these are the bottom numbers, with the bounded matrix evaluated by its test $B_\theta$. Take names for the witnesses, the zero and successor chains for the supplied numerals, and the positive bounded test, including any necessary representative equalities. By collection of stages there is a single common finite realization. In it the numerals have their actual values, and the witness names give actual numbers passing the bounded test. Thus the existential sentence is true in the surrounding arithmetic.

The last step is essential. A model satisfying the arithmetic sentence could by itself yield only nonstandard witnesses. The simultaneous finite realization yields numerical witnesses for the original sentence. Taking the false sentence $0=1$ gives consistency as a special case.

## 9. A quantitative consequence for the least width

Assume DD and let $w(k)$ be the least successful width at $k$ passes. For every ordinary program $f$ whose totality is proved by $T$, the proposed argument gives

$$
\exists k_0\ \forall k\ge k_0\qquad w(k)>f(k).
$$

Here we use a feature of the proof beyond the bare soundness implication. The trial can carry an arbitrary numerical input, and every numerical witness it returns is less than the actual width.

Fix the program and proof. In $T$ prove that for every $x$ there are a number $y$ and a coded list of halting computations witnessing

$$
y=1+\max_{q\le x^2} f(q).
$$

Use a bounded arithmetic matrix with further existential witnesses as necessary. The list can be constructed by finite recursion from totality. Call the resulting matrix $\theta(x,y,\vec z)$.

Suppose there are arbitrarily large $k$ with $s=w(k)\le f(k)$. For such $k$ set $x=\lceil\sqrt{k}\rceil$. No witnesses for this matrix can all be below $s$, since $y>f(k)$. For any specified trial length $\ell$ and height $H\ge\max(6,\ell)$ choose such a $k$ so large that

$$
H+(x+\ell+5)\Delta(H)\le k.
$$

This is possible since $\Delta(H)$ is now fixed. Use §2 with $x+1$ extra edges and discard them before starting the trial. The truncated columns of the chain from the base supply a chain of $x$ short edges ending before the new first column, so the number $x$ is present. This produces arbitrarily long failing trials with the input named as in H(8.1). The witness of failure may vary with the trial. The input name persists under every simultaneous action and every move to a later column.

Run §§3–8 with this extra requirement on open conditions. The interpreted proof of totality for the displayed maximum applies to the reserved input name. The final common realization supplies witnesses below $s$ for its actual input, contradicting failure. This proves eventual domination. The square in the maximum absorbs the variable input cost in the trial construction. It makes the conclusion pointwise for all sufficiently large $k$, without any monotonicity assumption on $f$.

## 10. Scope and checks

The lower bound uses only the two board rules and arbitrarily long surviving starter orbits. The proof still interprets sets in the reverse direction. The statement of DD itself mentions only filtering finite lists.

The strength reached here overlaps the finite subtle-cardinal hierarchy. See the comparison with the stationary Ramsey property in [Taranovsky, Theorem 3.2](https://taranovsky.github.io/BTEE.html). This is a limitation relative to the aim of reaching a new part of the hierarchy. No lower bound at a measurable, strong or Woodin cardinal, no matching upper bound and no strict separation from LT follow from this argument.

The proof depends heavily on Hu's preprint. The most useful independent checks would be to audit the altered record comparison in §5, then the preservation of open requirements in §6 and the uniformity on proof codes in §8. The accompanying Python check tests the orbit-index calculations in §§2 and 9 only. All 320 parameter choices passed, with heights from 6 to 64. It cannot test the proof of reflection.

