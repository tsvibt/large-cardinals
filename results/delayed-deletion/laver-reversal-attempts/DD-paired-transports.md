> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/DD-paired-transports.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Delayed deletion, fresh cells and the graph of a shift

Research note · 25 December 2026

**Status.** The implication $\mathrm{DD}\Rightarrow\mathrm{LT}$ remains open in this investigation. Sections 1–3 give an unconditional result about arbitrarily long DD boards. Sections 4–8 give a proposed reduction of the reversal to a finite compatibility condition, by modifying Boyang Hu's proof. The adaptation has not been independently checked or formalized.

The central problem is whether an old record can answer questions about the image of an argument supplied much later. The graphs of possible shifts can disagree on an arbitrary number of newly available cells even when all the inherited data agree. Exact filtering rules out the nonempty-subset competitors in an exponential family. Preserving one product factorization already achieves this using bare DD. There is also a way to postpone the choice of a transport in a graph reading until after its last action. This permits a separate choice for each pair of presentations of a product.

Throughout, H refers to [Hu, *Classical Laver tables and the Wholeness Axiom*, v1](https://hexagonmath.org/pdf/2612.03816v1). The finite definitions in the second half use his notation. LT asserts unbounded first-row periods in the classical Laver tables.

## 1. Masks, answers and columns

A mask is an increasing enumeration of a subset of $[0,s)$, taking value $s$ thereafter and fixing $s$. Products are composition, right factor first. Write $\delta(A)$ for the first moved input, default $s$, and $\operatorname{Fix}(A,u)$ for $\delta(A)\ge u$. Use
$$
 {\cal C}(A,B)=\{D: DA=AB,\ \delta(D)=A\delta(B)\}.
$$
The set is taken within the board in use. DD gives a finite board with all these sets nonempty and a starter $h$ with $\delta(h)=0$, $h^k(0)<s$, for each $k$. Adjoin the identity and close under composition. To transport by a product use two successive transports. To transport a product take a product of answers, using $\delta(AB)=\min(\delta(A),\delta(B))$.

An answer is **exact** if
$$
 \operatorname{ran}D\cap\operatorname{ran}A=\operatorname{ran}(AB),
 \tag{1}
$$
with the marker omitted. Equivalently, for every $i$ with $Di<s$,
$$
 Di\in\operatorname{ran}A\quad\Longleftrightarrow\quad i\in\operatorname{ran}A.
 \tag{2}
$$
Indeed equality with $ABj=DAj$ forces $i=Aj$. The converse uses the commuting equation. Exact answers also extend to products on either side. For a left product $AB$, transport first by $B$, getting $D$, then by $A$, getting $E$. If $Ei$ is visible in the range of $AB$, first write $i=Aj$ by (2), then $Ei=ADj$ puts $Dj$ in the range of $B$, so $j$ is there too. For a right product apply (2) twice.

Use the columns of H§5. A column is an increasing $(H+1)$-tuple of visible positions, $H\ge6$. An edge $U\to V$ requires $U_H<V_0$ and for each $1\le a\le H$ a witness $Q$ fixing below $U_0$ with
$$
 QU_i=V_i\ (i<a),\qquad QV_{a-1}\le V_a.
$$
Simultaneous action preserves edges whenever the last images are visible, by transporting the individual witnesses. To compose edges $U\to V\to F$, take the witnesses $Q,D$ of index $a$ and transport $Q$ by $D$. Here $D$ fixes $U$ and $DQ V_{a-1}\le DV_a<DF_{a-1}\le F_a$.

The base is the orbit column $C_0=(h^i0)_{0\le i\le H}$. Columns reached from the base are available. Write $\mathcal M$ for the submonoid fixing this base pointwise. It is closed under transports. A positive cell is a tuple $(p,A_0,\ldots,A_5)$ strictly increasing above the base and below the current time, with $a_c=A_0$. It is eligible at $V$ if there is a witness fixing below $a_c$, taking $A_i$ to $V_i$ for $0\le i\le5$ and $V_5$ to at most $V_6$. Eligibility persists along edges and under simultaneous action. Write $c<d$ when the last coordinate of $c$ is below $p_d$, adding a least bottom cell.

### A useful sequence in every sufficiently long board

For arbitrary $H$ and arbitrarily many columns we may arrange
$$
 C_0\to C_1\to C_2\to\cdots,\qquad
 S C_j=C_{j+1}\ (j\ge1),\qquad
 \delta(S)=(C_1)_0,\qquad S\in\mathcal M.
 \tag{3}
$$
Here and below restrict indices to a finite initial segment with as much margin as the displayed calculations need. Write $E_j$ for the first seven entries of $C_j$, regarded as a cell. For $j\ge1$ it is eligible at $C_{j+1}$ and all later columns.

Here is a direct construction, adapting H§12. Put $\alpha_i=h^i0$, $R_0=h$, and $R_{j+1}\in{\cal C}(h,R_j)$. Then $R_j$ fixes below $\alpha_j$ and shifts $\alpha_i$ one place for $i\ge j$. Put
$$
 u_0=H+1,\quad u_j=\sum_{i<j}u_i-1\ (1\le j\le H),\quad
 L=R_0^{u_0}\cdots R_H^{u_H},\qquad C_j=L^j C_0 .
$$
For $C_0\to LC_0$ use the product ending immediately before the factor indexed $a$ for witness $a$. It adds $\sum_{i<a}u_i$ to the orbit index of $(LC_0)_{a-1}$, giving $(LC_0)_a$. Transport this edge by powers of $L$. An orbit through $H+(n+2)\sum_{i\le H}u_i$ suffices through column $n$. Take $S\in{\cal C}(L,L)$.

For $E_1$ transport $R_1^{u_0-1}R_2^{u_1}\cdots R_6^{u_5}$ by $L$. Before transport it fixes below $\alpha_1$, takes $\alpha_{i+1}$ to $(C_1)_i$ for $0\le i\le5$, and takes $(C_1)_5$ below $(C_1)_6$ by the recurrence. After transport it witnesses the required eligibility at $C_2$. Apply $S$ repeatedly.

## 2. Exponentially many answers on fresh eligible cells

**Theorem.** Fix $m\ge1$, a height and a desired length. In the composition closure of every sufficiently long DD board there is one pair $K,P_0\in\mathcal M$ with at least $2^m$ answers. All agree on the entire image of $K$. They give the same shift on an arbitrarily long common chain of columns. They are pairwise distinguishable by their images of the same list of $m$ eligible cells below the image of one source cell. At most one of these particular answers is exact. On a board with exact transports we can arrange that exactly one of the list is exact.

**Proof.** Choose the sequence (3). Take
$$
 B\in{\cal C}(S,S),\qquad D_0=B,\qquad D_{i+1}\in{\cal C}(B,D_i).
$$
Then $B$ shifts columns from $C_2$ onward and fixes below $(C_2)_0$. By induction $D_i$ fixes below $(C_{i+2})_0$ and shifts every column starting there. Set
$$
 K=B^m,\qquad P_0=S B^m,\qquad R\in{\cal C}(K,S).
$$
In particular $D_i K=K B$ for $0\le i\le m$ by pushing $D_i$ through $i$ copies of $B$.

For each subset $A\subseteq\{0,\ldots,m-1\}$ take, in increasing order of index from left to right,
$$
 G_A=\left(\prod_{i\in A}^{\nearrow}D_i\right)D_m^{m-|A|},
 \qquad P_A=R G_A .
$$
There are $m$ factors in $G_A$. Thus
$$
 P_AK=RK B^m=KP_0,\qquad
 \delta(P_A)=\delta(R)=(C_1)_0=K\delta(P_0).
 \tag{4}
$$
On every $C_j$ with $j\ge m+2$ the maps $P_A$ send $C_j$ to $C_{j+m+1}$, using $C_j=KC_{j-m}$. The source shift $P_0$ has the same stride from $C_2$ on.

For $2\le j\le m+1$ one has
$$
 G_A C_j=C_{j+|A\cap\{0,\ldots,j-2\}|}.
 \tag{5}
$$
The large indices act first and fix this column. Once a factor moves it every remaining factor does too. The $m$ counts recover $A$ by taking consecutive differences. The action of $R$ preserves the distinctions since it is strictly increasing through these positions. Visibility follows from $RK=KS$ on sufficiently late columns. The first coordinates alone distinguish the tuples $(P_A E_j)_{2\le j\le m+1}$.

All these cells are fresh in a literal sense. Their first coordinates lie in the gap from $(C_2)_0$ inclusive to $(C_{m+2})_0$ exclusive, which the range of $K$ misses. Take source bound $d^0=E_2$ and upper cell $c^0=E_{m+4}$. Then $P_0d^0=E_{m+3}<c^0$. After transport each fresh $E_j$ is below $K d^0=E_{m+2}$ and every $P_A E_j$ is below $K c^0$. Take the source column $O^0=C_{m+5}$ or later. The old and new bounds are eligible there and at the corresponding image column respectively. The fresh cells are eligible before any of the later queries. Their images are eligible at sufficiently late common columns by applying $P_A$ to a common preceding column. For the distinguished trial cells one can use $E_1,P_0E_1=E_2$ before transport.

Finally let $p=(C_{m+1})_0$. For nonempty $A$, (5) gives
$$
 G_A p=(C_{m+1+|A|})_0\in\operatorname{ran}K,
 \qquad p\notin\operatorname{ran}K.
$$
So $P_Ap$ is visible in $\operatorname{ran}K$ by $RK=KS$. This violates (2) for every nonempty $A$. If exact answers are available choose them at every transport. Then $D_m$ is an exact transport of $B$ by $K$ by successive composition, so $R D_m^m$ is exact by the right product rule. This proves the theorem.

The conclusion about exactness concerns this list only. There may be other exact answers on the board. The stronger intersection condition in the simultaneous filtering construction has real force here. Nothing in the proof gives it for bare DD.

## 3. Consequence for graph records

H(6.1) asks for a label $Z$ in cell $c$ satisfying, in the auxiliary structure,
$$
 R(Z,x,y)\ \longleftrightarrow\
 \operatorname{cell}(x)\le d\ \land\ y<c\ \land\ \varphi(\vec p,hx,y),
 \qquad d,hd<c .
 \tag{6}
$$
Here $h$ denotes the eventual elementary map, played by a shift in a trial. Transport a trial by $K$ and any $P_A$ gives $P_A(Kx)=K(P_0x)$. A new input need not be of this form.

The theorem rules out the following strategy. Construct one qualified record on the source trial, let its image depend only on the acting mask $K$, and require H Proposition 7.4 for **every** transported shift allowed by DD, with uniform bounds and persistence under further transport. Even $\varphi(z,y)$ saying $\operatorname{cell}(z)=\operatorname{cell}(y)$ prevents this. The readings need not decide immediately, so this requires an argument.

Choose distinct $A,A'$ and an $E_j$ distinguishing them. Introduce the record with $d^0,c^0$ as in §2 and wait for its qualification. Apply $K$. On the common tail take $x$ in $E_j$ and $y$ in $P_A E_j$. In any eligible positive cell one can use the constant negative label with bits false and true, readings false and true, and corresponding constant labels at every future slot. Move far enough that both cells are eligible. Under $P_A$ the equality is true, under $P_{A'}$ it is false. These are actual cell comparisons, so each gives its indicated formula sign at the next column.

Carry the two shifts together as extra data in H Lemma 5.4. On applying $J$, take separate transports of the two shifts by $J$. They still shift the same columns, their answers on the transported $x$ are the images of the previous answers, and the two comparisons persist. On advancing the chain extend $x,y$ and retain the old source edges. The two histories still have the same record, by slot composition. H Proposition 7.4 for one history would uniformly close a negative reading and for the other would uniformly close a positive reading. Compressing the two closures gives both rejected readings on the same fully qualified arguments, contrary to H§6.1. We may start with any required finite margin in (3).

Thus at most one of these $2^m$ profiles can be retained with that record in this argument. DD permits selecting a subset of transports. The proof does not force that subset to include two of our answers, or require this particular trial shift.

### Keeping a factorization eliminates these competitors using DD alone

There is a second way to resolve exactly this example. It needs no intersection assumption. It also works for an arbitrary number of successive changes of the trial.

In general remember a decomposition $P^0=A B_*$ of the initial shift. For a move by $J$ transport the two current factors separately and take the product for the moved shift. The DD equation and the minimum rule for first moves show that this is always a legal move. By induction, after any history of moves of cumulative product $K$, its shift is $P=R_*D_*$ with
$$
 R_*\in\mathcal C(K,A),\qquad D_*\in\mathcal C(K,B_*).
 \tag{6a}
$$
In particular if $p<K\delta(B_*)\le Kv$ and $KAv<s$, then
$$
 Pp=R_*p<R_*(Kv)=KAv.
 \tag{6b}
$$
This is a bound on a point which need not be in the image of $K$.

For §2 take $A=S,\ B_*=B^m$, $v=(C_2)_0$, $K=B^m$ and $p=(C_{m+1})_0$. Every outcome of (6a) has
$$
 Pp<(C_{m+3})_0,
$$
whereas every nonempty-subset answer from (5) has $P_Ap\ge(C_{m+3})_0$. In particular this exclusion holds even if the transport $R_*$ differs from the original $R$. The empty-subset answer is available in one move by choosing $R_*=R$, $D_*=D_m^m$.

This also gives a comparison on labels, beyond the pointwise bound. Fix the first transported factor $R_*$ and allow distinct second factors $D_*$ with the same cumulative $K=B^m$. Let $U=C_j$ on the common tail with $j$ sufficiently large and put $T=C_{j+m+1}$. For any low-qualified $x$ at $U$ with cell **strictly below** $K E_2$, every such $D_*$ fixes that cell. It sends $U$ to $C_{j+m}$ by (6a), and $R_*$ takes $C_{j+m}$ to $T$. By H Lemma 6.1 and covariance,
$$
 R_*D_*x\preceq R_*x\quad\text{at }T_0 .
$$
Both sides are low-qualified at $T$. For the right side use $R_*U=C_{j+1}$ and pass along edges, or first extend $x$ to $C_{j+m}$ and apply $R_*$. Thus the images for any two second factors are joined by two comparisons through $R_*x$. With a common second argument, H§6.3 prevents a guarded sign on one image and its rejection on the other across a sufficiently long continuation. The comparison persists under simultaneous transport of the factor data. This covers the entire strict lower segment for that bound. It leaves the choices of $R_*$ itself unresolved.

For the next section, the factor data can be carried as a finite state attached to a trial shift. At the introduction of a record, freeze the then-current state as part of its origin. In (9) use reachable states and project to their shifts for the displayed equations. Each move of the current state must give an allowed successor for every multiplier $J$ in the sense that its new shift is a DD answer to $(J,P)$. Old records all follow the same state move. The action on a record slot still only multiplies $K$. This allows (6a) without requiring one distinguished decomposition for each visible mask.

## 4. A local sufficient condition for the reversal

The criterion involves only finite monoids, columns and cells. We allow **names** for masks, since distinct classical rows can act by the same mask.

Use a finite monoid acting unitally by masks and satisfying the DD answer law as an equality in the monoid. Actual masks are one case. A board for the criterion has an orbit base, a trial of H§5 and a nonempty subset of $\mathcal C(J,P)$ specified for each $J,P\in\mathcal M$. A trial consists of an available chain with a common shift in $\mathcal M$ and two eligible cells $e<f$ at its start, the shift fixing below $p_e$ and taking $e$ to $f$. Require height at least the length and at least 6. Only moves of trial shifts use the specified subsets. Other transports may use the whole answer set.

Require the following condition for all the displayed source edges in the board. One can restrict to origins arising on the trial and its descendants under truncation, advancement and the specified moves, retaining the past for previously introduced records.

### Two finite equivalences

For a cutoff $r$, on products $Z$ with $Zr<s$ let $\equiv_r$ be the equivalence generated by
$$
 Z\ \equiv_r\ AZ\qquad\text{if } \delta(A)>Zr .
 \tag{7}
$$
All actions below are in $\mathcal M$. Equivalent products agree on positions through $r$. They act alike on parameters starting by time $r$ at common allowable later times by H(5.3). The relation persists under left multiplication as long as the cutoff stays visible. Transport $A$ by the multiplier. The strict inequality in (7) is preserved even when the image of $\delta(A)$ is the marker. For concrete masks closed also under cuts this is exactly equality through $r$. Multiply on the right by the cut retaining through $r$ and transport that cut to the left. Here $r$ is above the base.

For input time $t$ and output time $w$, define $\simeq_{t,w}$ on products $F$ with $Ft\le w<s$. Generate it by insertions
$$
 BC\ \simeq_{t,w}\ B A C\qquad\text{if }\delta(A)\ge Ct
 \tag{8}
$$
when both products fit. This gives equal slots from $t$ to $w$ on every parameter by H(5.3). After $C$, action by $A$ just extends the parameter. Any such insertion leaves positions strictly below $t$ unchanged in the product, since $Ci<Ct$ for $i<t$.

### Origins and presentations

Fix an origin $O^0\to P^0O^0$ of height $H$, with cells $d^0,P^0d^0<c^0$ and positive $c^0$ as in H§7. Fix $7\le b<H$ and put $r=(P^0O^0)_b$. Reachable pairs start at $(1,P^0)$ and close under
$$
 (K,P)\longmapsto (JK,P'),\qquad
 P'\text{ a specified answer for }(J,P).
 \tag{9}
$$
Always $PK=KP^0$. Write $O=KO^0$, $d=Kd^0$, $c=Kc^0$ when visible. All presentations in a comparison have this same origin and $b$.

A **negative presentation** consists of a reachable $(K',P')$ with full available columns
$$
 O'\to P'O'\to U'\to T'=P'U'
$$
where $O'=K'O^0$, a map $W'$ fixing below $a_{c'}$ for $c'=K'c^0$, and a position-$(b+1)$ witness $Q$ for $O'\to T'$. Require
$$
 W'O'_i=T'_i\ (i=0,1),\qquad W'(P'O')_b<T'_2.
$$
Its product is $Z'=QW'K'$. This is visible at $r$ since $QT'_2\le QT'_b\le T'_{b+1}$. Its options are
$$
 I\in\mathcal C(Q,W'),\qquad L\in\mathcal C(Q,P'),\qquad
 M\in\mathcal C(I,L).
 \tag{10}
$$
For every option
$$
 M QW'=M I Q=I L Q=QW'P',\qquad MZ'=Z'P^0.
 \tag{11}
$$

A **positive presentation** has a reachable $(K,P)$ and full available columns
$$
 O\to PO\to U\to T=PU\to F.
$$
The last edge can be composite. We may restrict to $F$ reached by a nonempty synchronized continuation from $T$. Choose a position-two witness $W$ for $O\to F$. For every $J$ with $JF_2<s$, put
$$
 Z=JWK,\qquad t=JF_0,\qquad w=JW(PO)_0,\qquad z=JWT_0.
$$
All these positions are visible since $T_H<F_0$ and $WF_0\le WF_1\le F_2$.

**Pair condition.** For each positive presentation some such $W$ works for every $J$ and every negative presentation with $Z'\equiv_r Z$. There must be an option (10) and an action $V$, allowed to depend on the pair and on $J$, such that
$$
 \boxed{\quad V\simeq_{F_0,w} MJ,\qquad
             VW\simeq_{U_0,z} JWP.\quad}
 \tag{12}
$$
The products must fit their slots. In particular $MJ F_0=w$ follows already from (7) and (11) evaluated at $O^0_0$.

If $JW=QW'A$ and $P'A=AP$, then $MJW=JWP$ by (11), and $V=MJ$ works. This includes literal equal products with $K=1$, $A=K'$. For general equal products we always have $MJWK=JWPK$. Cancelling $K$ on the right would require control over omitted inputs.

For §2 with all answers allowed, (12) itself fails. Use one history for the positive presentation and another for the negative one. Take $T'=F$, $U'$ its synchronized predecessor, $W'=W$ and $J=Q$. Their products are equal. For a distinguishing first coordinate $p$ of a fresh cell, $W,Q$ fix $p$ and both candidate images. Then $MJp=P_{A'}p$ by (11), whereas $JWP_Ap=P_Ap$. The two equivalences in (12) would give equality by (8), since $p<U_0$ and $Wp=p<F_0$.


## 5. Reading after the last action

The proposed reduction is that boards satisfying the pair condition with arbitrarily long trials imply LT. Here are the changes to H§7.

Use H§§5–6 on the monoid. A label at time $t$ has slots indexed by $(v,J)$ with $Jt\le v<s$. Acting then extending composes by multiplication, and an action fixing below $t$ is just extension. Tests are covariant and persist on increasing their last coordinate. A command rejects the joint occurrence of specified tests on fresh parameters after every action keeping its last coordinate visible. Denote rejection of a single test by $\mathsf K$, distinguishing it from the multiplier $K$. H Lemma 5.4 uses individual transports for edges. For H Lemma 6.1, $AX\preceq X$ if $A$ fixes the cell of $X$, compare at a subsequent slot $J$ using any transport of $A$ by $J$ in H(6.2).

Use the low qualifications $H_X$, full qualifications $G_X$, guarded signs $B^\epsilon$ and bound $N=6(2g+2)$ of H§6. On a chain of $N$ edges a guarded sign at a low-qualified pair conflicts with its rejection at the far end of six alternating comparisons of low-qualified pairs starting with $\preceq$, all given at the initial column. Use $b=1+\max(6,\operatorname{rk}\mathsf K B^+,\operatorname{rk}\mathsf K B^-)$.

A source stores the immutable origin and original parameters $\vec p^0$ at $O^0$, together with a multiplier $K$ satisfying $Kr<s$. Its two current prefixes are $KO^0_{\le b}$ and $KP^0O^0_{\le b}$, denoted $O_{\le b}$ and $\bar O_{\le b}$. Parameters, $d$ and $c$ are their $K$-images. An action $A$ changes only $K$ to $AK$. Slot composition is literal. The current trial shift is not part of a slot. During a trial a reachable $P$ satisfies $\bar O=PO$ wherever needed.

At time $v>Kr$ the proposed record is in cell $c$. Its $(v',A)$ slot uses multiplier $AK$ at time $v'$. Outside $\operatorname{cell}(x)\le d,\ y<c$ give the constant answers false and true. Inside this range, at $(v,t_1,t_2)$ a reading of sign $\epsilon$ needs some $W$ satisfying
$$
 \delta(W)\ge a_c,\quad WO_0=v,\quad WO_1=t_1,\quad
 C=W\bar O_{\le b},\quad C_b<t_2.
 \tag{13}
$$
For every $J$ with $Jt_2<s$ and **each** negative presentation with $Z'\equiv_r JWK$, there must exist an option (10) for which the following counterexample is absent at $JC$. A counterexample consists of six low-qualified pairs satisfying
$$
 (M(Jx),Jy)\preceq u_1\succeq u_2\preceq u_3\succeq u_4
             \preceq u_5\succeq u_6,\qquad
 \mathsf K B^\epsilon(JWK\vec p^0,u_6).
 \tag{14}
$$
The first argument starts at $Jv$ and ends at $JC_0$ by (7), (11). The bound cell maps to $JWK P^0d^0$ by the same equations since $W$ fixes $d$ and its image under the current shift when present. The bound $P^0d^0<c^0$ ensures the range is valid even for mere prefix data. All parameters are extended as required. As in H(7.1) the initial pair needs no low qualification. The option is chosen before the six pairs and after the action and negative presentation. If there are no such presentations, their universal test is empty.

**Slot checks.** Raising $t_2$ only reduces the actions to test. Increasing either argument makes a counterexample harder by the first comparison. Under action $A$ take $W^*\in\mathcal C(A,W)$. The new test at $J$ uses
$$
 JW^*AK=JAWK
$$
and exactly the old data for action $JA$, including the set of negative presentations. This proves covariance. In the reverse check H(6.2), if $A$ fixes below $a_c$, a witness $W$ for $AK$ gives $WA$ for $K$ on unchanged inputs. Again products and data are identical.

If $A$ fixes below $v>Kr$, the current prefixes, parameters and bounds are unchanged. For a common candidate $W$ the products $JWAK,JWK$ are equivalent by (7). Transport $A$ by $JW$ and use $\delta(A)>Kr$. The same conclusion holds in every further slot $L$ by writing $LAK=D LK$ with $D\in\mathcal C(L,A)$ fixing below $Lv$. One has $LKr<Lv$ if $Lv$ is visible, and $D$ acts identically if $Lv=s$. These calculations compare readings at all common admissible times, including earlier ones used for storage.

**Bits.** Keep H§7.2. With low-qualified fresh lower inputs form
$$
 L_0=[x,y<c\,;\,R^+,R^-],\quad D_1=\mathsf K L_0,\quad
 D_2=[x,y<c\,;\,\mathsf K R^+,\mathsf K R^-].
$$
Store $S_i$ at $v$ if some $A$ fixing below $a_c$ has $Kr<AA^c_0$, $AA^c_5<v$ and $D_i$ at $AA^c$ with this same source. The reverse check just proved passes through the two rejections around each reading. At further actions transport the fixing action by that action. Thus the storage and recovery proof of H Lemma 7.2 works. For recovery, with eligibility witness $Q$ use $QA A^c_5<Qv\le QT_5\le T_6$ at a column starting at $v$, and use any transport of $A$ by $Q$ to obtain the extension slot. The bit proofs use only the test and slot laws above. Descending on time as in H Proposition 7.3 gives legal records in the enumeration. Eligibility, $L_0,D_2$ give full qualification in two further edges.


## 6. The two comparisons

Keep $O\to PO\to U\to T=PU$ with a synchronized continuation, $(K,P)$ reachable, and low-qualified $x,y$ at $U$ in the required range. At $T$ put $x'=Px$. Suppress extensions. Write $B^\epsilon$ for the guarded sign on $(x',y)$ with current parameters and $R^\epsilon$ for the reading on $(x,y)$.

### Reading against rejection of the guarded sign, using DD alone

Suppose $R^\epsilon$ and $\mathsf K B^\epsilon$ at $T$. Take $W$ from (13) and a position-$(b+1)$ witness $Q$ of $O\to T$. In the reading take $J=Q$, which fits since $QT_2\le T_{b+1}$. Use the negative presentation consisting of **these very data**, so the products agree literally. For its supplied option write $I,L,M$ as in (10), dropping primes on the presentation.

Write $A=WO_{\le b}$, $C=W(PO)_{\le b}$. For $i\le b$,
$$
 IT_i=QA_i,\qquad LT_i=Q(PO)_i,\qquad M(QA_i)=QC_i.
$$
The last identity uses (11). Acting on the rejection by $I$ gives it at $QA$ with inputs $(Ix',Iy)$ and parameters $QWK\vec p^0$, since $Q$ merely extends the parameters at $O$ and $IQ=QW$. Pass it to $QC$ by transporting the needed witnesses of $O\to PO$ by $QW$. Only prefixes through $b$ are used.

The following seven pairs at $QC$ supply (14), in order.
$$
\begin{array}{c|ccccccc}
 i&0&1&2&3&4&5&6\\ \hline
 \text{first}&M(Qx)&Mx&M(Ix)&Lx&Qx'&x'&Ix'\\
 \text{second}&Qy&y&Iy&Iy&Iy&Iy&Iy
\end{array}
$$
The comparisons are $\preceq,\succeq,\preceq,\succeq,\preceq,\succeq$. First use $Qx\preceq x\succeq Ix$ at $QA_0$ and act by $M$. The analogous comparisons for $y$ pass by extension. Next $M(Ix)=I(Lx)\preceq Lx$, since $I$ fixes the image cell. Indeed $Q$ fixes all the relevant low cells and $LQ=QP$ determines that cell. Applying $L$ to $Qx\preceq x$ at $QU_0$ gives $Qx'=LQx\preceq Lx$. Here $QU_0>T_0$ and $LQU_0=QT_0=QA_0$. Finally $Qx'\preceq x'\succeq Ix'$ by H Lemma 6.1.

For low qualification, $Q,I$ and any transport of $Q$ by $Q$ take the first two entries of $T$ to those of $QA$. The last action fixes below $T_0$. Thus the acted-on and extended versions are low-qualified there. Use $M$ to take the first three top entries to $QC$ and pass the other qualifications along $QA\to QC$ on their short prefixes. For $Lx$, first apply $L$ at $T$, giving low qualification at $QPO$. A position-one witness $D$ for $PO\to T$, transported by $Q$, passes this to $QA$ since $QD(PO)_1<QDT_0\le QT_1=QA_1$. This accounts for every fresh pair.

This contradicts the choice of option. In H(7.4) the extra identity identifying $M$ with the transport by $Q$ of an earlier chosen answer is dispensable here, because the first term of (14) was defined after $Q$ became known.

### Guarded sign against rejection of the reading, using (12)

Suppose $B^\epsilon$ and $\mathsf K R^\epsilon$ at $T$. Continue
$$
 T=T^0\to\cdots\to T^N\to F.
$$
Choose $W$ from the pair condition. It satisfies (13) at $F$ since $WT^N_H<WF_0\le WF_1\le F_2$. For every $J$ and matching negative presentation in the reading take its option and $V$ from (12). The segment through $JWT^N$ is visible. To exclude (14) it suffices to compare at $z=JWT_0$.

At $WU_0$ we have $Wx\preceq x$ by H Lemma 6.1. The slot for $VW$ fits through $z$. Acting by $V$ and extending gives
$$
 JW x'=JWPx=VWx\preceq Vx=MJx\qquad\text{at }z .
$$
For the last equality, $U_0<F_0=WO_0\le WU_0$. Extend $x$ to $F_0$, use the first relation in (12) through $w$ and extend again. The second relation in (12) gave the first slot equality. Also $JWy\preceq Jy$. If (14) held, carry its six pairs, comparisons and rejection from $JWPO$ to $JWT$. At that column $(JWx',JWy)$ is low-qualified with the guarded sign by covariance. Its parameters agree because $W$ fixes below $O_0$. Absorb the comparison just proved into the first comparison of (14). H§6.3 gives a contradiction on the remaining $N$ edges. Thus the reading holds at $F$, contradicting its rejection.

This is the only use of (12) in the proposed reduction. In particular no choice of a single $M$ has to work for two positive presentations.

## 7. Closing the reduction

For compression of either comparison retain the earlier columns, the origin with its multiplier, the common current shift and the predecessor $U$ with the inputs. On advancing keep the new immediate predecessor, extend $x,y$ and compose the edge from $PO$. The equation for $x'$ persists by slot composition. On simultaneous action $J$ take one specified transport $P'$ of $P$ for the whole trial, and update every old multiplier by left multiplication by $J$. Each old reachability requirement persists by (9). The identity $P'J=JP$ preserves pairings, and (13)–(14) have the slot behavior proved in §5. The earlier full columns are visible whenever the new first column is visible. When abstracting $x,y$ at $U$, only the past, the source and the synchronized tail are retained.

The two closures yield the remainder of H Proposition 7.4. In detail, rejection of a reading gives rejection of the corresponding guarded sign by compression. A reading gives double rejection of the guarded sign. Two rejected readings therefore close by guarded complementarity. For two readings branch on the guarded signs, each of which forces rejection of the opposite guarded sign. The bounds are uniform, with the two comparisons costing zero and $N+1$ edges respectively from $T$. Pass one edge from $U$ to $T$, abstract the two inputs to obtain $L_0,D_2$, then store the bits as in §5. For fully qualified inputs the opposite formula sign forces the guarded rejection, so it closes with the reading.

For clarity, the remaining dependence on H§§8–9 is as follows. Take arbitrarily long trials satisfying the criterion and all their descendants, with height adequate for the finite list of requirements in use. A record requirement now retains its original data, a reachable pair with current shift equal to the trial shift, the earlier edges and the proposed record at the current time. Start a new record with multiplier $1$. The two operations on realizations just checked preserve all old requirements at once. The compression step deciding commands in H§8.1 thus preserves the trial class. Pair names by acting with the current shift and advancing. Meet a new record requirement by the uniform qualification bound above. This supplies the same common realizations for finite lists used in H§8.2, including the comparison with a paired argument supplied after the record. It gives (6) in full, in particular the graph instance and ordinary comprehension.

H Lemma 8.2 uses the orbit base and transported shorter columns. H§9 then operates on the resulting auxiliary structure and the graph restrictions. For the reflection argument take any alleged false closed numerical existential theorem of Hu's $T_E$ and use zero as the dummy input to H Theorem 5.1. The absence of witnesses below the board width is automatic under this allegation. The failing-trial argument yields the contradiction, hence arithmetic $\Sigma_1$ reflection for $T_E$, which gives LT by H§4. All the extra relations above are finite closures or finite tests. This is an adaptation of Hu's proof aimed at PA. I have not formally verified it.

## 8. Why classical tables pass

Under LT the classical composition monoids supply arbitrarily long trials by H§§10–12. Equivalently one can use the long critical orbits from those sections in (3). Use the actual row indices as names. Specify the single classical transport $A\triangleright B$. By H(3.2)–(3.4) the reachable shift is $K\triangleright P^0$. Take the classical options in (10). Then
$$
 M=Z'\triangleright P^0,\qquad
 D=Z\triangleright P^0=(JW)\triangleright P .
$$
Take $V=DJ$. The second relation in (12) is equality since $DJW=JWP$. For the first, follow a path (7) from $Z$ to $Z'$. Each intermediate product $Y$ sends $O^0_0$ to $t$ and $(P^0O^0)_0$ to $w$. Thus $D_Y=Y\triangleright P^0$ sends $t$ to $w$. For a step $Y\mapsto AY$ the action $A$ fixes both positions and
$$
 D_{AY}J\ \simeq_{F_0,w}\ D_{AY}AJ
       = A D_Y J\ \simeq_{F_0,w}\ D_YJ.
$$
This proves the first relation, including steps traversed backwards.

Consequently the finite pair condition on arbitrarily long trials is a candidate equivalent of LT. Its value for the reversal is the separate quantification of the options in (12). The direction from DD to that condition remains unproved. Section 2 shows that retaining all possible transports of arbitrary trial shifts is too much to demand. The next question is whether one can choose trials and restrict their transports so that pairs with genuinely different factorizations satisfy (12). Exactness and the simpler two-factor rule each eliminate the explicit competitors in §2. The two-factor rule also reduces comparison on the strict lower segment to the leading factor. The unresolved case is when different histories transport that leading factor differently.

