> **Provenance.** Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/drafts/F-two-copies-Mahlo.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft (status lowered at import: the second reader asked for revisions; the reader was an AI agent, see [the report](../reports/F-lower-bound-audit.md)). Changes at import: 2 links remapped. Not peer reviewed.

# Two copies of a chain and a proposed Mahlo lower bound

26 December 2026 · Research draft over PA · [Project criteria][guide]

## Main result to check

Let $T$ be ZFC plus “above every ordinal there is a Mahlo cardinal”. The proposed implication is
$$
 \boxed{\quad \mathrm{PA}+F \ \vdash\
              \mathrm{RFN}_{\Sigma^0_1}(T) \quad}.
$$
The same argument works for Q. Here reflection says that every program for which the theory proves the specified halting assertion actually halts. In particular this implies consistency. The interpretation first reaches ZF and then uses the two cutoffs in the ambient structure to obtain the Mahlo assertion in a constructible inner model. If the argument is correct and ZFC is consistent, ZFC cannot prove F or Q.

**This is a proof proposal.** The finite construction is given in detail. The interpretation adapts [Boyang Hu, §§5–9][hu] and uses his test calculus, closure bounds and arithmetic construction by reference. Hu's theorem about LT does not establish this implication. The changes to his proof, especially the eligibility boundary and the preservation of truth in §6, need independent review. The proposed large cardinal consequence in §7 relies on that argument and needs its own review. There is no claim of equivalence with any particular reflection principle.

The proof has three stages.

1. **Parts 1–5** use chains of columns, with no common shift. They give a proposed lower bound of arithmetic soundness for Zermelo set theory $Z$, with Power Set and full Separation but without Replacement or Choice. This part also draws on the [earlier Zermelo argument][hz].
2. **Part 6** uses a single row twice on an entire old chain. The two copies let us compare formulas in two initial segments of the auxiliary structure. One segment can collect witnesses for the other. This is the step to ZF, and it needs no iteration of a common shift along the chain.
3. **Part 7** uses the stronger agreement proved in Part 6C. If the smaller cutoff failed to be Mahlo in the larger segment's constructible universe, a definably chosen obstruction at the larger cutoff would give the same answers below the smaller one. For a club this forces the smaller cutoff itself to be a member, giving the contradiction.

The finite problem asks only for multiplication tables and marked levels. Cells, labels carrying formula readings, and model constructions appear solely in the proof.

## 1. Columns of arbitrary height and length

For every $k$, seek a finite table with distinguished element $e$ satisfying
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$
With $L_x(y)=x*y$, require $x\le y$ iff $L_x^r(y)=e$ to be a total preorder. Its classes are the levels, $\delta(x)$ denotes the class of $x$, and $x(i)$ denotes the induced action on levels of $L_x$. Mark $k$ levels strictly below the top. Write $x:a\to b\to c$ for $\delta(x)=a$, $x(a)=b$, $x(b)=c$, and extend the notation for one more image.

* **F** uses $r=3$. Each increasing triple of marks has a row $x:a\to b\to c$. For each increasing quadruple $a<b<c<d$ require such a row with $x(i)<d$ for every level $i<c$. This last condition is equivalent to $x(c-1)<d$ in consecutive numbering.
* **Q** uses $r=4$. Each increasing quadruple of marks has a row $x:a\to b\to c\to d$.

In the 32-element classical Laver table with residues and identity 0, take levels to be the 2-adic valuations, with 0 at the top. Row 1 witnesses Q on $0,1,2,4$. Delete label 1 to obtain an order-3 table. On the same marks, $17,13,3,2$ witness the four triples in lexicographic order and row 17 supplies the required domain bound for F. In this small example there is no level strictly between 1 and 2. In the earlier 45-label example from the variants note the marks are $0,4,8,16$ in the ambient numbering, and the row at 0 sends the intervening level 7 to 11.

Number the ordinary levels $0,\ldots,s-1$ and denote saturation by $s$. Take the finite transformation monoid of words in left translations acting on these levels with $s$ adjoined. Composition is rightmost first. Write $\operatorname{Fix}(J,a)$ for fixing the levels strictly below $a$. The elementary action facts below show every map is extensive and strictly increasing before saturation. For $J,K$ choose a transported word $J\triangleright K$ by applying $J$ to all row labels in a representative of $K$. Then
$$
 (J\triangleright K)J=JK,\qquad
 \operatorname{Fix}(K,a)\ \Longrightarrow\
 \operatorname{Fix}(J\triangleright K,Ja).
$$
For the second fact every factor of $K$ fixes the initial segment by extensivity, so its label has level at least $a$. These are existence statements for transported words. No well-defined binary application on distinct presentations of the same level map is needed below. The finite monoid and one representative per member can be computed by closure in PA.

For completeness, $U_z=L_z^r$ satisfies $U_z(z)=e$, $U_zL_z=U_z$ and $U_z^2=U_z$. Transport and evaluation at $y$ show $x\le y$ iff $U_xU_y=U_x$. An endomorphism preserving $e$ preserves comparison. If $x<y$ then $w=U_y(x)\ne e$, $U_y(w)=w$ and $w<y$. Thus $U_w=U_wU_y=U_yU_x$, while $U_xU_y=U_x$. Hence $U_w(x)=U_x(w)=e$, so $w$ ties with $x$. If $K(x)\ne e$ then $U_{K(y)}K(x)=K(w)\ne e$. This gives strict increase until saturation, and therefore extensivity on a finite chain. The top is a singleton as $L_e$ is the identity. A row fixes levels strictly below its own and raises all ordinary levels at or above it, as its $r$th iterate fixes the former and kills the latter.

A height-$H$ column is $S_0<\dots<S_H<s$. Use Hu's edge $S\to T$, meaning $S_H<T_0$ and for each $1\le r\le H$ some row $Q_r$ satisfies
$$
 \operatorname{Fix}(Q_r,S_0),\qquad Q_r S_i=T_i\ (i<r),\qquad Q_r T_{r-1}\le T_r.
$$
We allow monoid actions as rows. Edges are preserved by simultaneous action while the last level stays visible. They compose as in [Hu §5.1][hu]. For witnesses $P,Q$ at the two successive edges use $Q\triangleright P$ at the same position, since $Q$ fixes the first column and $Q T_r<Q V_{r-1}\le V_r$ when $T\to V$.

**Fresh edge lemma.** Let $S$ consist of marked levels. Given any bound $w\ge S_H$ with $2H+4$ unused marks above it, there exists a row $P$ with $S\to PS$, $(PS)_0>w$, and $P^2 S_H$ bounded by an unused mark.

**Proof for Q.** Choose marks in the order
$$
 w<b<c<d<M_H<N_H<M_{H-1}<N_{H-1}<\cdots<M_1<N_1<z .
$$
Choose $A:S_0\mapsto b\mapsto c\mapsto d$ and $Z_i:S_i\mapsto b\mapsto c\mapsto d$ for $1\le i\le H$. The respective starting levels are the critical levels. Transport $Z_i$ by $A$ to give a row at $A(S_i)$ taking it to $c$ and then $d$. Transport that row once more, by $F_i:c\mapsto M_i\mapsto N_i\mapsto z$. Since $A(S_i)<c$ and $d<M_i$, the resulting row $R_i$ has
$$
 \delta(R_i)=A(S_i),\qquad R_i A(S_i)=M_i,\qquad R_i M_i=F_i d<N_i.
$$
In particular $R_i$ fixes $S$ and all $A(S_j)$ for $j<i$.

Put $D_i=R_1\cdots R_i$, $D_0=1$ and $P_i=D_i\triangleright A$. Set $T_i=D_i A(S_i)$. Then $P_i S_j=T_j$ for $j\le i$, including $T_0=b$. All $D_i$ are visible through $d$ and, if $i<H$, through $M_{i+1}$. Indeed $R_i$ sends anything up to $M_i$ at most to $N_i<M_{i-1}$ when $i>1$, and $R_1$ gives the outer bound $N_1$. Since $S_i<b$ we have $A^2 S_i<d$, so
$$
 P_i T_i=D_i A^2 S_i < D_i M_{i+1}=T_{i+1}\qquad(i<H).
$$
The witnesses at positions $i+1$ are $P_i$. The row $P=P_H$ sends the whole column to $T$, which is strictly increasing by visibility, and $P T_H=D_H A^2 S_H<N_1$. This proves the lemma.

**Proof for F.** Keep the entire argument with the following changes. Use the $2H+4$ marks
$$
 w<b<t<c<d<M_H<N_H<\cdots<M_1<N_1.
$$
Take a row $A:S_0\to b\to c$ with $A(i)<d$ for every $i<c$, as supplied by F. For every $x<b$, strict increase gives $A(x)<A(b)=c$, so
$$
                              A^2(x)<d.
$$
Take triple rows $Z_i:S_i\to b\to t$ and $Y_i:c\to M_i\to N_i$. The row $A*Z_i$ starts at $A(S_i)$ and takes it to $c$ and then $A(t)<d$. Transport by $Y_i$ to get $R_i=Y_i*(A*Z_i)$. Its start is still $A(S_i)<c$, its first image is $M_i$ and its second is $Y_i(A(t))<Y_i(M_i)=N_i$. This supplies precisely the estimates for $D_i,P_i,T_i$ in the Q proof.

**The extra fact for Part 6.** In both proofs $D_H$ fixes all levels through $b$ because $A(S_1)>b$. Consequently
$$
             x<b\quad\Longrightarrow\quad
             P^2(x)=P^2 D_H(x)=D_H A^2(x)<N_1 .
$$
Thus the same row $P$ is usable twice on *every point of the old chain* if $b$ was put above the chain. For F it can fail on the very next input $b$. Nothing requires a third copy.

**Growing a chain by prepending.** Start with a fixed marked base $B$ of height $H$. Given a chain from $B$ with last coordinate $w$, choose the fresh edge for $S=B$. Since $w<(PB)_0$, the whole chain survives application of $P$ with new last coordinate below $N_1$. Prepend $B\to PB$. Thus
$$
         H+1+L(2H+4)
$$
marks suffice for a chain of $L$ edges. This proof uses no row with an arbitrarily long orbit. The full-domain clause of F replaces the third visible image available in Q. The weaker G merely guarantees a row $u$ starting at $a$, taking $a$ to $b$ and $c$ to at most $d$, in addition to the triple rows. It leaves open whether $u(x)$ itself remains in the domain for $a<x<b$.

## 2. What the finite interpretation needs

I detail the modifications to [Hu][hu], who proves reflection for a stronger theory from synchronized trials. A direct application of his Theorem 5.1 would be unjustified. The earlier proof [hzyhhzy §§2–6][hz] uses ordinary columns for Zermelo theory in an infinite system. Here the finite argument works inside PA.

Use Hu §§5–6 with an arbitrary base column $B$, deleting the synchronized shift. Fix $H\ge6$. A column $T$ is available when $B\to T$. The permitted actions $M$ fix $[0,B_H]$ pointwise. They preserve availability and all witnesses between available columns belong to $M$. In the definition of the numerical support $e(n)$ minimize the last coordinate of a length-$n$ chain of height $H-1$ starting at the truncated $B$, with all actions allowed, or take $s$ when impossible. A number is present at time $t$ if $e(n)<t$. If $n$ is present at $T_0$, the position-$H$ witness for $B\to T$ transports the minimizing chain to one starting at the truncated $T$ and ending strictly below $T_H$. Prepending the truncated edge gives $e(n+1)<T_H$. No orbit property of $B$ is used. By prepending enough edges in Part 1, the first retained column can admit any desired fixed numerical input.

Keep the cells, slots, tests, commands and the entire label enumeration of Hu §§5.2–6.3. Here is the interface used below.

* A positive cell $c=(p_c,A^c)$ at $t$ has $B_H<p_c<a_c=A^c_0<\cdots<A^c_5<t$. Eligibility at $T$ requires an action fixing below $a_c$, taking the six $A^c_i$ to $T_i$ and $T_5$ at most to $T_6$. The bottom cell is always eligible. A positive cell is below another when its top is below the other's $p$. After two edges all earlier cells have a common eligible strict upper cell.
* A label at time $t$ has slots for action $J\in M$ and extension to $v\ge Jt$, $v<s$. The slots compose and an action fixing below $t$ has the same effect as extension. Labels have two bits and two rank-2 readings on pairs of lower labels. They are enumerated backwards in time and upwards in cell order at a given time. The preorder $X\preceq Y$ within a positive cell is inclusion of the two readings at all slots including the present one. Bottom labels are compared by numerical equality. If $J$ fixes that cell then $JX\preceq X$ at the common extended time, by Hu Lemma 6.1. The two qualification levels are the low test $H_X$ on the bits (rank 1) and full qualification adding eligibility of the cell.
* A rank-$r$ test uses the prefix through $T_r$, persists under action and under enlarging the last coordinate. A command $[z;\Delta]$ of rank one above the maximum premise rank denies a simultaneous instance of its premises at every image with this rank still visible. Write $KA=[A]$. Tests pass along edges using their position witnesses. If a family of premises with a fresh parameter closes in $m$ edges then the command abstracting it follows in $m+1$ edges by Hu Lemma 5.4. Indeed a failure transports the first $m$ edges to a chain with the prescribed initial prefix, using the position witness for the composite edge and then the failing action. Earlier retained data are transported too.
* Keep the signed formula tests $D^\pm$ from (6.3) and the guarded tests $B^\pm$ from (6.4) for a pair $u$ of low-qualified inputs. Opposite signs, or both rejections, close in uniformly bounded length, and the guarded signs agree with the intended signs when both input cells are eligible. For low-qualified pairs $u_0\preceq u_1\succeq u_2$, the tests $B^\epsilon(u_0),KB^\epsilon(u_2)$ close within a uniform number $N$ of edges by the argument of Hu §6.3. In detail, monotonicity gives $KB^\epsilon(u_1)$ from $KB^\epsilon(u_2)$ only after using complementarity and compression to go up the preorder. Going down to $u_0$ is immediate. This is the two-comparison version of (6.5).

For clarity, use the following conventions for those tests. A command $[z;\Delta]$ at $T$ with rank $r$ holds if no $J\in M$ with $JT_r<s$ admits a tuple $z$ at $JT_0$ satisfying all of $\Delta$ on $JT$ with the other parameters acted on by $J$. With no bound tuple this is denial at every permitted image. The two qualification lists are $H_X=(KS_1(X),S_2(X))$ and $G_X=(H_X,E_{\operatorname{cell}(X)})$ where $E$ is eligibility. $R^\pm$ are the two readings. Other atomic signs are the ordinary answer and its negation, and negation interchanges signs. For conjunction, with respective constituent signs $a_i,a'_i$, put
$$
 D^+=K[(a_i)_i],\qquad D^-=[(Ka'_i)_i].
$$
For existential quantification use $D^+=K[z;G_z,a]$ and $D^-=[z;G_z,Ka']$ with the one constituent's signs. With $E$ denoting the two cell eligibility requirements of the argument pair, set
$$
 B^+=K[E,D^+],\qquad B^-=[E,KD^-].
$$
In particular both signs are monotone in any label parameter at a fixed cell. This uses monotonicity of readings in the inputs and their defining inclusion in the recording label, followed by two reversals at each logical step. Saying that premises close within $m$ edges means no sufficiently high available chain of $m$ edges starts with all those premises.

All these proofs use only composition, the two transport laws in Part 1, initial-segment fixation, the column witnesses and the finite enumeration. In particular, the row calculus need not preserve an operation on chosen representatives of actions. The alteration in the comprehension step below removes that potential dependency.

## 3. Comprehension without a shift

We prove that at any positive cell $c$ one can record any definable relation on **both** arguments below $c$. The arguments arrive late. The formula can quantify over the whole structure. In Hu (6.1) an elementary self-map acts on the first argument. Here both arguments are left unchanged, and both are treated as the second argument in Hu's proof.

Take fully qualified parameters $\vec p,c$ at $O$ and an arbitrary next edge $O\to V$. Set $b=1+\max(6,\operatorname{rk}KB^+,\operatorname{rk}KB^-)$ and take sufficient height. Retain
$$
     \lambda=(O_{\le b},V_{\le b},\vec p,c).
$$
The record can be evaluated at time $v>V_b$. Include every simultaneous image whose two prefixes survive, with corresponding time restriction. Define its slot at $(w,L)$ to be the record of $L\lambda$ at $w$. The data now involve no row as a parameter.

At $(v,t_1,t_2)$ with input pair $u=(x,y)$ below $c$, the sign $\epsilon$ of the reading requires some $W\in M$ fixing below $a_c$, with
$$
      W O_0=v,\quad W O_1=t_1,\quad C=W V_{\le b},\quad C_b<t_2 .
$$
At $C$ require the following command with its last coordinate enlarged to $t_2$:
$$
     [u_1,u_2\ ;\ u\preceq u_1\succeq u_2,\
         H(u_1),H(u_2),\ KB^\epsilon(W\vec p,u_2)].
$$
Here each $H$ tests both labels of a pair. Only the two new pairs have qualification premises. The input $u$ is extended to $C_0$. Outside the lower range use constant false and true.

Input monotonicity is immediate from the first comparison. Covariance uses $L\triangleright W$. For rollback (Hu (6.2)), if $L$ fixes below $a_c$, a witness $W$ for the source $L\lambda$ gives witness $WL$ for $\lambda$ with identical command and parameters. The lower cells coincide since $p_c<a_c$. If $L$ fixes below $v$ the entire source is fixed up to parameter extension, so the slots have the required equality. This also holds for subsequent readings by slot composition.

For the strict-cutoff version in Parts 2–5 use the bits of Hu (7.2) without change. Part 6B replaces the first bit when the endpoint is allowed. In more detail, let $L_0$ deny simultaneous readings on a low-qualified lower pair, let $D_1=KL_0$ and let $D_2$ deny simultaneous rejections on such a pair. Store $S_i$ at time $v$ when an action sends $A^c$ strictly between $V_b$ and $v$, with $D_i$ on that prefix for this record. Both $D_i$ have rank at most 4. The preceding rollback applies through the two command reversals. Eligibility at $T$ and $D_i$ there give storage one edge later. Conversely storage at $T$ contradicts $KD_i$ there. Indeed, use the eligibility witness $Q$ to move the stored prefix $WA^c$ to $QWA^c$ with $QWA^c_5<QT_0\le T_6$. Roll the source back from $Q\lambda$ to $\lambda$. Now $Q\triangleright W$ fixes below $T_0$ and sends the current six-point prefix to that transported prefix. This is Hu Lemma 7.2. Consequently the candidate satisfies the enumeration tests of §6.1 by Hu Proposition 7.3. Simultaneous readings on fully qualified inputs would force $D_1$, contradicting the first bit test after a successor. Simultaneous rejections would force $KD_2$, contradicting the second bit test. As there, $L_0,D_2$ and eligibility give full qualification in two edges. These checks apply at each time by descending induction, even for image sources with only the indicated prefixes surviving.

### Comparing a record with its formula

Suppose $O\to V\to T$, retaining a long ordinary tail from $T$. For any low-qualified pair $u$ below $c$ at $T$, we need the following closures.
$$
 B^\epsilon(\vec p,u),KR^\epsilon(Z,u)\ \Longrightarrow_{\rm fin}\bot,
 \qquad
 R^\epsilon(Z,u),KB^\epsilon(\vec p,u)\ \Longrightarrow_{\rm fin}\bot.
$$
We abbreviate the label by $Z$. Advancing the start only composes the edge from $V$ and extends the arguments. Simultaneous action moves all past data. Thus the closure argument permits compression.

**First closure.** Write $T=T^0\to\cdots\to T^N\to F$. Use the position-2 witness $W$ of $O\to F$. It fixes the old parameters below $O_0$ and
$$
          W T^N_H<W F_0\le W F_1\le F_2 .
$$
Thus it is a candidate for the reading at $F$. If its command fails, the action $J$ witnessing failure leaves the chain through $JW T^N$ visible. At $JW V$ introduce the two pairs from the failure. Their comparisons, low qualifications and final rejection pass to $JW T$. At that time $JWu\preceq Ju$ by Hu Lemma 6.1, as $W$ fixes both input cells below $c$. The left side is low-qualified with the transported guarded sign. In this comparison $Ju$ is the extension of the input at the query, by slot composition. Combining with $Ju\preceq u_1$ gives the forbidden two-comparison pattern. The $N$ remaining edges contradict the failure. This proves the reading at $F$.

**Second closure.** Let $W$ witness the reading at $T$ and set $A=W O_{\le b}$, $C=W V_{\le b}$. Take the position-$(b+1)$ witness $Q$ of $O\to T$ and put $I=Q\triangleright W$. We have $QC_b<QT_2\le QT_b\le T_{b+1}$, so $Q$ is allowed in the reading command. The starting pair becomes $Qu$, the parameters $I\vec p$ since $Q$ merely extends the old parameters. Through position $b$ we have $IT_i=QA_i$. Apply $I$ to the guarded rejection and pass it from $QA$ to $QC$ by transporting the witnesses of $O\to V$ under $QW$. Only the bounded prefixes enter this step, as in Hu Proposition 7.4. At positions 0 and 1, $Q$, $I$ and $Q\triangleright Q$ send $T$ to $QA$. The last action fixes below $T_0$. Thus at $QA$ we have low qualification of
$$
                          Qu\preceq u\succeq Iu .
$$
Both first and last comparisons use fixation of the input cells. Pass these data to $QC$. The rejection at $Iu$ just obtained now violates the command. No synchronized shift occurs in either closure.

As at the end of Hu Proposition 7.4, the closures give $KR^\epsilon\Rightarrow_{\rm fin} KB^\epsilon$ and $R^\epsilon\Rightarrow_{\rm fin} KKB^\epsilon$ by compression. Two rejections therefore close. For two readings branch on the complementary guarded signs. On either branch the guarded sign gives rejection of the opposite sign, contradicting the corresponding double rejection. Abstract the fresh low-qualified pair to get $L_0,D_2$. Storage gives a fully qualified record a uniform number of edges later. On fully qualified inputs a reading and the opposite formula sign close because the latter yields the guarded rejection. This proves comprehension at a specified cell on arbitrary later pairs.

## 4. Extracting the arithmetic structure

Work in PA, with a supplied $Z$ proof of a false halting assertion. Use the fixed universal computation predicate, or equivalently use a bounded formula with a code for the computation. Since the assertion is false, no finite numerical instance witnesses it, in particular none with all numbers below $s$. We may use a closed sentence with a program parameter represented by its numeral. This avoids the need for an input bound varying across columns. The same proof with an admitted input and a bottom name follows Hu §8.

A condition is a finite list of names and requirements. Retain the ordinary tests with full qualifications and the record requirements of Hu §8.1, now with only a past $O\to V\to T$ as in Part 3. Drop pairings and distinguished shifted cells. A condition is open if realizable on arbitrarily high, arbitrarily long chains from an available start $T$ in finite tables satisfying the transport hypotheses. The empty condition is open by Part 1. This is an arithmetic predicate of fixed complexity since all finite label domains are enumerated before evaluating formula tests. Realizations restrict to initial subchains, can move their start forward, and can be acted on simultaneously. Old records still use full earlier columns, even though their fields depend only on prefixes.

For a command on existing names whose bound variables are required in its premises to be fully qualified, either select it or introduce witnesses to all its premises. Include commands with no bound variables. Numerical variables are automatically qualified in their bottom domain. This rule does not introduce names from a merely low-qualified tuple in an internal reading command. If the latter fails at some length and height, any sufficiently long realization must satisfy the command after that many edges plus one. Otherwise compression transports the required initial segment to witness the failed extension. This yields an open extension in the first alternative. For comprehension with parameters and a positive cell take the current first edge for $O\to V$, then advance by the uniform cost from Part 3. This supplies a qualified record for the requested formula. Process the requests in a fair arithmetic enumeration using least open extensions. As in Hu §8.1, induction supplies each finite history and every internally finite list of selected requirements has common realizations of arbitrary length and height. No externally infinite set of choices is used.

A command is therefore selected exactly when no named tuple witnesses all premises. Opposite signs and both rejections close by the signed calculus. Hence precisely one sign of each formula is selected. The two-command definitions give the ordinary truth clauses. One may take interchangeability in the three positions of $R$ at equal cell as equality of labels, requiring equal numerical values at bottom. This relation is definable by formulas in the original equality-free label language. It is a congruence by the truth clauses and the equality of equal bottom labels in common realizations. The selected signs then give satisfaction for the quotient by the substitution induction of Hu §8.2, with no pairing step.

The resulting structure $\mathcal H$ has directed cells with common strict upper cells by the two-edge argument. For all formula codes with parameters it satisfies the following schema.
$$
  \forall c>0\ \exists Z\ \big(\operatorname{cell}(Z)=c\
       \land\ \forall x,y\ [R(Z,x,y)\leftrightarrow
               (x<c\land y<c\land\varphi(x,y))]\big).
$$
Here $x<c$ refers to the cell. Indeed select the record of Part 3. An opposite pair of signs on named inputs cannot persist in a common realization. This gives all pairs, even when the arguments were named after the record.

Arithmetic at bottom satisfies induction for all auxiliary formulas, by Hu Lemma 8.2. For clarity, if the base, the rejection of $a_n$ and the command denying a failed successor step hold, use one common realization. There are $n$ shorter edges out of its truncated first column by the support argument. Lower the rejected subscript once per edge by extending the last coordinate of the rejection by one position. An instance of the preceding positive sign after any permitted action would contradict the transported successor command. This gives the enlarged rejection and it passes to the next column at its ordinary rank. At the end the rejection of $a_0$ conflicts with the base. The height was chosen to cover these tests, independently of the value of $n$. The same short-chain lemma yields existence of successors. The numerical operations are total by induction on the second argument. Bounded truth agrees with the ordinary predicates by the common-realization and initial-segment argument of that lemma. Thus the selected bottom arithmetic cannot satisfy the assumed false halting assertion.

## 5. From labels to Zermelo sets

Use Hu §9.1 directly in $\mathcal H$ rather than in one of its initial segments. Put $x\mathrel{\epsilon}X$ when $R(X,0,x)$ holds, or when both are bottom numbers and $x<X$. Write $X^\circ$ for this row of members. At any positive cell $c$ we can form the exact row of all labels below $c$, which is transitive. Any finite list is contained in one such row. By directedness and comprehension we have all definable subrows and binary relation codes on the square of any row. No pairing of sets is needed to form those codes.

Call a label well-founded if it is in no nonempty coded row all of whose elements have a member in that row. This holds precisely when all its members are well-founded. The reverse implication uses the definition, and the forward one uses adjoining the parent to a bad row. Every nonempty definable class of well-founded labels has a minimal point, by restriction to a transitive row containing one point. Identify labels by existence of a coded bisimulation matching members both ways. Diagonals, inverses and composition are available by coding on a common transitive row. Two labels are equivalent exactly when they have the same classes of members, since the existing equivalence restricted to a common transitive row, augmented by the proposed pair, is itself a definable bisimulation in that case. Minimality gives invariance of well-foundedness. Quotient the well-founded points by this relation. All this uses fixed formulas as in Hu §9.1.

Extensionality and Foundation follow from matching and minimality. Pairing, Empty Set, Union and full Separation use definable rows under a common upper cell and the member criterion. The class of all bottom numbers is coded at any positive cell. Every bottom number is well-founded by induction, and distinct bottom numbers represent distinct classes since strict inequality gives membership. Their set is inductive and contained in every inductive set by the same bottom induction. It represents exactly the natural numbers and their usual arithmetic by the ordinary recursion equations.

For **Power Set** fix a well-founded $x$ and one cell $c$ strictly above its cell. Every subset $[z]$ of $[x]$ has a representative at **that very cell** by comprehension on $x^\circ$ with the predicate “equivalent to some member of $z$”. That representative is well-founded, with exactly the required member classes. At a higher cell collect all well-founded representatives in cell $c$ whose classes are subsets of $[x]$. This is a definable row of well-founded points and hence represents the power set. This use of unrestricted comprehension in $\mathcal H$ needs no elementary inclusion of segments.

The interpretation verifies every supplied axiom code of $Z$. Induction on proof lines in PA now contradicts the false halting assertion. The signature and proof translation for arithmetic can be taken exactly as in Hu §§2.3 and 9.3 at the identification of the bottom numbers. This is the proposed uniform reflection argument for Zermelo set theory. There is no claim that it has been formally checked. The main proof obligations worth external audit are the slot calculations in Part 3 and the uniform arithmetization of the construction of arithmetic satisfaction in Part 4.


## 6. Recovering Replacement with one pair of columns

### A. Retaining just one pair

Heights and lengths may be arbitrarily large simultaneously, with height at least six. As in Part 2, $B$ is the base column and admissible actions in $M$ fix all levels through $B_H$. We retain an available column $O$, a positive cell $c$ eligible there, and a row $P\in M$ satisfying
$$
 \operatorname{Fix}(P,p_c),\qquad d=Pc>c.
$$
The column $PO$ is visible. There is an available chain $T=T^0\to\dots\to T^\ell$ with
$$
                         O\to T,\qquad PO\to T.
$$
Consequently both cells are eligible at $T$. No condition is imposed on $PT$. These data persist when advancing along the chain, by composition of edges. Under an admissible simultaneous action $J$ preserving the chain, replace $P$ by $J\triangleright P$. Both earlier columns survive since both precede $T$, and transport preserves the equations and fixation.

**Construction.** Allow $p_c=a_c$ in the cell definition, with the changes justified in B. Initially take a marked column $S=B$ and construct an ordinary chain
$$
 S\to U^0\to\cdots\to U^\ell
$$
by Part 1. Choose the next fresh edge $S\to PS$ with first image $b$ above the *entire* chain. In Q, $P=D_H\triangleright A$ and $D_H b=b$, so
$$
                     P^2 b=D_H A^2 b=D_H d_{\rm mark}<s.
$$
Here $d_{\rm mark}$ is the third image of the initial critical level under $A$. For F one only needs visibility for $x<b$. With $A(S_0)=b$, $A b=d_{\rm mark}$ and $A i<e_{\rm mark}$ for $i<d_{\rm mark}$, one has $A^2x<e_{\rm mark}$ for $x<b$. As $D_H$ fixes $x$ and takes every input below $e_{\rm mark}$ to a level strictly below $N_1$, the same calculation gives $P^2x=D_H A^2x<s$ with the required bound.

Put
$$
 O=PS,\qquad V=PU^0,\qquad T^i=P^2 U^i.
$$
There is an edge $O\to V$ by simultaneous action. Compose it with $S\to O$ to get $S\to V$, and act by $P$ to get $O\to T^0$. Acting by $P^2$ on the ordinary chain gives $PO\to T^0\to\cdots\to T^\ell$. Take $c$ to have $p_c=S_0$ and six coordinates $S_0,\ldots,S_5$. The position-six witness of $S\to O$ gives eligibility at $O$. Also $c<Pc$, since $S_H<O_0$, and $P$ fixes below $S_0$.

At this stage $S$ is still the base, so the positive-cell and admissibility requirements relative to $B$ have yet to be met. Choose one more fresh edge $B\to LB$ whose first image lies above all coordinates used so far. Transport **the entire construction** by $L$, changing $P$ to $L\triangleright P$ and $S$ to $LB$. The new $S$ is available, $p_c>B_H$, and the new row fixes below $p_c$, hence belongs to $M$. All required edges and equations hold by transport. Further such steps can provide any prescribed numerical admission bound. For an old chain of $\ell+1$ edges, one paired step and one final transport, the total is at most $H+1+(\ell+3)(2H+4)$ marks. Each further prepending costs $2H+4$.

### B. The endpoint of a cell

Allow $B_H<p_c\le a_c=A^c_0<\cdots<A^c_5<t$. Keep $x<c$ meaning that $x$ is bottom or the top of its cell is strictly below $p_c$. The endpoint case lets us use the initial six coordinates of $S$ in A. It requires two changes to the ordinary argument.

1. Require the implication in Hu (6.2) only on inputs below the **old** cell. For $\operatorname{Fix}(L,a_c)$ this is a subset of the inputs below $Lc$. In the application of Lemma 6.1 to a label $X$, $L$ actually fixes the whole cell of $X$. At each later slot $J$ the cells $JLc$ and $Jc$ coincide, so the restricted implication applies on their entire common lower range. Elsewhere both answers are constant. The conclusion $LX\preceq X$ is therefore unchanged. For a record, on old lower inputs the same witness substitution $W\mapsto WL$ proves this restricted rollback. It works at every common admissible time.
2. Change the first bit of a record, keeping the second bit. This avoids rolling back $D_1=KL_0$ across a possible increase of the input range.

Write $A=A^c$ and $r(\lambda)=V_b$ for the top of the stored source in Part 3. Take
$$
 L_0=[x,y<c\,;\ R^+,R^-],\qquad
 D_2=[x,y<c\,;\ KR^+,KR^-],
$$
including low qualification of each bound label. A storage witness at $v$ is $W\in M$ with $\operatorname{Fix}(W,a_c)$ and $r(\lambda)<WA_0<\cdots<WA_5<v$. Use these bits.

* $S_1$ holds if some storage witness has a pair of low-qualified inputs below $c$ at $WA$ with both readings true for $\lambda$.
* $S_2$ holds if some storage witness has $D_2$ for $\lambda$ at $WA$.

These are determined by readings and lower labels only, extend in time, and transport under $J$ using $J\triangleright W$. If $J$ fixes below the current time, the source fields are unchanged up to extension and the same holds at further slots by the Part 3 identities. Thus the slot rules hold. For the second bit, $D_2(L\lambda)\Rightarrow D_2(\lambda)$ at any common admissible prefix when $\operatorname{Fix}(L,a_c)$. Indeed a failure on the old source uses a pair below the old cell after some action $J$. At that prefix the new source is obtained from the old one using $J\triangleright L$, fixing below $Ja_c$. Each rejection on the old source implies the corresponding rejection on the new one, by restricted rollback even after another action. The pair still lies below the new cell. Hence the same failure works there.

If $E_c(T)$ and $r(\lambda)<T_0$, take the eligibility witness $Q$. Actual simultaneous readings for low-qualified lower inputs at $T$ store $S_1$ after one edge, and $D_2$ at $T$ stores $S_2$ after one edge. Conversely storage of $S_2$ at $T_0$ contradicts $KD_2$ at $T$, by the preceding rollback and the original argument of Hu Lemma 7.2. For $S_1$ the precise conclusion is
$$
                              S_1(T_0)\ \Longrightarrow\ \neg L_0(T).
$$
Indeed $QWA_5<QT_0\le QT_5\le T_6<s$. Transport the stored pair and both readings by $Q$ to $QWA$. The pair is still below the old $c$ since $Q$ fixes below $a_c\ge p_c$. Roll back the readings from $Q\lambda$ to $\lambda$ on just that pair. Now $I=Q\triangleright W$ fixes below $T_0$ and sends $T_j$ to $QWA_j$ through position five. Its action on the source is extension. This contradicts $L_0(T)$ at the allowed action $I$.

For the enumeration check, actual simultaneous readings on fully qualified inputs with a successor force $S_1$ there, contradicting the passed $KS_1$. Simultaneous rejections on fully qualified inputs imply $KD_2$ by covariance of both rejections, contradicting $S_2$. As before, $L_0,D_2,E_c$ give full qualification within two edges. Apply compression once to the immediate closure of $L_0,E_c,S_1$ on full columns to get $KS_1$. The comparisons in Part 3 do not require $p_c<a_c$. Both proofs fix the inputs strictly below $p_c$.

### C. Comparing signs between two initial segments

Relativize all label and cell quantifiers of a formula $\phi(\vec y)$ to cells strictly below a positive cell $c$, and write $\phi_c$ for the result. For now the language has no equality on arbitrary labels. Take fully qualified parameters $\vec y$ below $c$. For each sign $\epsilon$ the following premises close in a uniformly bounded length in the family of A.
$$
          D^\epsilon_{\phi_c}(\vec y),\qquad
          D^{-\epsilon}_{\phi_d}(\vec y).
$$
The argument works for any finite tuple. More generally it works for an arbitrary fixed formula $\theta(t,\vec y)$ with a distinguished cell parameter $t$ evaluated at $c$ and at $d$, with all other free parameters below $c$. Only the distinguished parameter is changed between the two assertions. Comparison is componentwise, with equality on cell variables and bottom numbers.

First work at $d$ alone. The second premise implies in a bounded number of edges the command
$$
 \mathscr C(\vec y,d)
   =[\vec v,\vec z\,;\ G_{\vec v},G_{\vec z},
               \vec y\preceq\vec v\succeq\vec z,
               D^\epsilon_{\phi_d}(\vec z)].
$$
Indeed an instance would give both signs at $\vec v$ by monotonicity, contradicting complementarity after boundedly many edges. Use compression to abstract $\vec v,\vec z$. All the retained data of A are independent of these fresh variables. Advancing the start to obtain the command retains the first premise.

Write $T$ for this new start. Take $r$ strictly above six, the ranks of the signs and the rank of $\mathscr C$. Use a position-$r$ witness $Q$ of $O\to T$. Then $QT_{r-1}\le T_r$, $Q$ fixes the whole of $c$, and $Q$ fixes the cells of all the old arguments. Set $I=Q\triangleright P$. The key identities are
$$
     Ic=Qd,\qquad \operatorname{Fix}(I,p_c),\qquad
     IT_j=QP O_j\quad(j<r).
$$
The first follows from $Qc=c$, the second from $Qp_c=p_c$, and the last from $QO_j=T_j$. All these coordinates are visible since $(PO)_H<T_0$.

Transport the first sign and qualification of $\vec y$ by $I$. They hold on the prefix of $QPO$ for $I\vec y$ with cutoff $Qd$. Pass them along the prefixes of the transported edge $QPO\to QT$. At position $k<r$ a witness is $Q\triangleright D$ for the position-$k$ witness $D$ of $PO\to T$. The required values are bounded by $QT_k$, so there is no assumption of visibility through $QT_H$. We now have
$$
           G_{I\vec y},\qquad D^\epsilon_{\phi_{Qd}}(I\vec y)
$$
at $QT$. At the same prefix the tuple $\vec y$ itself is fully qualified by action of $Q\triangleright Q$. Indeed that action fixes below $T_0$ and takes $T_j$ to $QT_j$ for $j<r$. The original tuple has only been extended. Hu Lemma 6.1 gives
$$
                    Q\vec y\preceq\vec y\succeq I\vec y.
$$
For the second comparison apply the lemma at $IT_0$ and extend to $QT_0$. Here $IT_0=Q(PO)_0<QT_0$. Each action fixes all the input cells. Thus $\vec v=\vec y$ and $\vec z=I\vec y$ violate the image $\mathscr C(Q\vec y,Qd)$ at the identity action. This proves closure, without synchronizing any of the later edges.

### D. Collection and ZF

Use Part 4, retaining the family of A in every condition and naming its two distinguished cells from the outset. In particular take common realizations including the full qualifications and comparison constraints on any parameters as well as the two cells. The family is nonempty at arbitrary heights and lengths, closed under simultaneous actions and advancement, and independent of all subsequent fresh parameters. These are precisely the conditions needed for compression and the construction of the selected signs. Comprehension in $\mathcal H$ is still the unrestricted assertion of Part 4.

Write $\mathcal B_c,\mathcal B_d$ for the restrictions to cells below $c,d$ and their associated labels. Work first on names, with cell equality and numerical equality but no general label equality. The truth clauses applied to the two relativizations and C give
$$
                             \mathcal B_c\prec\mathcal B_d.
$$
This means agreement on every formula code with parameters in $\mathcal B_c$. For label equality take the same interchangeability formula as in Part 4, in the full structure. First relativize the quantifiers of the desired formula to the indicated segment. Then expand equality into the global interchangeability formula, leaving the latter's internal quantifiers unrestricted. This gives a formula $\theta(t,\vec y)$ covered by C. Consequently the conclusion is elementary inclusion with the equality already used in $\mathcal H$. The smaller segment is transitive for $\epsilon$ because a member of an old label lies in a lower cell or both labels are bottom.

The smaller segment has a common strict upper cell for each finite list of cells. The larger segment has $c$ as such an upper bound for the given list, so existence reflects. At any positive cell strictly below $c$, full comprehension in $\mathcal H$ applied to a formula relativized to $\mathcal B_c$ gives the same definable relation on lower inputs inside $\mathcal B_c$, with the recording label itself in $\mathcal B_c$. Use the formula for equality just described whenever translating a quotient formula. Bottom arithmetic and induction are inherited by relativizing auxiliary formulas. Thus the entirety of Part 5 applies to $\mathcal B_c$, including its direct power-set argument.

The extra assertion is **collection in the label language**. If in $\mathcal B_c$
$$
                      \forall x\mathrel\epsilon s\;\exists y\ \psi(x,y)
$$
with arbitrary old parameters, then there is a label $u$ in $\mathcal B_c$ with
$$
                \forall x\mathrel\epsilon s\;\exists y\mathrel\epsilon u\ \psi(x,y).
$$
In fact comprehension at $c$ in $\mathcal H$ gives a label $U$ in $\mathcal B_d$ whose row consists of exactly the labels of $\mathcal B_c$. Every member of $s$ in the larger segment is old. For each, its old witness belongs to $U$, and the formula on these old arguments remains true by elementarity. Thus $U$ suffices as a collecting row in the larger segment. Reflect existence of a collecting row back to the smaller segment.

For a set-theoretic formula with a witness on every member of $[s]$, apply the preceding schema to the translated formula including well-foundedness of the output. Restrict the collecting row by comprehension to the actual well-founded outputs on members of $s$. This row is well-founded by the member criterion and its equivalence class collects precisely the corresponding outputs. For functional formulas it gives Replacement. This uses no interpretation of the larger segment as a model of sets.

We obtain ZF with the same bottom arithmetic. As in Part 4 all the relative formulas and compression bounds are computed in PA by induction on codes. Induction on a supplied proof now gives the proposed $\Sigma_1$ reflection argument. The claim concerns ZF. No choice principle or global elementary embedding has been extracted in this step.


## 7. Using the two cutoffs as parameters

**Additional proposed lower bound.** Write $T$ for ZFC plus “for every ordinal there is a larger Mahlo cardinal”. Here a Mahlo cardinal is strongly inaccessible and the strongly inaccessible cardinals below it meet every closed unbounded subset. I propose that the same argument gives
$$
     \mathrm{PA}+F\ \vdash\ \mathrm{RFN}_{\Sigma^0_1}(T),
$$
and likewise for Q. This section is a further argument to audit. It uses more than the isolated assertion that one segment is elementary in another.

### A. What agrees in the surrounding structure

In 6C the proof for the relativized formula actually proves
$$
 \mathcal H\models \theta(c,\vec y)\ \longleftrightarrow\
                        \theta(d,\vec y)
                 \qquad(\vec y\in\mathcal B_c) .             \tag{*}
$$
Here $\theta$ can quantify over **all** of $\mathcal H$. Indeed form the denial command directly with $\theta(d,\vec z)$, transport the sign of $\theta(c,\vec y)$ by $I$, and use $Ic=Qd$ exactly as before. No other feature of the syntax of the two formulas entered 6C. The parameters other than the distinguished cell must be old. In particular, this does not let us fix $d$ as a further parameter.

Write $V$ for the interpreted set universe of Part 5 in $\mathcal H$ and $N_i$ for the set interpretation in $\mathcal B_i$, $i=c,d$. Work internally with these interpretations throughout. There is no external assumption of well-foundedness. The following facts justify using ordinals and sets in $(*)$.

1. Both segments are directed. This was proved for the smaller one in 6D and transfers to the larger by elementarity. Consequently both have the following coding property. Any relation definable in $\mathcal H$ with arbitrary parameters on the square of an old row can be coded inside the segment. Use ambient comprehension at a higher cell still in the segment. The analogous assertion holds for subsets of a row.
2. On the segment's labels, well-foundedness and bisimilarity agree with their ambient versions. For example, intersect an ambient bad row with an old transitive row containing the point at issue. Transitivity preserves a witness below each point of the intersection. Recode the intersection by 1. For bisimilarity, restrict an ambient bisimulation to the square of a transitive row containing both points. The matches stay in that row. Conversely the old codes work in the ambient structure because the old rows have no additional members. The common label equality from 6D is used throughout.
3. Thus $N_i$ is transitive in $V$, and is itself represented by a set there. At cell $i$ take a row of all the ambient well-founded labels below $i$. It is well-founded by the member criterion. In particular $N_c$ is a set of $N_d$ since $c<d$. We have $N_c\prec N_d$ by the uniform interpretation of 6D. Both satisfy ZF. The ambient $V$ need only have Zermelo theory. All three use the same natural numbers.
4. Every ambient subset of a set of $N_i$ belongs to $N_i$. For an old representative $x$, recode the subclass of $x^\circ$ whose members represent classes in the proposed subset. Use 1, 2 and the member criterion. This is stronger than agreement on a few designated subsets.

Let $\kappa=\operatorname{Ord}\cap N_c$ and $\lambda=\operatorname{Ord}\cap N_d$. They are ordinals of $V$ and $\omega<\kappa<\lambda$. Indeed the smaller is a set in $N_d$, and the ordinals of either transitive model form an initial segment. From $(*)$ and the uniform definition of $N_i$ from $i$ we have
$$
 V\models \varphi(\kappa,\vec a)\ \longleftrightarrow\
                    \varphi(\lambda,\vec a)
                  \qquad(\vec a\in N_c).                       \tag{**}
$$
Translate the formula into the ambient label language, representing each old parameter by an old label. The only other parameter used to specify the ordinal is the distinguished cell. In particular neither $N_d$ nor $\lambda$ is a parameter of the defining formula on the left.

### B. Choosing a constructible witness without assuming Replacement in V

We will need a uniform, parameter-free way to select a constructible witness in $V$. Use a description-based variant of the [canonical order on constructible levels][Jech]. Do not assume that $V$ has the whole constructible hierarchy through every ordinal. Say that an object is **certified** if it occurs in an initial sequence of constructible levels which exists as a set in $V$, with the data below.

* Start at the empty set, take definable subsets with finite parameters at successors, and take unions at limits. Include satisfaction relations for the set structures used at successors, with the usual clauses on all formula codes and assignments.
* Include the coherent well-orders, keeping the previous stage first and ordering new elements by their least defining code with parameters in the previous order. Fix the coding once, ordering by formula number and then lexicographically on the fixed finite parameter tuples. Take the union of the orders at limits. Require each supplied order to be a well-order of its stage.

All checks are fixed first-order conditions. Two such sequences agree on overlaps in $V$. Use the least possible disagreement, with uniqueness of satisfaction by induction on formula complexity at a successor. This induction uses Separation and the supplied domains of finite assignments. They can be checked as all functions of an indicated finite length into the indicated stage. Products and their subsets exist in Zermelo theory. If there is a certified witness for a definable property, choose the least stage containing any witness and then its first witness in that stage order. To see existence, start from one certificate and use Separation on its indices, then on the chosen level. Agreement on overlaps makes the answer independent of that starting certificate. The definition itself mentions no choice of a particular sequence.

Every element of the constructible universe **of $N_d$** is certified in $V$. In $N_d$ use ZF to construct the relevant set-length sequence with all its data. It is still a valid sequence in $V$. All finite assignments agree by item 4 of A, applied to products of the domain and stage, and the satisfaction clauses are absolute. Its well-orders remain well-orders by 4, or by their old ordinal isomorphisms. This is the only direction of comparison of constructible hierarchies that is needed.

### C. Why the smaller height is inaccessible in the inner model

Use the following fixed predicate $\operatorname{Bad}(\tau)$ on ordinals in $V$. At least one of the following holds.

* $\tau\le\omega$.
* For some $\alpha<\tau$ there is a certified cofinal map $\alpha\to\tau$.
* For some $\alpha<\tau$ there is a certified injection $\tau\to\mathcal P(\alpha)$.

Cofinal means every ordinal below $\tau$ is less than or equal to some value. For the injection only require each value to be a subset of $\alpha$ and distinct inputs to have distinct values. Both tests on a given map are absolute here. In any model of ZFC every ordinal that is not strongly inaccessible admits one of these three obstructions with “certified” omitted. A non-cardinal admits a bijection from a smaller ordinal, and Choice turns failure of the strong limit property into the indicated injection. Thus for $\tau\in N_d$, failure of strong inaccessibility in $L^{N_d}$ implies $\operatorname{Bad}(\tau)$ in $V$, by B.

**No certified short cofinal map into $\kappa$.** Suppose there were one with domain $\alpha<\kappa$. Choose the first such map $f$ by B. The definition uses just $\kappa,\alpha$. By $(**)$ there is a corresponding first map $g:\alpha\to\lambda$. For each $\xi<\alpha$, the ordinal $\eta=f(\xi)$ is below $\kappa$. Apply $(**)$ to “the first such map takes $\xi$ to $\eta$” with old parameters $\alpha,\xi,\eta$. This gives $g(\xi)=\eta$. Hence the entire range of $g$ is below $\kappa$, contradicting cofinality in $\lambda$. This does not assert that every function in $V$ is constructible.

**No injection from $\kappa$ into a smaller power set, even in $V$.** If $f:\kappa\to\mathcal P(\alpha)$ were injective for $\alpha<\kappa$, the ambient power set of $\alpha$ would itself be in $N_c$ by A4 and Power Set in $N_c$. The range of $f$ and its order transported from $\kappa$ are subsets of that power set and its square respectively. They belong to $N_c$, again by A4. They can be formed by Separation in $V$. The order is a well-order also in $N_c$. ZF there supplies an isomorphism to some ordinal $\delta<\kappa$. In $V$ the same order would have types both $\delta$ and $\kappa$, impossible by uniqueness of ordinal order types. Only comparison of the two supplied isomorphisms takes place in $V$.

Together these facts give $\neg\operatorname{Bad}(\kappa)$ in $V$, hence $\kappa$ is strongly inaccessible in $L^{N_d}$. The direction of the implication involving $\operatorname{Bad}$ matters. There is no assumption that every certified witness already occurs in $L^{N_d}$.

### D. The club argument

Suppose $L^{N_d}$ has a closed unbounded $C\subseteq\kappa$ containing no strongly inaccessible cardinal. This particular $C$ is certified in $V$, is still closed unbounded there by the ordinal definition, and all its members satisfy $\operatorname{Bad}$ in $V$. For an ordinal $\tau$ consider in $V$ the fixed definition
$$
 C_\tau=\text{the first certified club in }\tau
             \text{ all of whose elements satisfy }\operatorname{Bad}.
$$
This is a partial definition by B. The supposed counterexample ensures $C_\kappa$ exists. It need not equal the original $C$. By $(**)$, $C_\lambda$ exists. For every $\xi<\kappa$, another application of $(**)$ with the single old parameter $\xi$ shows
$$
                    \xi\in C_\kappa\quad\longleftrightarrow\quad
                    \xi\in C_\lambda .
$$
Consequently $\kappa$ is a limit point of $C_\lambda$ strictly below $\lambda$. Closure forces $\kappa\in C_\lambda$. This contradicts $\neg\operatorname{Bad}(\kappa)$ in the very same ambient $V$. Thus $L^{N_d}$ sees $\kappa$ as Mahlo.

This use of a fixed ambient failure predicate avoids an absoluteness assumption about stationarity. We transfer the membership answers for the canonically chosen club. We never claim that an arbitrary stationary set is still stationary in a larger universe.

### E. Why this gives a proper class and an arithmetic bound

Relativizing formulas to the definable constructible class gives $L^{N_c}\prec L^{N_d}$ from $N_c\prec N_d$. Constructible levels agree below $\kappa$ by the same initial-sequence argument as in B. For each ordinal $\alpha$ of $N_c$, the larger constructible universe has a Mahlo cardinal above $\alpha$, namely $\kappa$. Reflect that existence statement with parameter $\alpha$. Thus $L^{N_c}$ satisfies “for every ordinal there is a larger Mahlo cardinal”.

This is the proposed interpretation for $T$. Use the [ordinary constructibility proof][L] in $N_c$ for the ZFC axioms. For scheme instances the proof templates relativize the supplied matrix and apply reflection for its finite list of subformulas in $L$. These are syntactic operations, formalizable by induction on formula and proof codes as in the transfer from ZF to ZFC. The additional assertion about Mahlos is a single fixed sentence justified above. The bottom numbers and the fixed arithmetic computation predicate are unchanged in $L^{N_c}$. Applying Part 4 to a purported proof in $T$ of a false halting assertion therefore gives the stated draft reflection implication.

In this reasoning $N_c$ and $N_d$ satisfy the required axiom codes in the **external arithmetic satisfaction construction** of Part 4. We do not assume that $V$ can assert, with its own quantifier over all internal proof codes, that a given set satisfies all of ZF. In particular, the internal uses of ZF in A–D require only fixed instances. The uniform step for arbitrary proof codes belongs to the arithmetic argument in E.

## 8. What to audit first

* **Finite construction.** Check the bounds at $x<b$, especially at the gap between $S_H$ and $b$. Check the final transport away from the numerical base. No unconditional third visible iterate of $P$ is used.
* **Labels and truth.** The two proofs use different first bits. In the endpoint version check the restricted rollback of both readings on old inputs and the reversal for $D_2$ at every further slot. Check closure under compression when past columns and the distinguished pair are retained. The final comparison in 6C uses only visible prefixes. One cannot silently transport a full column if its last point has saturated.
* **Uniformity.** To claim reflection over PA, the bounds, finite enumerations and proof translations must work uniformly on internally coded formulas and proofs. The arguments use the finite arithmetization of [Hu][hu]. This extension has not been formalized.
* **Program fit.** The original triple condition P admits a [primitive recursive construction][old]. F makes one of those trajectories work right up to the predecessor of its last image. The extra interval lets us copy a whole earlier chain twice. Laver's unbounded single orbit plays no role in this construction. The closest comparisons are [Hu][hu], the [Zermelo predecessor][hz], [Dougherty's critical-point arguments][dougherty], and [Van Name on Laver-like algebras][vn]. Priority of the finite question and of this adaptation remains open.
* **Calibration.** The previous draft derives Q and hence F from one 2-huge cardinal. That proof needs a separate audit. Combined with the LT calibration in [Hu][hu] and the relevant consistency hypothesis, it would put these principles strictly below LT. The present argument alone proves no such separation. It also gives no implication in the reverse direction from arithmetic soundness to F, and no separation of F from Q or G.

* **Mahlo step.** The main additional risk is confusing truth in $V$ with truth in one of the two smaller set universes. The proof needs an ambient definition referring only to one distinguished ordinal and old parameters. Allowing the larger segment as a parameter in the definition of the smaller ordinal's club would invalidate the comparison.

**Related open direction.** Try to extend the comparison to labels in cell $c$ itself. A label $x$ may be named much later than $O$. Retain an earlier fully qualified label $\bar x$ at $O$ with $x\preceq\bar x$ at $T$ and name an image extending $P\bar x$. To update $O$ for a new name, choose a late column $F'$ and a high-position witness $Q$ of $O\to F'$. Transport the earlier part of the chain by $Q$, use $QO$ as the new anchor, and replace $P$ by $Q\triangleright P$. The anchor and $F'$ coincide through the chosen prefix, which suffices for qualification. The issue is proving simultaneous pairing for all later names and extracting a useful internal graph. An external action alone would not supply a measure. This suggestion plays no role in the Mahlo argument.

**Decision — continue with F.** The most valuable next step is independent verification of Part 6 together with the modified enumeration of Part 3. If the bound survives, ask whether the same two-copy argument is available from the single extra input of G. For Part 7 independently check $(**)$, downward coding of all ambient subsets and the absolute certification of constructible witnesses. The first open calibration question is how far above this lower bound the principle lies. The older upper argument is still far away.

[guide]: ../../../../method/criteria.md
[hu]: https://hexagonmath.org/pdf/2612.03816v1
[hz]: https://github.com/hzyhhzy/laver-table-results/blob/1b316bdb/zermelo/proof.md
[L]: https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf#page=86
[old]: ../../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[dougherty]: https://arxiv.org/pdf/math/9205202
[vn]: https://arxiv.org/abs/1812.02761

[Jech]: https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/13-constructible_sets.pdf#page=16
