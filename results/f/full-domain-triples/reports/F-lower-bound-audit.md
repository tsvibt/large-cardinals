> **Provenance.** Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/reports/F-lower-bound-audit.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Referee report on the lower bound for full-domain triples

**Verdict.** I find

$$
 \mathrm{PA}+F\ \vdash\ \mathrm{RFN}^{\rm arith}_{\Sigma^0_1}(T_\infty)
$$

**supported on paper**, with the details below supplied. I did not find a counterexample to the endpoint repair, joint height check, copying a new label, or descent at a single assigned arity. I would request revisions before publication. In particular, the uniformity argument for formula and proof codes is too abbreviated. I give explicit proof templates below. There has been no kernel check.

I used [the audit plan][audit] L1–L6 at **c2129ecf646ee5253ff182962773ee0eeb037daa**. I verified that the Git blob hashes of these two local files match the pinned versions.

- [L, *Two copies of a chain and a proposed Mahlo lower bound*][L], especially §§1–6 and 7A, 7E. I checked the Mahlo-specific §§7B–D separately.
- [S, *Two copies and all finite degrees of subtlety*][S], §§1–8.

The finite witness for F is a table with left identity and right zero $e$, left distributivity, and the total preorder $x\le y\iff L_x^3(y)=e$. The $k$ distinct marked levels below the top must realize every increasing triple $a<b<c$ as the first three levels of some row's orbit starting at its own level. For each $a<b<c<d$ a possibly new such row must send **every** level below $c$ below $d$. The assertion quantifies over all $k$. For instance, the size-32 classical table with 1 removed has marked valuation levels $0,1,2,4$ and witnesses $17,13,3,2$ in lexicographic order as in L §1.

I use the definition of $m$-subtle in S §1 and [Friedman §1, pp. 3–5][sub]. Write $P(\delta)$ for the single formula asserting that $\delta$ is an uncountable limit ordinal and for every $m\in\omega\setminus\{0\}$, every $m$-list on $\delta$ admits a homogeneous $(m+1)$-element subset of every club in $\delta$. The axiom of $T_\infty$ over ZFC is $\forall\alpha\in\mathrm{Ord}\ \exists\delta>\alpha\ P(\delta)$.

## Revisions that matter

| Location | Risk and resolution |
|---|---|
| L §3, lines 123–140 | Both reading commands use visibility of the query coordinate $t_2$, even if a sign has smaller natural rank. Write $Jt_2<s$ explicitly, as in [Hu (7.1)][Hu]. |
| L §6B and S §2, lines 56–60 | At each height the last label test assumes all three labels $X,x,y$ fully qualified, including the recording label. This follows from [Hu §6.1][Hu]. Reading “inputs” as only $x,y$ would leave the proof without $E_{\mathrm{cell}(X)},KS_1(X),S_2(X)$. |
| S §7, lines 221–227 | Include the literal cell test $\mathrm{cell}(x)=c$, bottom sorts, and the entire numerical graph computation including numerals in the selected finite list. These follow from the choice of names. They cannot be inferred by splitting a signed conjunction at a finite prefix. |
| L §§4, 7E and S §8 | The constructibility and soundness appeals need a uniform code transformation. The section on proof codes below gives one. |

No additional finite rule is needed. Hu's Theorem 5.1 assumes a synchronized shift. The local lemmas used here have weaker hypotheses.

## L1. Finite action, edge and two copies

**Checked on paper, L §1 and §6A.** For exponent $r$, put $U_x=L_x^r$. Reflexivity and distributivity give $U_xx=e$, $U_xL_x=L_{U_xx}U_x=U_x$, $U_x^2=U_x$. For an endomorphism $D$, $DU_x=U_{Dx}D$. Thus $x\le y$ iff $U_xU_y=U_x$, evaluating at $y$ for the reverse implication. Endomorphisms preserving $e$ preserve ties. If $x<y$, $w=U_yx\ne e$ is fixed by $U_y$, so $w<y$. Then $U_w=U_wU_y=U_yU_x$ and $U_xU_y=U_x$ give $U_wx=U_xw=e$. Hence $w$ ties with $x$, and $Dx\ne e$ implies $U_{Dy}Dx=Dw\ne e$. This establishes strict increase up to saturation. The top is a singleton since $U_e$ is the identity. Extensivity follows on the finite chain. In particular $U_y$ cuts at $\delta(y)$ on levels, and $L_y$ fixes below and raises from there up to saturation.

For a word $K=L_{v_1}\cdots L_{v_q}$ and a chosen word for $J$, use $J\triangleright K=L_{Jv_1}\cdots L_{Jv_q}$. Then $(J\triangleright K)J=JK$. If $K$ fixes below $a$, extensivity forces every factor to do so. Their transported levels are at least $Ja$. Use a finite monoid of level maps, with any chosen representative word for each map. No identity comparing two arbitrary spellings of application occurs in the modified records.

Write $S\to T$ for the edge of L §1. Under action $J$ replace each position witness $P$ by $J\triangleright P$. To compose with $T\to V$, use $Q\triangleright P$ for the second witness $Q$ at the same position. $Q$ fixes $S$. The last inequality uses $QPT_{r-1}\le QT_r<QV_{r-1}\le V_r$.

For $H\ge6$, the fresh-edge count is exactly $2H+4$ above the old bound $w$, in the order

$$
 b<t<c<d<M_H<N_H<\dots<M_1<N_1 .
$$

With $A:S_0\to b\to c$ from the quadruple, $A^2i<d$ follows for **all** $i<b$ from $Ai<c$. For $Z_i:S_i\to b\to t$ and $Y_i:c\to M_i\to N_i$, the row $R_i=Y_i*(A*Z_i)$ begins at $AS_i$, maps it to $M_i$, then maps $M_i$ to $Y_i(At)<N_i$. The spare $b<t<c$ matters. The bound $At<d$ is a further use of the interval condition. $R_i$ fixes the original column and the earlier $AS_j$.

For $D_i=R_1\cdots R_i$, the rightmost factor acts first, taking inputs up to $M_i$ below $N_i<M_{i-1}$ for $i>1$. Thus $D_i$ is visible through $d$ and, for $i<H$, through $M_{i+1}$. Set $T_i=D_iAS_i$. Then $P_i=D_i\triangleright A$ sends $S_j$ to $T_j$ for $j\le i$ and $P_iT_i=D_iA^2S_i<D_iM_{i+1}=T_{i+1}$ for $i<H$. Since $D_H$ fixes through $b$, $P_H^2x=D_HA^2x<N_1$ for every $x<b$. No image need be marked. Apply this to the old chain and prepend the new edge at the original base. The bound $H+1+L(2H+4)$ follows by induction on the number $L$ of edges.

For the paired seed start with $S=B\to U^0\to\cdots\to U^\ell$, then use the next fresh $P$. Set $O=PS,\ T^j=P^2U^j$. Acting on $S\to PU^0$, obtained by composition through $O$, gives $O\to T^0$. Acting twice on the first original edge gives $PO\to T^0$. The cell with $p_c=a_c=S_0$ is eligible at $O$ by position six and $Pc>c$. One further fresh action $L$ on the entire picture, changing $P$ to $L\triangleright P$, moves $p_c$ above $B_H$. The resulting $P$ fixes below the new $p_c$. This costs at most $H+1+(\ell+3)(2H+4)$ marks. Subsequently $P$ acts on $c,O$, and labels at $O_0$, or through $Q\triangleright P$ on a prefix from $QO$. The calculation never calls for $PT$.

## L2. Prefixes, endpoint and joint heights

**Checked on paper, L §§2–3 and 6B, S §2, against [Hu §§5.1–7.3, pp. 11–21][Hu].** Keep the actions $M$ fixing through $B_H$. On a prefix $T$, a rank $r$ test is covariant under $J$ with $JT_r<s$ and persists under raising the last coordinate alone. At rank zero parameters extend. A command of rank $r=1+\max\operatorname{rk}\Delta$ prohibits an instance of $\Delta$ on any such image. Write $KA$ for the one-premise unbound command.

The two ingredients of Hu Lemma 5.4 survive. On an edge $S\to T$ use the position-$r$ witness $Q$, even with $S_r$ increased to $w<T_0$, since $Qw<QT_0\le T_r$. If a command fails after $m+1$ edges at $E$ by $J$, take the position-$r$ witness $Q$ from the start to $E$. For the penultimate column $D$ at height $a$,

$$
 JQD_a<JQE_0\le JQE_{r-1}\le JE_r<s.
$$

The first $m$ edges survive $JQ$, and the new start agrees with $JE$ through index $r-1$. Slots agree since $Q$ acts by extension on old parameters. Earlier columns are below the starting time. Edges to the start compose when advancing. The fresh variables must be absent from the retained data. These are all the extra conditions on compression used here.

### Enumeration and slots

For each table enumerate at decreasing time and, within a time, in increasing order of the top of a positive cell. Bottom labels are the numbers present. A candidate consists of two bits, two tables on lower inputs and strict future slot indices. The preorder is inclusion of each reading in every slot for fixed cell, with actual equality on bottom numbers. All lower comparisons already exist. A slot at the same time acts as the identity on the candidate because $Jt=t$ fixes through $t$. For rejections the only current-time lookups are the candidate's own fields or earlier cells. The last filter checks all available full columns and all available short columns, using **the same** slots and $M$. The latter have $U_0>B_H,\ B^-\to U$, height $h=H-1\ge7$. In either case forbid two rejections on fully qualified triples and two readings on such triples with a successor of that height. No recursion on a shorter table is involved.

For a record with data $\lambda=(O_{\le b},V_{\le b},\vec p,c)$, $r(\lambda)=V_b$, and $v>r(\lambda)$, the slot at $(w,J)$ is the record of $J\lambda$ at $w$. With no action index in $\lambda$, this composes literally. If $J$ fixes below $v$, all coordinates and the source parameters at $O_0$ are unchanged. For a reading at $(v,t_1,t_2)$ take the witness $W$ of L §3. Its command quantifies over $Jt_2<s$ and starts with the input pair extended to $C_0$, $C=WV_{\le b}$. The first comparison makes both readings increasing. Covariance uses $J\triangleright W$ and slot composition. For $\mathrm{Fix}(L,a_c)$, $W\mapsto WL$ rolls a reading for $L\lambda$ back to one for $\lambda$ on inputs below **old** $c$. This works at any common admissible time. For the preorder lemma, if $Lc=c$, after a slot $J$ the two cells still coincide. Apply restricted rollback to $JX$ with $J\triangleright L$. This gives $LX\preceq X|_{Lt}$ on the entire common range including the constant answers outside it, as required by Hu Lemma 6.1.

### Why the endpoint change works

If $p_c=a_c$ and $Lp_c>p_c$, a pair first admitted by the enlarged cutoff is unavailable for rollback. One cannot infer the old failure of $L_0$ from a clash somewhere in that new range. L §6B avoids doing so.

- For the first bit a witness $W$ stores actual low-qualified $x,y<c$ at $WA_0$, with both readings for $\lambda$ on $WA$. For eligibility $Q$ at $T$, $QWA_5<QT_0\le QT_5\le T_6$. The transported pair $Qx,Qy$ remains below old $c$ because $Q$ fixes its cell coordinates. Roll back both readings from $Q\lambda$ to $\lambda$ on this pair. Now $I=Q\triangleright W$ fixes below $T_0$ and $IT_j=QWA_j$ for $j\le5$. It acts on the record by extension. The pair violates $L_0$ at the permitted $I$.
- For the second bit suppose $D_2(\lambda)$ fails at a prefix with witness $J$, $JT_4<s$, and low-qualified $x,y<Jc$. These same inputs lie below $JLc$. For each subsequent $A$ with $AJT_3<s$, $Ax,Ay<AJc$. At that prefix the action $(AJ)\triangleright L$ fixes below $AJ a_c$. A reading for $AJL\lambda$ implies the corresponding reading for $AJ\lambda$. Hence each rejection for $J\lambda$ implies its rejection for $JL\lambda$, and the same pair witnesses failure of $D_2(L\lambda)$. Contraposition gives $D_2(L\lambda)\Rightarrow D_2(\lambda)$. Visibility follows from $r(L\lambda)<T_0$ at the common prefix. Transport stored $D_2$ by $Q$, roll it back in this direction, then use $I$ as above through index five. This contradicts $KD_2$.

At either height a simultaneous reading on a fully qualified triple with successor stores $S_1$ there using eligibility, contrary to $KS_1$. Simultaneous rejections already give $KD_2$ by covariance and the same pair at every image, contradicting $S_2$ without a successor. Conversely $L_0,E_c$ exclude $S_1$ immediately, giving $KS_1$ by one compression, and $D_2,E_c$ give $S_2$ in one edge. The draft's bound of two is safe. Bits refer only to the separately defined reading tables and lower labels. Compute the filtered domains first. Then prove the proposed records occur by descending time, verifying their strict future slots by induction and removing duplicate indices. There is no assumption that a record at an earlier storage time is already an admitted label.

### Comparing the readings

Hu Lemma 6.2 uses the last filter as its atomic case, so it applies at either height. Opposite signs and double rejections have a common bound $a_0=1,\ a_{j+1}=4a_j+5$. Indeed, under temporary positive constituents, rejection of each opposite costs $m+1$ at constituent bound $m$. Abstracting gives conflict of direct signs within $m+2$. For double rejections add the temporary premises of the negative sign. On the all-positive branch the inner denial fails by its instance, giving the positive sign by one compression. Branching twice on complementary constituents costs at most $2(m+1)$ more, then one abstraction. The stated bound is generous. The guarded signs of (6.4) insert eligibility as additional temporary hypotheses. For low-qualified $u\preceq v$, $KB^\epsilon(v)$ immediately gives $KB^\epsilon(u)$. To go upward, temporarily assume $B^\epsilon(v)$, derive $KB^{-\epsilon}(v)$ by compression, pass it down and use closure of double rejections at $u$. Thus a uniform cost $N$ works for the pattern $u_0\preceq u_1\succeq u_2$, as in Hu §6.3.

For $O\to V\to T$, both closures of L §3, lines 146–166, are valid on a full tail.

1. From $B^\epsilon$ use the position-two $W$ from $O$ to $F$ after $N+1$ edges from $T$. Then $WT^N_H<WF_0\le F_2$. A failure of the reading command by $J$ leaves the whole segment through $JWT^N$ visible. At $JWT$ the transported low-qualified starting pair satisfies $JWu\preceq Ju\preceq u_1\succeq u_2$. Here $Ju$ is extended from the query by slot composition. Only $JWu,u_1,u_2$ need low qualification. The final rejection, passed from $JWV$, contradicts the guarded sign within $N$ edges.
2. From a reading witnessed by $W$, set $A=WO_{\le b}$, $C=WV_{\le b}$, take $Q$ at position $b+1$ from $O$ to $T$, put $I=Q\triangleright W$. $QC_b<QT_2\le T_{b+1}$ makes $Q$ permissible. Transport $KB^\epsilon$ by $I$ to $QA$ and pass to $QC$ via $(QW)\triangleright D$ for each relevant witness $D$ of $O\to V$. The first two coordinates of $T$ map to $QA$ under $Q,I,Q\triangleright Q$. These yield low qualification of $Qu\preceq u\succeq Iu$, using fixation of the lower cells. Extend all three to $QC_0$. With the rejection at $Iu$ they violate the command.

Compression now gives $KR^\epsilon\Rightarrow_{\rm fin}KB^\epsilon$ and $R^\epsilon\Rightarrow_{\rm fin}KKB^\epsilon$. Double rejections close. For simultaneous readings branch on complementary guarded signs, each forcing rejection of the opposite in finite length. Abstract the fresh pair to obtain $L_0,D_2$, then qualification. With eligible inputs, the opposite formula sign forces $KB^\epsilon$. All retained record sources extend under advancement and move together under action. There is no synchronized edge or prescribed future input in these arguments.

## L3. Names, sets and segment comparison

**Checked on paper, L §§4–6, 7A and [Hu §§8–9.2][Hu].** Define openness as $\forall h,\ell\,\exists w$ coding a realization with at least these bounds. Every named object is fully qualified. A past record requires the original qualified parameters at its own old column extending to the specified current values. Past edges compose and transport, as does the distinguished pair. To decide a command with qualified bindings, first try the extension naming its witnesses and adding all its premises. If this fails openness at bounds $h,m$, take old realizations sufficiently high and long. Failure at column $m+1$ would reconstruct the forbidden witness extension by the compression calculation above. Discard the initial $m+1$ edges to obtain arbitrary remaining length. This works for unbound commands too. Never name a merely low-qualified witness by this rule. A record request uses the current first edge, then discards its uniform qualification cost.

Use a fair numbered list of requests and the least legal open extension. Finite histories are defined by one arithmetic predicate. PA proves their existence and uniqueness by induction. For any internally finite list of selected tests collect the stages and take the maximum. The resulting common realizations prove that a qualified command is selected exactly when there is no tuple of names with all premises selected. In particular exactly one of $A,KA$ is selected. Complementarity gives exactly one formula sign. Two applications of the command clause to the positive signs of Hu (6.3) yield classical conjunction and existence. All names for cells, upper cells and numerical successors follow by contradicting an alleged denial in a common realization. Upper cells require two edges. A record and arbitrary later named inputs now give comprehension by the two closures above.

Cell equality and numerical equality are literal. On labels take equal cells, equal bottom values where applicable, and interchangeability in each of the three places of $R$. This is definable before adding general label equality. It is an equivalence preserving every atom. In particular equal bottom values in a common realization give the identical bottom label there. After expanding equality, induction on formulas proves invariance under change of representative, substitution and the truth clauses for the quotient $\mathcal H$.

**Numerical support.** For $e(n)$ minimize the endpoint of a height-$h$ chain of $n$ edges from $B^-$, using all rows, or use $s$ if impossible. Present numbers $e(n)<t$ form an initial segment and $n<s$. The position-$H$ witness $Q$ of $B\to T$ sends a minimizing chain to one starting at $T^-$ with last entry $Qe(n)<QT_0\le T_H$. Its witnesses now fix below $T_0$. Prepend $B^-\to T^-$ to see $e(n+1)<T_H$. Importantly $Q$ itself need not lie in $M$. It acts only on the numerical chain, never on the current labels.

For bottom induction take the selected base $a_0$, the rejection $Ka_n$ and the command forbidding $\mathrm{Succ}(i,j),a_i,Ka_j$ on bottom inputs. Choose $h\ge r+1$ for $r=1+\mathrm{rk}(a_i)$. In the short chain supplied by the assigned $n$, $Ka_{i+1}$ gives $Ka_i$ with its last coordinate enlarged from position $r$ to $r+1$. Every action permitted there transports the whole successor command and $Ka_{i+1}$, so $a_i$ is impossible at its image. Carry the enlarged rejection over one edge at ordinary rank. After $n$ edges it conflicts with $a_0$. This argument itself only needs covariance, not the short-column complementarity used in S. Initial segments give predecessors. The common-realization laws and induction on the second variable give total addition, multiplication and exponentiation. The bounded arithmetic check appears below.

**Interpreting sets.** Use $x\mathrel\epsilon X$ for $R(X,0,x)$ or numerical inequality $x<X$ at bottom. A row of all labels below a strict upper cell is transitive for this relation. Comprehension on higher cells codes definable subsets and binary relations on the square of a row. A label is well-founded when no coded row containing it has a member below each of its points in that row. This is equivalent to well-foundedness of all its members by adjoining the parent to a bad row. Intersecting with a transitive row gives minimality for any nonempty definable class of well-founded labels. Diagonals, inverses and composites of coded bisimulations are codable on suitable transitive rows. If two points have equal classes of members, restrict bisimilarity to a common transitive row and add the pair. All matches stay in the row, giving a coded bisimulation. Minimality proves invariance of well-foundedness.

The quotient by bisimilarity therefore has Extensionality and Foundation. Empty Set, Pairing, Union and Separation use definable rows and the member criterion. Bottom induction identifies the row of all bottom numbers with $\omega$. For Power Set at $[x]$, use **one** cell $c$ above $x$ for all subset representatives. For a proposed subset $[z]$, recode the members of $x$ bisimilar to a member of $z$ at $c$. Collect all well-founded representatives at $c$ giving subsets at one still higher cell. This verifies Zermelo theory without a pair of cutoffs. The strict-cutoff variant in L §3 also works here because when $p_c<a_c$ both lower ranges coincide in the rollback for $D_1$.

**Two cutoffs.** For fully qualified old $\vec y$ and an unrestricted ambient formula $\theta(t,\vec y)$, L §6C compares the signs at $c,d$. A detailed proof allowing paired labels is given in L4 below. In the empty paired tuple case it gives

$$
 \mathcal H\models\theta(c,\vec y)\longleftrightarrow\theta(d,\vec y),
 \qquad \vec y\in\mathcal B_c .
$$

First restrict the quantifiers of a segment formula, then expand equality by global interchangeability. This gives $\mathcal B_c\prec\mathcal B_d$ with the original quotient equality. Holding $d$ fixed as a further parameter would be invalid, as already seen by testing $t=d$.

The larger segment has $c$ as strict upper bound for any finite old list of cells. Reflect existence to the smaller, and then transfer directedness to the larger. For each lower positive cell in the smaller segment, ambient comprehension with relativized formulas provides the required records in that segment. The same bottom arithmetic and induction apply. To collect witnesses for an old $s$, use the row of all old labels at $c$ in the larger segment. The members of $s$ remain old and their old witnesses satisfy the same formulas there by elementarity. Reflect existence of a collecting row back down. Restrict it to actual well-founded outputs by comprehension. The resulting row is well-founded and gives Collection, hence Replacement for functional formulas.

For each segment, every ambiently definable relation on an old row's square has a code at a higher cell still in that segment. Intersect an ambient bad row with an old transitive row containing the point. Restrict a bisimulation similarly to the square of such a row. Recoding gives the downward directions for well-foundedness and equivalence, and old rows have no new members in the ambient structure. Thus the set interpretations $N_c\prec N_d$ are transitive in the ambient Zermelo interpretation $V$, with the same natural numbers. The row at $i$ of all well-founded labels below $i$ represents $N_i$ in $V$, and $N_c\in N_d$. For an ambient subset of $[x]\in N_i$, recode those raw members of $x$ representing points in the subset. This proves L §7A.4. The heights $\kappa=\mathrm{Ord}\cap N_c<\lambda=\mathrm{Ord}\cap N_d$ are limit ordinals above $\omega$. Substituting their uniform definitions into the comparison gives

$$
 V\models\varphi(\kappa,\vec a)\longleftrightarrow\varphi(\lambda,\vec a)
 \qquad(\vec a\in N_c). \tag{A}
$$

No ambient Replacement or ambient assertion that a set satisfies all internal ZF axioms occurs here.

## L4. Copying a later input

**Checked on paper, S §3, including the special case L §6C.** At either height suppose $O\to T,\ PO\to T$, with $c$ eligible at $O$, $Pc=d>c$ and $P$ fixing below $p_c$. Take the position-seven witness $Q$ of $O\to F_*$ for the final column $F_*$. For the penultimate column $D$, $QD_{\rm last}<Q(F_*)_0\le (F_*)_7$. Drop $F_*$ and act by $Q$ on the rest.

| Datum | Time and cell | Qualification |
|---|---|---|
| Original $x$ | $T_0,c$ | Given |
| New earlier representative $x\vert_{(F_*)_0}$ | $(QO)_0=(F_*)_0,c$ | Passed to $F_*$, identical prefix through index six at $QO$ |
| New source $Qx$ | $QT_0,Qc=c$ | Covariance |
| New target | Starts at $QPO_0$ in $Qd$, then extends to $QT_0$ | Apply $Q\triangleright P$ to the earlier representative, then pass along $QPO\to QT$ |

At $QT_0$, $Qx\preceq x|_{QT_0}$ by the fixed-cell lemma. For any prior $(u,u')$, the new earlier representative is $Q\bar u$. Slot inclusion and $(Q\triangleright P)Q=QP$ give both parts of S (2). Thus one edge pays for the new pair, including the case where $Qd\ne d$.

For comparison, take the opposite sign at $d,\vec x',\vec y$. After a bounded cost this yields the command S (4) denying a qualified $\vec v\succeq\vec y$ with the first sign at $d,\vec x',\vec v$. Indeed monotonicity raises the opposite sign and complementarity closes at $\vec v$. Compress with $\vec v$ fresh. The analogous command of L §6C includes a further $\vec z\preceq\vec v$, whose sign can likewise be raised.

With $T$ now the start, take a **new** position-$r$ witness $Q$ of $O\to T$, $r$ strictly above six and all the relevant ranks. Set $I=Q\triangleright P$. Since $Qc=c$, $Ic=Qd$ and $I$ fixes below $p_c$. For $j<r$,

$$
 IT_j=IQO_j=QPO_j,\qquad QT_{r-1}\le T_r<s .
$$

The $I$-image of the first sign passes from $QPO$ to $QT$ on prefixes alone. At position $a<r$ use $Q\triangleright D_a$ for the witness of $PO\to T$. Its last needed inequality is bounded by $QT_a$. No $QT_H$ is required.

At $IT_0=QPO_0<QT_0$ we have

$$
 Ix\preceq I(\bar x|_{T_0})=I(Q\bar x)=Q(P\bar x).
$$

Here $Q\bar x$ is extension by fixation below $O_0$. At $QT_0$ the right side extends to $Qx'$. For the old arguments both $I\vec y$ and $Q\vec y$ are below the extended $\vec y$ in the preorder. This last tuple is qualified there by $Q\triangleright Q$, fixing below $T_0$. Both formula signs increase with each free label at fixed cell because the readings do, and each logical constructor in Hu (6.3) makes two reversals. Raise the transported sign to $Q\vec x',\vec y$, giving the forbidden instance of the $Q$-image of (4). For the L version use $\vec v=\vec y,\ \vec z=I\vec y$. One more compression abstracts the old tuple into the two agreement commands. No map on all selected names is produced.

## L5. Arity descent

**Checked on paper, S §§4–7.** A state $(Y,f)$ at $\rho$ uses exactly the tagged entries of S §4. Every finite subset of $\rho$ is bounded below $\rho$ and belongs to the corresponding segment by L §7A.4. Its enumeration is an old subset of a product. Thus all tagged entries are old, even for internal finite sizes. Ambient comprehension codes any definable selection of such entries at the cutoff by taking all its old well-founded representatives. The required definitions use only products, power sets and separation in $V$, including a bound on all subsets of $\rho$. Agreement on membership for all old labels gives $X'\cap N_c=X$ for valid codes. In arity zero it gives only $f'(\varnothing)\cap\kappa=f(\varnothing)$.

For $m=\ell+1$, set

$$
 g(s)=f'(s\cup\{\kappa\}),\qquad
 Z=\{\beta\in Y:\forall s\in[\beta]^\ell\quad
 f(s\cup\{\beta\})=g(s)\cap\min(s\cup\{\beta\})\}.
$$

A stationary homogeneous $H\subseteq Z$ for $g$ is stationary homogeneous for $f$. Remove the maxima of any two $m$-subsets of $H$ and apply the second equation. For $\ell=0$ the two values are restrictions of a common set. Hence badness persists. For a pair $z,z'$ coding $Z,g$ and $Z',g'$, transfer **only** the second equation, called Update. At $\kappa\in Y'$, the first equation and agreement below $\kappa$ give

$$
 f'(s\cup\{\kappa\})=g(s)=g'(s)\cap\min(s\cup\{\kappa\})
$$

for every $s\in[\kappa]^\ell$, including $s=\varnothing$. Thus $\kappa\in Z'$. The first equation involves both cutoffs and cannot be transferred by that comparison.

At zero all subsets are homogeneous, so a bad reservoir itself misses a club $C$. Transfer the assertion of being a club disjoint from the reservoir using the pair of club codes and the pair of state codes. Old membership gives $C'\cap\kappa=C$. Closure implies $\kappa\in C'$, contradicting the hit. The local script **check-subtle-step.py** reproduced 32,768, 16,384, 512 and 32 instances respectively, total 49,696, with three negative controls. This computation checks no stationarity, pairing or logical transfer.

### From semantic facts to finite actions

Use the decision clause on names to select $[u;\Gamma(u),[w;\Delta(u,w)]]$ whenever named inputs meeting all $\Gamma$ have named witnesses to all $\Delta$. All bindings include qualifications and sorts. A selected agreement command entails the semantic equivalence because contrary signs on any old names would violate it. No converse or actual pairing in $\mathcal H$ is required. With that convention the semantic checks are as follows.

| Rule in S §6 | Justification on names | Finite cost |
|---|---|---|
| I | Source validity follows from badness. Agreement on validity and full reservoir makes the target reservoir $\lambda$, so it contains $\kappa$. | One last edge |
| II | The construction of $Z,g$ gives separate tests for predecessor, badness, Section and Update. | One last edge |
| III | New validity, entry agreement and transferred Update imply the new hit by the displayed equation. | One last edge |
| IV | The zero-arity failure supplies a club code disjoint from the reservoir. | One last edge |
| V | The two pairs and transferred avoidance contradict closure of the upper club. | Zero, by identity |

In the finite execution carry the outer command and the actual premises to the final column $E$. Its inner command must fail there. Use that failure in the compression calculation of L2, with $r$ the rank of the inner command. The transformed earlier chain agrees through index $r-1$ with the witnessing prefix. Every new test has rank below $r$, and the old parameters agree by extension. All older commands, qualifications and both active pairs survive simultaneous action. This works even for empty $w$. Thus the same **outer** commands operate on the newly created unnamed tuples. No implication from a finite signed conjunction to separate facts is used.

### One chain for the assigned value

A concrete height prescription is to compute $R$ as the maximum of six and the ranks of all tests and commands in S §§3 and 6, including (4), the abstractions of both discrepancies, and all inner and outer commands with qualifications. Expand equality and the fixed set formulas first. Use $h\ge R+1,\ H=h+1$, increasing $H$ for other retained full-height tests if necessary. The extra position covers the strict comparison witness, and $h\ge7$. For maximum expanded formula depth $q$ in the agreement tests take $b=a_q+2$, one compression for (4), one for abstracting discrepancies. Parallel agreements cost the maximum. These ranks and costs are independent of the value of $m$.

Name $m,x$ for a bad full-reservoir list and name $p=(b+4)(m+2)$ in the bottom arithmetic. Take a common full realization of the five commands, the badness and fullness signs, qualifications, literal cell and numerical tests, and calculation graph including the fixed numerals. If $m$ is assigned $n$, presence of $p$ supplies $(b+4)(n+2)$ short edges from $T^-$ in this very table. Truncate $O,PO$ too. Only the relevant tests and the distinguished data need be retained. No proof of comprehension on the short chain is invoked.

After initialization and $i$ positive reductions the following invariant holds. The chain carries the five outer commands, the moved cutoffs, $O\to T,\ PO\to T$, the active pair with its earlier representative, qualifications, and separate tests of $\Gamma_{n-i}$ at the start. It has lost at most $b+2+i(b+3)$ edges. Initialization pairs $x$, advances $b$ and uses I. For each positive stage use II, pair the new lower label while retaining the old pair, advance $b$ for the two agreements, then use III before dropping the old pair. Advancement composes the retained edges and extends the data. Removing a last edge transports the retained data. The literal successor test fixes the new value at $n-i-1$. At zero use IV, pair the club, advance $b$, and use V. There is room since

$$
 (b+2)+n(b+3)+(b+2)<(b+4)(n+2).
$$

This is induction in PA on the assigned number. It still applies for $n\gg H$. The logical steps used only a fixed list of formulas with a numerical argument.

## L6. What reaches the constructible universe

**Checked on paper, S §8, first run.** In $V$ write $\Theta(\rho)$ for the fixed formula asserting that $\rho>\omega$ is a limit ordinal and for every positive $m\in\omega$ and every $m$-list on $\rho$ there is a stationary homogeneous subset of $\rho$. Here stationarity means meeting every closed unbounded set of this ordinal in $V$. L5 proves $\Theta(\kappa)$ in the sense of the arithmetic satisfaction construction. In particular it rules out a counterexample at any named internal number, with one fixed $\kappa$.

The following implication applies to $\kappa$ and to every smaller $\rho>\omega$ for which $\Theta(\rho)$ holds in $V$.

$$
  V\models\Theta(\rho) \quad\Longrightarrow\quad L^{N_d}\models P(\rho).
  \tag{B}
$$

Indeed $\rho\in N_d$, and $L^{N_d}$ contains its ordinals. All these structures use the same natural numbers. A finite subset of $\rho$ in $V$ and an enumerating bijection belong to $N_d$ by subset closure applied to $\rho$ and a product $m\times\rho$. In $N_d$, finite sets and finite sequences of ordinals are in its $L$ by internal induction, appending one element at a time. Thus the $m$-subsets agree in both directions, even for an internal $m$. A list in $L^{N_d}$ is total in $V$ and its entries are unchanged. Closedness and unboundedness are absolute by their definitions on ordinals.

For any such list and club $C$, take a stationary homogeneous $H$ in $V$. The intersection $H\cap C$ is unbounded since every tail of $C$ is club. An induction on the natural length in Zermelo theory gives an increasing sequence of $m+1$ points by successive least choices. Such graphs lie in the power set of $(m+1)\times\rho$. The tuple belongs to $L^{N_d}$ by the preceding finite-set argument. Homogeneity there follows from the same list values. This proves (B). For regularity one can use [Friedman Lemma 1.1][sub] or directly take a club above $\operatorname{cf}(\rho)$ of that smaller order type, putting the singleton of the index at each club point in a 1-list. No two club points agree. An injection $\rho\to\mathcal P(\alpha)$ for $\alpha<\rho$ similarly gives a bad 1-list on the tail above $\alpha$. Thus $P(\rho)$ implies strong inaccessibility in ZFC.

The stationary $H$ itself belongs to $N_d$ by subset closure. It is stationary there as every club there remains one in $V$. This gives a separate choiceless consequence in $N_c$ by elementarity, namely a proper class satisfying the simultaneous stationary list property. There is no inference that $H$ belongs to $L^{N_d}$.

Each old ordinal $\alpha$ is below $\kappa$, and the same $\kappa$ witnesses $\exists\delta>\alpha\ P(\delta)$ in $L^{N_d}$. Relativize the entire formula, with its internal universal number quantifier, to the constructible class before using $N_c\prec N_d$. This yields the desired axiom in $L^{N_c}$.

### Independent shortcut after the first run

**New consequence of L §7A and S §8.** Define $T_{\rm lim}$ to be ZFC plus the single assertion that arbitrarily large $\delta$ satisfy

$$
 P(\delta)\ \land\ \forall\alpha<\delta\ \exists\beta\quad
        (\alpha<\beta<\delta\land P(\beta)).
$$

For each $\alpha<\kappa$, use (A) on the fixed formula

$$
              \exists\beta\ (\alpha<\beta<t\land\Theta(\beta)).
$$

At $t=\lambda$ this holds in $V$ by $\beta=\kappa$. Hence it holds at $t=\kappa$. Only $\alpha$ is a parameter besides $t$. The resulting $\beta$ may depend on $\alpha$. By (B), $L^{N_d}$ sees $P(\kappa)$ and unboundedly many $\beta<\kappa$ with $P(\beta)$. The argument works for every old $\alpha$, and all ordinals below $\kappa$ in $L^{N_d}$ are old. Reflect the whole assertion above each old bound to $L^{N_c}$. This proves the extra axiom of $T_{\rm lim}$ without the second run and without transferring stationarity to $L$.

### Existing second run and its precise consequence

**Checked on paper, S §8, lines 257–265.** Start over with

$$
 Y=\{\beta<\kappa:\Theta(\beta)\text{ in }V\}.
$$

Use the fixed formula expressing this definition at the current height in the agreement commands and Rule I. The first run has already established $\Theta(\kappa)$ in the same $\mathcal H$-interpretation of $V$. Thus when the revised premises of I are selected on names, the upper reservoir contains $\kappa$ by the transferred definition and $\kappa<\lambda$. This validates the outer command. Only the initializing formula, agreements and the fixed cost bounds change. In particular Rules II–V already work for arbitrary reservoirs. Rule II shrinks the reservoir, and homogeneity on a stationary subset of the smaller one would give homogeneity on that same subset of the preceding one. Consequently a bad list **with no stationary homogeneous subset of this $Y$** leads to the same contradiction. No intersection of two merely stationary sets has been inferred.

For any list and club of $L^{N_d}$ at $\kappa$, the same finite selection as in (B) now lies in $H\cap C$ with $H\subseteq Y$. Every selected point $\beta$ satisfies $P(\beta)$ in $L^{N_d}$ by (B) applied at $\beta$. This is uniform even for internally many points. The second descent at $\beta$ in (B) means only applying the finite-tuple argument to $\Theta(\beta)$, with an arbitrary positive arity independent of the length of the outer tuple.

**New formulation.** Let $T_\star$ be ZFC plus the single sentence

$$
\begin{aligned}
 \forall\alpha\in\mathrm{Ord}\ \exists\delta>\alpha\ \big[&
 P(\delta)\ \land\ \forall m\in\omega\setminus\{0\}\quad
 \forall f\ (f\text{ an }m\text{-list on }\delta\ \Rightarrow\\
 &\forall C\subseteq\delta\ (C\text{ club}\ \Rightarrow\quad
 \exists A\in[C]^{m+1}\ (A\text{ homogeneous for }f
                   \land\forall\beta\in A\ P(\beta))))\big].
\end{aligned}
$$

At $\delta=\kappa$ the bracket holds in $L^{N_d}$. Each occurrence of $P(\beta)$ itself quantifies over **all** positive internal arities. There is no requirement of one homogeneous set working at multiple arities. Reflect existence of such a $\delta$ above each old ordinal to $L^{N_c}$. The proof translation below yields $\mathrm{PA}+F\vdash R(T_\star)$ and likewise $R(T_{\rm lim})$, writing $R$ for uniform arithmetic $\Sigma^0_1$ reflection.

### Strictness over PA

**New consequence, conditional on consistency.** The empty-valued 1-list and tail clubs show $T_\star\vdash T_{\rm lim}$. In either theory take an inaccessible $\delta$ with unboundedly many $P$-points below it. ZFC proves that $V_\delta$ is a transitive model of all ZFC axiom codes. For the uniform scheme check use set satisfaction for $V_\delta$. Separation cuts out subsets of existing sets, and each functional image has bounded rank by regularity since every set in $V_\delta$ has size $<\delta$. These facts work for arbitrary internal codes. All lists, clubs and finite tuples below $\delta$ agree, so $V_\delta\models T_\infty$. Soundness for this set model and its unchanged arithmetic give $R(T_\infty)$ in either theory. Uniformity follows by syntax induction on bounded matrices and finite witness lists within ZFC. This step uses the internal universe of each stronger theory, independently of the label interpretation.

Proof conversion gives $R(T_\star)\Rightarrow R(T_{\rm lim})\Rightarrow R(T_\infty)$ in PA. If $T_\star$ is consistent, PA cannot prove $R(T_\infty)\to R(T_\star)$, since $T_\star$ would then prove its own consistency, contrary to Gödel's second incompleteness theorem. The analogous nonreversal for $T_{\rm lim}$ needs just its consistency. This argument does not separate $R(T_\star)$ from $R(T_{\rm lim})$.

## L3 continued. Uniform proof codes and independent fallbacks

**Checked by proof templates, L §§4–5, 6D, 7E, S §8, [Hu §§2.2–2.3, 8, 9.1–9.3][Hu].** A proof for each standard formula would be inadequate. The following specifies a single PA argument.

1. **Codes and finite evaluation.** Use Hu's decreasing subcodes for lists and syntax trees, numbered variables, finite assignments, capture-avoiding substitution and annotated Hilbert proofs. Use the proof checker of Hu §2.2 with the chosen set axioms and their instance data. All syntactic operations proceed by primitive recursion. Enumerate the action monoid by closure among the finitely many maps, cells by finite tuples, and label domains by the descending-time, increasing-cell induction of L2. At a given stage all prospective fields range over already computed finite sets. Produce the finite products and filter them, including both heights. Evaluate tests recursively on their syntax, enumerating only finite actions, slots and binders. An arithmetic evaluation tree for a bounded formula uses all subevaluations below each numerical bound. Induction on code and then interval length gives existence and uniqueness in PA. No fixed bound in terms of the current table size is needed for arithmetic intermediates.
2. **Selected satisfaction.** These checks make realization a fixed arithmetic predicate. “Open” adds the fixed prefix of quantifiers over height, length and realization codes. The assertion that a finite history follows the least eligible open extensions is again a fixed arithmetic predicate. PA proves existence and uniqueness of histories to every stage by induction, without a computable decision for openness. Define $\mathrm{Sat}_{\mathcal H}(u,\vec a)$ by existence of a stage selecting the positive test obtained from the equality-expanded formula code $u$ on the named representatives $\vec a$. The decision clauses above give its Tarski equations by induction on arbitrary codes. Least representatives, list substitution, term evaluation and simultaneous collection of finitely many chosen stages use ordinary PA induction. This interprets formulas on names. The only truth predicate on the surrounding natural numbers used to check arithmetic inputs is bounded truth $\mathrm{Tr}_{\rm bd}$, with an existential list prefixed for $\Sigma^0_1$.
3. **Bounded agreement.** Include Hu's atom $B_\eta$ for each bounded arithmetic code $\eta$, evaluated on bottom arguments by actual $\mathrm{Tr}_{\rm bd}$. Show by induction on $\eta$ that selection agrees with its interpreted arithmetic formula. Terms and Boolean connectives use common realizations of their selected graph facts. For $B_{\exists i<t\,\psi(i)}$ name the value $w$ of $t$. If no named $i<w$ satisfies $B_\psi$, the qualified command excluding such a name is selected. A common realization with the positive bounded atom and term graph admits the actual witness below $w$ by the initial segment property, contradicting the command at identity. The reverse direction realizes a named witness. Dualize for bounded universal quantifiers. Thus a selected existential list of bounded witnesses, with all numeral graphs, has actual witnesses in the surrounding arithmetic. This works uniformly for internally coded lists and numeral lengths.
4. **Schemes before constructibility.** Translate label equality by interchangeability, set equality by coded bisimilarity and set membership by matching a member. Restrict set quantifiers to well-founded labels. All templates are fixed. For a supplied Separation matrix, translate that matrix and apply comprehension on the row. For a supplied Replacement matrix use the translated formula with well-founded output in the collecting argument of L3. Substitution and changes of representatives are valid by the same syntax induction. The common bottom numbers, their graph recursions and induction give the ordinary set interpretation of arithmetic, including exponentiation. These arguments quantify over formula codes of the surrounding arithmetic. There is no assumption that $V$ can express satisfaction for all formulas of its own universe.
5. **Uniform ZF-to-$L$ procedure.** The relevant standard proofs are [Marks, Theorem 19.1, Lemmas 20.3, 20.5, 20.7 and Theorem 20.9][Marks]. Here is the extra uniformity check. Generate a ZF proof of the $L$-relativization of each supplied scheme instance. Close the input matrix under subformulas in the basis $\wedge,\neg,\exists$. For every existential subformula $\exists y\,\psi(y,\vec u)$ generate the formula for the least stage containing a witness to $\psi^L(y,\vec u)$ if one exists, using zero otherwise. Replacement on the corresponding finite power of $L_\xi$ bounds these stages over all parameter tuples there. Combine the finitely many bounds and choose the least adequate $\xi'>\xi$. Iterate this definable step for $\omega$ steps in ZF, starting above the given parameters. At the supremum $\gamma$, every relevant tuple is together at some earlier stage. Generate the proof of agreement of $L_\gamma$ with $L$ on each subformula by syntax induction, using the bounds in the existential case. Also generate the equivalence of each relativized formula over the set $L_\gamma$ with its set-satisfaction code by the recursive satisfaction clauses. Separation now defines a member of $L_{\gamma+1}$. For Replacement first bound the least constructible stages of the unique outputs over the given set by ZF Replacement, start the reflection above that bound, and define the range at $L_{\gamma+1}$. All other axiom proofs including Choice use fixed ZF derivations. Constructing the proof lines involves finite traversals, substitutions, scheme annotations and concatenations. PA verifies each by induction on the list and formula codes. This avoids using a single ZF predicate for truth in the proper class $L$.
6. **Soundness.** Compose the formula translations, and universally quantify over assignments for each proof line. The satisfaction equations validate propositional axioms, substitution, equality, instantiation and the generalization side condition. The scheme arguments and the fixed extra sentence supply the nonlogical axioms. Modus ponens and generalization preserve validity. Induction in PA on the given proof therefore yields the interpreted conclusion. An arithmetic $\Sigma^0_1$ conclusion supplies named witnesses, and step 3 yields $\mathrm{Tr}_{\Sigma^0_1}$ as in Hu (2.2). Thus the argument is uniform in proof, formula and assignment codes. In particular it applies to a fixed universal halting predicate with the varying program given by its numeral.

**Separate Mahlo check, L §§7B–E.** The certificates in $V$ include the actual levels, satisfaction tables on finite assignments, and coherent well-orders. Existence of one witness certificate suffices for least-stage and least-witness selection by Separation on its indices and level. Two supplied certificates agree through their common part by least disagreement and uniqueness of satisfaction on common assignment domains. Products and their power sets bound those domains. Certificates from $N_d$ remain valid in $V$ by subset closure for finite assignments and well-orders. No assertion that $V$ itself builds every level is needed.

For a first certified cofinal $f:\alpha\to\kappa$, (A) gives a corresponding first map into $\lambda$, and applying (A) to the value at each $\xi<\alpha$ with $f(\xi)$ as another old parameter puts its entire range below $\kappa$. This is impossible. An injection $\kappa\to\mathcal P(\alpha)$ for $\alpha<\kappa$ would put the range and transported order in $N_c$ by subset closure, yielding an ordinal order type $<\kappa$ there, also valid in $V$. Thus the fixed failure predicate of L §7C is false at $\kappa$. If $L^{N_d}$ had a club avoiding inaccessibles there, its members would satisfy that failure predicate in $V$. Apply (A) to the first certified such club and each old membership query. The resulting club at $\lambda$ contains $\kappa$ by closure, a contradiction. This proves the Mahlo fallback without S. Reflecting above each old ordinal and applying the same proof translation gives the asserted arithmetic bound.

## Scope and decision

The surviving dependencies separate as follows.

| Bound over PA + F | Last ingredient |
|---|---|
| $R(\mathrm{Zermelo})$ | Ordinary chains, record comprehension and direct Power Set |
| $R(\mathrm{ZF})$, then $R(\mathrm{ZFC})$ | L §6 with endpoint repair and Collection, then the uniform constructible translation |
| $R(\mathrm{ZFC}+\text{proper class of Mahlo cardinals})$ | L §7A–E independently of S |
| $R(T_\infty)$ and $R(T_{\rm lim})$ | S first run and (A), (B) |
| $R(T_\star)$ | S second run and (B) |

**Continue.** The extra inequality in F supplies room for the second copy over the entire old interval, and also for the spare-mark calculation in L1. None of the witnesses to F contains the interpretation, numerical support, command tables, or model fragments. If ZFC is consistent the ZFC reflection bound rules out a ZFC proof of F. This audit establishes no upper bound, no comparison with LT or Proposition B, and no priority claim. The revisions and the two additional corollaries merit separate scrutiny, particularly the uniform proof procedure. The finite script only checks the local combinatorics.

[audit]: ../proof-audit.md
[L]: ../drafts/F-two-copies-Mahlo.md
[S]: ../drafts/F-all-finite-subtleties.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[sub]: https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/subtlecardinals-1tod0i8.pdf
[Marks]: https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf#page=82
