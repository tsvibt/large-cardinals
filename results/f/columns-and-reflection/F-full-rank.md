> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-full-rank.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped. Not peer reviewed.

# A full rank embedding from the simultaneous rows of F

27 December 2026 · Theoretical continuation · [Project criteria](../../../method/criteria.md)

## Result and status

Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection, equivalently soundness for program halting assertions. Define $E_{\rm full}$ as ZFC plus the existence of inaccessibles $\lambda<\mu$ and a nontrivial elementary embedding
$$
 u:V_\lambda\longrightarrow V_\mu,\qquad u(\operatorname{crit}(u))=\lambda .
$$
The map is elementary for all codes by set satisfaction. The main proposed implication is
$$
                 \boxed{\mathrm{PA}+F\vdash R(E_{\rm full}).}       \tag{1}
$$
This crosses the internal-degree barrier. In fact §6 gives a stronger target, with a proper class of super almost huge cardinals as one consequence. The [previous comparison §6][Union] gives $E_{\rm full}\vdash R(D_\omega)$. Thus (1) strictly improves on reflection for $D_\omega$ over PA assuming consistency of $E_{\rm full}$.

This is a proof draft. The finite construction in §§1–2 is independent of the set interpretation. The new comparison in §3, rank calculation in §4 and forcing in §5 depend on the specific earlier arguments identified there. The new work has had adversarial informal review. There is no Lean check of this lower bound and no new end-to-end verification of the older interpretation or forcing iteration.

**Key change.** The [earlier crossing problem][Shared] asked one edge to fix a long initial interval at every position. We can afford a shorter interval at all but position one. That exception lets us transfer the two bits of a label. Its cell eligibility can come from a different label in the same cell. This gives the common upper bounds in (9) below. In the resulting comparison the source cutoff itself moves, so we can compare satisfaction for two entire set ranks.

## 1. Finite statement and preliminary calculations

Take a nonempty finite algebra with
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z),
$$
in which $x\le y\iff L_x^3(y)=e$ is a total preorder, $L_x(y)=x*y$. Write $\delta$ for quotient level, $\infty=\delta(e)$, and $x(\delta(y))=\delta(x*y)$. A row $x:a\to b\to c$ starts at $a$, sends $a$ to $b$ and $b$ to $c$. Call a level ordinary if it is below $\infty$.

**F** asks for arbitrarily many marked ordinary levels. Each marked $a<b<c$ requires such a row. For each further mark $d>c$ some such row must take every level below $c$ below $d$. For example, in the classical table of size 32 delete 1 and mark valuation levels $0,1,2,4$. The four triple witnesses in lexicographic order are $17,13,3,2$ and 17 handles the fourth-mark test. See [L §1][L]. The [triple-only variant][triple] has an elementary construction.

Use the elementary laws in [L §1][L] and [the audit L1][Audit]. Actions are words of left translations, rightmost first. They are extensive, strictly increasing before saturation, and a row fixes levels below its start. Transport $J\triangleright R$ acts by $J$ on every label in $R$, so
$$
       (J\triangleright R)J=JR,\qquad
       \operatorname{Fix}(R,a)\Rightarrow\operatorname{Fix}(J\triangleright R,Ja).
                                                                    \tag{2}
$$
Here $\operatorname{Fix}$ means fixation strictly below the indicated level. The equality holds on raw labels and on levels. We preserve actual single rows for the graph construction.

A height-$H$ column $S$ is an increasing list $S_0,\ldots,S_H$ of ordinary levels. An edge $S\to U$ requires $S_H<U_0$ and for each $1\le i\le H$ an action $Q$ fixing below $S_0$ with
$$
                  Q S_j=U_j\ (j<i),\qquad Q U_{i-1}\le U_i .
$$
Write $S\to_s U$ for the same conditions with $s\le S_0$, allowing fixation just below $s$ for positions $i\ge2$. **Position one still requires fixation below $S_0$.** Edges transport while visible, with $s$ replaced by its image. If $S\to_s U\to V$, then $S\to_s V$. Indeed take $Q\triangleright R$ from the second and first witnesses at a given position. $Q$ fixes $S$ and $Q R U_{i-1}\le Q U_i<Q V_{i-1}\le V_i$. In evaluating this witness on $V_{i-1}$ use $V_{i-1}=Q U_{i-1}$. The fixation at each position follows from (2).

### First calculation, with space left inside the block

We recall [L §1][L] explicitly to specify which of the outputs are marks. Use a marked $S$ and, above a large old bound, the marks
$$
 u<t<c<d<M_H<N_H<\cdots<M_1<N_1.
$$
Extra marks can be inserted in these gaps. Take $A:S_0\to u\to c$ full below $c$ into $d$, and $B_i:S_i\to u\to t$, $C_i:c\to M_i\to N_i$ for $1\le i\le H$. Let
$$
 R_i=(C_i A)\triangleright B_i,\quad
 D_i=R_1\cdots R_i,\quad D_0=1,\quad D=D_H,\quad X=D\triangleright A .
$$
Here $R_i$ starts at $AS_i>u$, sends it to $M_i$ and sends $M_i$ below $N_i$ since $At<d<M_i$. Thus $D$ fixes through $u$ and $D M_H\le N_1$ is ordinary by the descending block order. Put $U=XS=DAS$. Then
$$
  S\to U,\qquad U_0=u,\qquad U_1=M_1,\qquad
  Xx<Dc,\quad X^2x<Dd\qquad(x<u).                                  \tag{3}
$$
Indeed $X S_i=D_{i-1}M_i$ for $i>0$ and $D_{i-1}\triangleright A$ witnesses position $i$, since $A^2 S_{i-1}<d<M_i$. For the last two bounds use $Dx=x$ and $A^2x<d$. In particular **both $U_0$ and $U_1$ are original marks**. No such claim is made about the rest.

### Second calculation, before applying $D$

For clarity, the following form of the [linear construction][Linear] allows unmarked input levels. Suppose
$$
         s<L_0<\cdots<L_H<c<d<b<k<m<n
$$
and $s,c,b,k,m,n$ are marks. Suppose also there are actions $Z_i$ fixing below $L_i$ with $Z_i L_i=c$ and
$$
                    Z_0\cdots Z_i c<d\qquad(0\le i\le H).
$$
Choose $A':s\to b\to k$ full below $k$ into $m$, $W':c\to b\to k$, $Y':k\to m\to n$. Put
$$
 K=Y'A'W',\quad R'_i=K\triangleright Z_i,\quad
 D'_i=R'_0\cdots R'_i,\quad D'_{-1}=1,\quad Y_0=D'_H\triangleright A'.
$$
Then $K L_i=A'L_i$, $Kc=m$, and $Kx<n$ for $x<b$. So $R'_i$ fixes below $A'L_i>b$ and sends $A'L_i$ to $m$. Also $D'_i m=K Z_0\cdots Z_i c<n$. The list
$$
                 (s,L_0,\ldots,L_H)\to Y_0(s,L_0,\ldots,L_H)
$$
has witnesses $D'_{i-1}\triangleright A'$ at positions $i+1$, $0\le i\le H$. They agree with $Y_0$ on the required prefix and send its last image strictly below $D'_{i-1}m=Y_0L_i$ by $(A')^2x<m$ for $x<b$. In particular
$$
              Y_0s=b,\qquad Y_0L_0=m,\qquad Y_0^2x<n\quad(x<b).   \tag{4}
$$

## 2. The crossing at all heights

Take $H\ge8$. Build any required old chain $S\to V^0\to\cdots$ with the earlier pairs and envelope rooted at $S$, all coordinates below $u$. This is done by prepending fresh moves of (3) and the usual double transports of [B §2][B]. Reserve the marks
$$
         S_H<s<a<t_H<\cdots<t_0<u
$$
before the block of (3), using different marks from $t$ there. Between $d$ and $M_H$ reserve
$$
                    d<b<k<m<n<M_H .
$$
The additional block uses $3H+11$ marks beyond the old chain, counting $H+3$ before $u$, $2H+4$ in (3) and four inserted before $M_H$. The final move off the base below costs another $2H+4$. For example one may first allocate the entire old chain, then $s,a,t_H,\ldots,t_0$, then the first block with the indicated insertions. Nothing requires the old output levels to be marked.

Take $W:a\to u\to c$ and put $J=AW$. It agrees with $A$ on $S$, sends $a$ to $c$, and sends every $x<u$ below $d$, since $Wx<c$. For $0\le i\le H$ take $Z^*_i:S_i\to a\to t_i$ full below $t_i$ into $t_{i-1}$, where $t_{-1}=u$. Thus $Z^*_0\cdots Z^*_i a<u$. With
$$
                 L_i=AS_i,\qquad Z_i=J\triangleright Z^*_i
$$
we have $Z_iL_i=c$, fixation below $L_i$, and
$$
                  Z_0\cdots Z_i c=J Z^*_0\cdots Z^*_i a<d .
$$
This is exactly the input of (4). It is essential to do that construction **before** transporting by $D$. A full-domain estimate need not be a full-domain estimate on the gaps of a transported list.

Put $Y=D\triangleright Y_0$. The endpoints of (4) survive by $n<M_H$ and (3). We obtain
$$
 (s,U_0,\ldots,U_H)\to Y(s,U_0,\ldots,U_H),\quad
 Ys=Db,\quad YU_0=Dm,\quad Y^2s<Dn.                                \tag{5}
$$
Dropping the first coordinate supplies the position-$i$ requirements for $U\to_s YU$ via the position-$(i+1)$ witnesses of (5), except for the additional fixation at position one. Here $U_H<Dc<Ys<YU_0$.

**The independent position-one witness.** Transport a marked $u\to b\to k$ by $D$ to obtain $u\to Ys\to Dk$ with $Dk<YU_0$. Transport a marked $s\to u\to M_1$ by $Y$ to obtain $Ys\to YU_0\to YU_1$, using the exact second mark from (3). These give the two height-one edges
$$
                (U_0,U_1)\to (Ys,Dk)\to(YU_0,YU_1)
$$
provided $U_1<Ys$. This holds by the estimate on $U_H$. Their composite fixes below $U_0$. In particular the third coordinate of either longer list never has to be a mark.

Set
$$
                      P=Y\triangleright X .
$$
This is a single row starting at $S_0$. Since $Y$ fixes $S$,
$$
                 S\to U,\qquad S\to PS=YU,\qquad U\to_s PS.        \tag{6}
$$
The middle edge follows by transporting $S\to U$ with $Y$. Crucially, if $w<Dd$, then
$$
                  P^2 w<P^2(Ys)=Y X^2s<Y^2s<Dn .                  \tag{7}
$$
Indeed $X^2s<Dd<Db=Ys$. We have room for a second application on the **double** image of the entire earlier chain.

### Aligning the next pair

Let $U^i=X^2V^i$. Before applying $P$, keep the ordinary pair for $X$ at $S$, with anchors $U,X^2S$. Both lead to $U^0$. For the first, use $S\to U\to XV^0$, compose and apply $X$. For the second apply $X^2$ to $S\to V^0$. Carry the earlier histories by $X^2$. All their coordinates are below $Dd$ by (3).

Put
$$
   O=PU,\qquad D^{\rm col}=PO=P^2 U,\qquad T^i=P^2U^i,\qquad
                 \ell=Ps .
$$
Use $D^{\rm col}$ only for the column, distinct from the action $D$ of (3). We have
$$
 O\to_\ell T^0,\qquad D^{\rm col}\to T^0\to T^1\to\cdots .          \tag{8}
$$
The first follows by composing $U\to_s PS\to PU^0$ and applying $P$. For the second apply $P^2$ to $U\to U^0\to\cdots$. Equation (7) ensures visibility. Here $U\to U^0$ was just proved, so $S\to U^0$ by composition and $PS\to PU^0$ by transport. The present chain is ordinarily available from $S$ via $S\to PS\to P^2S\to T^0$. This uses only true edges.

Let $\mathfrak c$ be the cell at the first six entries of $S$ with cutoff $S_0$, and put $\mathfrak d=P\mathfrak c$, $\mathfrak b=P\mathfrak d$. We have $\mathfrak c<\mathfrak d<\mathfrak b$ in strict cell order, since $S_H<PS_0$ and likewise after applying $P$. Every coordinate of $\mathfrak d$ is below $\ell<O_0$. Both $\mathfrak c,\mathfrak d$ are eligible at $O$ via $S\to PS\to PU$ and $PS\to PU$. In particular $\mathfrak b$ is eligible at $PO$.

The ordinary pair for $X$, transported by $P^2$, now has critical cell **exactly $\mathfrak b$**, since its source is $P^2S$. Its image cell starts at $(P^2U)_0$. This alignment will put the new target at a regular stage of a longer forcing iteration. Start the old chain with enough ordinary pairs for another configuration above this one and the final ZF envelope, as in [D §§1,10.3][D]. Apply one final fresh move to the whole picture to move it off the numerical base. Every coordinate has the marked bound of (7) or a smaller bound. All histories transport by (2), including the threshold in (8). Advancing along the continuing chain composes (8) with a true edge. From now on use the same notation for the transported data.

## 3. Why the weaker edge suffices for the graph

This section gives the modifications to [L §§2–6][L], [the audit L1–L4][Audit] and [B §§2–4][B]. Retain the actual table transformations and transport row labels, as in B. Use the ordinary full-height and short-height checks of the audit. The sole weakened edge is the first arrow of (8), a past requirement. The numerical support, the edges used in the decision lemma, and the edges used to record relations are ordinary ones.

Recall the rules used below. At a column $T$ the time is $T_0$. Extension to a later time is denoted by a vertical bar. A slot whose action fixes everything strictly below the source time acts by extension. In a cell use the preorder $\preceq$ of inclusion of readings at all slots. It persists under actions and extension. If an action fixes the cell of $x$, its image of $x$ is below the extension of $x$ in this preorder [Hu, Lemma 6.1][Hu], with the endpoint modification of [L §6B][L]. The low qualification $H_x=(KS_1(x),S_2(x))$ has maximum rank one because the bits are rank zero. Full qualification adds the eligibility of its cell. Here $K$ is command rejection, independent of the action called $K$ in §1. Thus a genuine position-one witness suffices to pass low qualification by extension. Full qualification passes along a true edge. Signed formulas are monotone in their label arguments at fixed cells. The closure and compression rules are those of the cited proofs.

Write $T$ for a present column and $D'=PO$ in this section. Pair a fully qualified $x$ in a cell below $\mathfrak d$ with $x'$ if a fully qualified $v$ at $O$ satisfies
$$
           x\preceq v|_{T_0},\qquad x'=(Pv)|_{T_0}.
$$
The second label is qualified by $D'\to T$. The first comparison includes equality of cells. Pairing persists under simultaneous action by transporting $P$ as a row. It also persists under true advancement.

**Late pairing.** Use a position-seven witness $Q$ for the weakened edge from $O$ to a last column $E$, acting on the whole preceding chain and history. It fixes the cell of $x$ because that cell lies below $\mathfrak d$, whose coordinates are below $\ell$. The penultimate last coordinate maps below $QE_0\le E_7$. Take the original $x$ extended to $E_0$ as the new witness at $QO$. It is qualified there by the first seven coordinates, which agree with $E$, and true advancement to $E$. At the new present time $QT_0$, the fixed-cell lemma gives the required comparison to $Qx$. This costs one last edge as before. The argument uses no identity of $Q$ on all labels at $O_0$.

**Comparison.** With paired tuples as above and any old tuple $\vec y$ in cells below $\mathfrak c$, the new comparison is between
$$
  \psi(\mathfrak c,\mathfrak d,\vec x,\vec y)
  \quad\text{and}\quad
  \psi(\mathfrak d,\mathfrak b,\vec x',\vec y).
$$
To prove closure of opposite signs, compress the upper sign into the command forbidding fully qualified componentwise enlargements of **both** label tuples with the lower sign at the upper cells. This follows because the upper sign increases on such enlargements and would conflict with the lower sign there by ordinary complementarity. The name variables of the enlargements are fresh. Advance by the compression cost. The tuples and their pair data persist. Work at this advanced $T$.

Let $Q$ be a high-position witness for $O\to_\ell T$, choosing its position strictly above every prefix rank needed including the prohibition. Put $I=Q\triangleright P$. Thus $Q$ fixes the two source cells $\mathfrak c,\mathfrak d$ and all input cells on the left. We have
$$
          I\mathfrak c=Q\mathfrak d,\qquad I\mathfrak d=Q\mathfrak b,
             \qquad I T_i=Q D'_i
$$
on the needed prefix. All entries used of $QT$ survive since $QT_{k-1}\le T_k$ at the chosen position $k$. We check the common upper arguments at $QT$.

1. **Paired arguments.** Put $m=v|_{T_0}$. A genuine position-one witness $Q_1$ of $O\to_\ell T$ gives $H_m$ since $Q_1O_1<Q_1T_0\le T_1$ and $Q_1$ acts by extension at $O_0$. Its cell is that of $x$, so it is fully qualified at $T$. The fixed-cell lemma at $O$ gives $Qv\preceq m$. Consequently at $QD'_0$,
$$
                    Ix\preceq Im\succeq I(Qv)=Q(Pv).              \tag{9}
$$
   Extend to $QT_0$. The middle label passes with full qualification along the required prefix of the **true** transported edge $QD'\to QT$. The last label extends to $Qx'$ by slot composition. The old shortcut $Qv=m$ need not hold.
2. **Old arguments.** Both $Q$ and $I$ fix the cells of $y$ since $P$ fixes below the cutoff of $\mathfrak c$. By the fixed-cell lemma both images lie below $y|_{QT_0}$ at the common time. For its low qualification use
$$
                              Q\triangleright Q_1 .
$$
   This action fixes below $QO_0=T_0$, sends $T_0$ to $QT_0$, and sends $QT_0$ to $Q Q_1 T_0\le QT_1$. Thus it passes the rank-one conditions by extension. Eligibility comes from $Qy$ in the same cell. Using $Q\triangleright Q$ here would lack the needed fixation.

Transport the lower sign by $I$ to the prefix of $QD'$ and pass to $QT$ along the transported true edge. Increase its arguments to the qualified common upper tuples just constructed. They witness precisely what the command at $T$ prohibits under $Q$. The command is applied at its allowed image, so no complementary-sign assertion on an arbitrary image prefix is needed. This proves closure. In particular we may omit either cell parameter or any of the label tuples.

**Graph and segments.** For precision about the imports, make these substitutions in B and L.

* Use the same graph parameter as [B §2][B], storing the functions on labels from $JO_0$ to $JD'_0$ indexed by each later $J$ keeping the past prefixes visible. Its fixation proof uses (2) on the raw table and the fact that both times are in the past. It has no use for full fixation in $O\to T$. The range tests now use the cutoffs $\mathfrak d,\mathfrak b$. The source and image witness labels are at $O$ and $D'$ as before.
* For the graph search and complementary signs in [B §3][B], the only comparisons of images of different representatives use two actual pairings with the same left representative. Apply the comparison just proved to those two inputs. When a pairing is missing, first use late pairing. Reading monotonicity, qualification of $Pv$ by action and its passage by $D'\to T$ are unchanged. The graph record in [B §4][B] uses later true edges for its storage and reading arguments. Its cell can be taken above both cutoffs. All resulting bounds are independent of the length of the present tail.
* For the elementary comparison of segments in [L §6C–D][L] use the old-argument part above. The eligibility of $\mathfrak c,\mathfrak d$ at $T$ follows by the high-position action from $O$ fixing them, and that of $\mathfrak b$ by $D'\to T$. Directedness, comprehension, the collection argument and the interpretation of arithmetic use the unchanged true continuing chain. The remaining ordinary pairs and envelope use their original comparisons. All past data survive the action and subchain operations in compression. None involve the fresh bound names of a command.

This supplies the graph comparison and the usual selected set interpretation under exactly the previous label, record and arithmetic imports. In particular the graph is coded by an actual relation in the interpretation as in B (6). Merely choosing a corresponding name at each step would not suffice.

## 4. The full map before Choice

Use the Zermelo interpretation $W$ and its ZF envelope $N$ with all $W$-subsets of every member of $N$ in $N$, as in [B §§4–6][B]. Let $\kappa,\lambda,\mu$ be the ordinal heights of the segments at $\mathfrak c,\mathfrak d,\mathfrak b$ respectively. These are actual ranks
$$
                    V_\kappa,\qquad V_\lambda,\qquad V_\mu
$$
inside $N$. For the first two use the segment argument for our pair. For the third use the ordinary next pair with critical cell $\mathfrak b$. Transitivity and subset agreement identify the power sets and hierarchy sequences, and the rank theorem in each segment exhausts it.

The graph record for well-founded bisimilarity gives a function $u:V_\lambda\to V_\mu$ in $N$. Indeed we can separate its graph from the product in the ambient interpretation and use subset agreement, exactly as in B. It fixes the lower rank pointwise by the comparison with one extra old argument, and $u(\kappa)=\lambda$ by the comparison of the ordinal defined from $\mathfrak c$ with the ordinal defined from $\mathfrak d$.

**Where the quantifier changes.** Use one fixed formula asserting that the segment at the *second* cell satisfies the formula of code $e$ at assignment $v$. It can describe its set rank and quantify over a satisfaction table there. With paired arguments from below $\mathfrak d$, §3 now compares satisfaction at $\mathfrak d$ and at $\mathfrak b$. The code is fixed by $u$, and an assignment maps entrywise by the comparison of its evaluations at each finite index. The tables exist in the envelope, are correct in $W$ and their tests agree in both interpretations by subset closure. Thus in $N$
$$
                  u:V_\lambda\longrightarrow V_\mu
            \text{ is elementary},\qquad
                  \operatorname{crit}(u)=\kappa,\qquad u(\kappa)=\lambda.
                                                                    \tag{10}
$$
This applies to every code inside $N$. There is no enumeration of separate external degrees here.

Use the ground rank notion of strong inaccessibility in [B §5][B], excluding cofinal maps from lower ranks. It holds at $\mu$ by the next ordinary pair. A map from a lower rank cofinal in $\kappa$ would itself be in $V_\lambda$ and map via $u$ to a cofinal map to $\lambda$ with the same values. Transfer the resulting property of $\kappa$ by $u$ to $\lambda$, where all candidate maps are computed in $V_\mu$. The necessary limit heights and ordinal margins follow from the ZF segments. Restriction of (10) at the critical rank, followed by transfer of each relativization as in B §6, gives
$$
                     V_\kappa\prec V_\lambda\prec V_\mu .
$$
For example $u(V_\kappa)=V_\lambda$ and $u$ fixes its source elements, giving the first inclusion. For the second, transfer the assertion for a supplied formula that the ambient rank and the indicated smaller rank agree on all assignments from the smaller rank. This is uniform on codes by set satisfaction in $N$.

Write the map from the next ordinary pair, restricted to its cofinal target, as
$$
       j':V_{\lambda'}\to V_{\theta'},\qquad
       \operatorname{crit}(j')=\mu,\quad j'(\mu)=\lambda',
       \qquad \sup j'\,''\lambda'=\theta' .
$$
We have $V_\mu\prec V_{\lambda'}\prec V_{\theta'}$ and the ambient comparisons for $j'$ and old parameters below $\mu$ in [D (1)–(2)][D]. The additional ordinary pair gives another rank-inaccessible above $\theta'+\omega$. This is why §2 used $X^2V^i$ and kept the transported $X$ pair. The alignment supplies agreement at $\mu$ itself, which the presence of a larger inaccessible alone would leave open.

## 5. Recovering Choice using two regular endpoints

Here are the exact forcing inputs and the extra lifting argument. Everything in the construction takes place in the ZF envelope. In this section $X_*$ denotes the forcing universe, unrelated to the finite row $X$.

**Iteration imports.** Use [D §§2–4.1 and 10.3][D] for $j'$, with $g(t)$ the first rank-inaccessible above $t+\omega$ and $X_*=V_{g(\theta')}$. The successor dependent choice bounds, agreement of the least choices, support conventions and tail closure there give the parameter-free iteration through $\theta'$ in $X_*$. In particular it is computed below $\theta'$ as in $V_{\theta'}$. The upper master with empty prefix up to $\lambda'$ lifts $j'$ from the direct limit at $\lambda'$ through the inverse limit at $\theta'$. Any condition of $Q_{\lambda'}$ can be spliced before it. Below this master write $M_a=V_a^{X_*[G_{\theta'}]}$. We have
$$
 M_\mu\prec M_{\lambda'}\prec M_{\theta'},\qquad
 J':M_{\lambda'}\longrightarrow M_{\theta'},\qquad
 \operatorname{crit}(J')=\mu,\quad J'(\mu)=\lambda' .
                                                                    \tag{11}
$$
Here $M_{\theta'}$ satisfies ZFC, by the regular-rank stabilization at $\lambda'$ and elementarity. These are imports. They include the singular-height argument for the **upper** pair.

**Regular stages for the lower map.** By the elementary inclusions in §4 the same parameter-free recursion agrees below $\kappa,\lambda,\mu$ and $\theta'$. The stages have heights strictly increasing and cofinal in each respective ordinal, so the three lower endpoints use direct limits. The stage and name data below $\lambda$ are sent by $u$ to the corresponding data below $\mu$, with their restriction and padding maps. By [Hu §16, particularly Lemma 16.2][Hu] regularity is preserved, each lower rank stabilizes with well-orderable size below its endpoint, and later tails do not change these lower ranks. In particular $\kappa,\lambda,\mu$ are inaccessible in $M_{\theta'}$. No assertion about stabilization of the entire power set of an endpoint at that endpoint is used.

**A second master.** Put $\theta=\sup u\,''\lambda<\mu$, by the rank-inaccessibility of $\mu$. Use the graph $u$ in $X_*$. Conditions at the direct limit $\lambda$ are bounded-stage objects in $V_\lambda$. For $q\in G_\lambda$ the prefix of $u(q)$ at $\lambda$ is $u(q\upharpoonright\kappa)=q\upharpoonright\kappa\in G_\lambda$. The image tails to $\mu$ are directed by common strengthenings. For [Hu Lemma 16.1][Hu] check both bounds.

1. At each direct limit $\lambda<\rho\le\mu$, the ground function on $Q_\lambda\subset V_\lambda$ giving the individual bounds on image supports below $\rho$ has bounded range by rank-inaccessibility of $\rho$.
2. For $\lambda\le\tau<\theta$ choose $\xi<\lambda$ with $\tau<u(\xi)$. The image coordinate is determined by $q\upharpoonright\xi$. The set $Q_\xi$ has size below $\lambda$ in the prefix extension by an earlier collapse below $\lambda$, and the injection persists. This gives fewer than the required stage cardinal of possible values since that cardinal is at least $\lambda$. At and above $\theta$ the tails are empty.

The ground master through $\mu$ with empty prefix at $\lambda$ therefore forces $u\,''G_\lambda\subseteq G_\mu$. Pad to $\lambda'$ and splice before the upper master. Both requirements now hold in one extension.

**Full lift.** At either regular endpoint $a=\lambda,\mu$, every condition comes from a stage below $a$. Every element of $M_a$ is the value of a name from such a stage lying in $V_a$, by stabilization and the bounded-name hierarchy. Represent conditions and names with their stage tags. Compare forcing over these two ranks using the translation in [B §9.1][B] and [the uniform argument §4][Union]. For clarity, at these direct limits the verification simplifies as follows.

* Atomic comparisons use forcing at a common stage containing the parameters and condition, by complete inclusions. Include the usual interpretation of equality. Conjunction is componentwise. Negation requires that no stronger condition force the subformula. Existence requires density below the condition of stronger conditions forcing an instance on a bounded name.
* These clauses agree with actual forcing about the rank. For existence take a witness locally and refine to identify its value with a bounded-name value by the forced coverage just proved. The reverse direction uses density. For negation use the forcing theorem with every stronger condition represented at a bounded stage. All these claims are for the respective endpoint forcings, whose resulting ranks the remaining tails preserve.
* Recursion produces, for each formula code, a first-order translation over the corresponding ground rank with the indicated stage parameters. Correctness is induction on codes in the surrounding set model using satisfaction for the two set ranks. It does not require either ground rank to have a truth predicate for itself. Use this for both signs.

Given a decision in $G_\lambda$ on a tuple of bounded names, (10) transfers its translated assertion to the image names and image condition. The latter belongs to $G_\mu$ by the lower master. The pairs of name evaluations therefore define a function, by equality, and give
$$
                U:M_\lambda\longrightarrow M_\mu
            \text{ elementary},\qquad \operatorname{crit}(U)=\kappa,
                         \qquad U(\kappa)=\lambda .               \tag{12}
$$
Take the set of all such pairs using the ground graph and the sets of names. No selection of representatives is required. Canonical ordinal names give the original ordinal action. The range lies in $M_\theta$, by applying the map to lower ranks. Code $U$ by its graph alone. The graph has rank below $\theta+\omega<\mu$, hence is itself in $M_\mu$. This is an important difference between the graph and an ordered pair including its chosen codomain.

The lower argument never asks for a forcing translation at the singular ordinal $\theta$. In particular it does not require a homogeneity argument or an amalgamation of one master for each correctness degree. Equations (11)–(12) establish the required $E_{\rm full}$ inside $M_{\theta'}$.

## 6. The stronger target

In ZFC let $\Phi(p,q)$ say that $p<q$ are inaccessible and there exists **one graph** $f$ such that for every ordinal $\gamma$ there is an extendible $d>\max(\gamma,q)$ with
$$
                  f:V_q\to V_d\text{ elementary},\qquad
                  \operatorname{crit}(f)=p,\qquad f(p)=q .
$$
Use set satisfaction throughout. Let $T^+$ add to ZFC the single assertion
$$
                  \forall\alpha\ \exists p>\alpha\
                  \forall\beta\ \exists q>\beta\ \Phi(p,q).
                                                                    \tag{13}
$$
The argument actually gives
$$
                         \mathrm{PA}+F\vdash R(T^+).               \tag{14}
$$

**Proof.** Work in the outer ZF extension with $M=M_{\theta'}$. The elementary inclusions are
$$
                M_\kappa\prec M_\lambda\prec M_\mu
                              \prec M_{\lambda'}\prec M .
$$
The first two follow from (12) as for the ground ranks. In particular the restriction to the critical rank is pointwise the identity by rank induction, using elementarity and preservation of ranks. The others are (11).

First $M$ regards $\mu$ as extendible. For each $\mu<\alpha<\lambda'$, the restriction of $J'$ to $M_\alpha$ has rank below $\theta'$ and maps elementarily into $M_{J'(\alpha)}$ with critical point $\mu$ and $J'(\mu)=\lambda'>\alpha$. This follows from (11) on the set satisfaction assertion. It witnesses the required existential in $M$. Reflect to $M_{\lambda'}$ with $\mu,\alpha$ fixed. This covers every such $\alpha$ in $M_{\lambda'}$, so that rank regards $\mu$ as extendible. Transfer the universal assertion back to $M$.

Now for any $\gamma<\mu$, in $M$ we can use $d=\mu$ for the target requirement with parameters $U,\kappa,\lambda,\gamma$. All four parameters are in $M_\mu$ by the graph bound in §5. Reflect into $M_\mu$. Its targets are therefore unbounded there for the **same** $U$. Transfer this universal statement back up to $M$, giving $\Phi(\kappa,\lambda)$.

For every $\beta<\lambda$, the statement $\exists q>\beta\ \Phi(\kappa,q)$ holds in $M$ and hence in $M_\lambda$. Transfer the universal quantification over $\beta$ back to $M$. Finally reflect the existence of such a $p$ above each $\alpha<\kappa$ to $M_\kappa$ and transfer the universal assertion back. This proves (13). In these arguments neither the omitted height of the reflecting rank nor an unbounded truth predicate is a fixed parameter.

**Named consequence.** [Bagaria and Lücke, corrected Lemma 8.1][BL] shows that an elementary map from $V_q$ into $V_d$ at cardinals with the indicated critical image gives almost hugeness of $p$ with target $q$. Thus (13) implies a proper class of **super almost huge** cardinals, in the sense of arbitrarily large almost huge targets for each such cardinal [Tsaprounis §2.1][Ts]. For the arithmetic translation use the first-order tower-of-measures formulation of almost hugeness. We make no equivalence claim between that theory and $T^+$.

**Uniformity.** The formula (13) is fixed. The new comparisons use fixed auxiliary formulas, including satisfaction for set structures. For an arbitrary proof of a halting assertion use the finite selection and PA proof-line verification of [the audit, final coding section][Audit] and [B §10][B]. The additional histories in §2 are a fixed number of transported configurations at the same full height. The maximum of the required prefix ranks and the closure costs for any supplied finite list is computed by the old syntax induction. The forcing construction and its induction over codes concern sets in the ZF envelope. The condition constructed in §5 forces a set model of $T^+$, with its entire ZFC scheme checked by set satisfaction as in D. Soundness for the supplied proof and arithmetic absoluteness for set forcing give the same halting assertion in the envelope. Bounded agreement on the common bottom numbers returns a computation to the arithmetic doing the construction. This is the same proof transformation as before with an extra fixed derivation inside the envelope. It is conditional on those uniformity proofs, including their treatment of nonstandard proof codes.

**Comparison.** $T^+$ proves $R(E_{\rm full})$. Choose one witness to the full-map assertion and then a larger inaccessible using (13). Its rank contains the witnesses and verifies the set-satisfaction tests. Also $E_{\rm full}$ proves $R(D_\omega)$ by [the earlier note §6][Union]. Here $D_\omega$ is ZFC plus one sentence requiring for every positive $n$ inaccessible $p<q<d$, $q<t<d$, and an elementary $i:V_q\to V_t$ with
$$
 \operatorname{crit}(i)=p,\quad i(p)=q,\quad \sup i\,''q=t,\qquad
 V_p\prec V_q\prec V_t\prec_{\Sigma_n}V_d .
$$
For clarity, given (10) in ZFC let $\theta=\sup u\,''\lambda$. Then $V_\theta\prec V_\mu$. For each formula, bound the least witness ranks for tuples from $V_\alpha$ in $V_\lambda$ by some $\beta<\lambda$ using inaccessibility. Transfer the assertion about this bound to $u(\alpha),u(\beta)$ in $V_\mu$. These bounds cover all parameters in $V_\theta$, giving the claim by the witness criterion. The cofinal restriction gives $V_\kappa\prec V_\lambda\prec V_\theta$. For each internal $n$, the sentence asking for this cofinal configuration with target $\Sigma_n$-correct in the evaluating universe holds in $V_\mu$ and so in $V_\theta$ and $V_\lambda$. Its witness in $V_\lambda$ gives the requested configuration in $V_\theta$ with $d=\lambda$. The partial truth formula is constructed on codes inside ZFC and checked by satisfaction on sets. Thus $V_\theta$ models $D_\omega$. Each of the comparisons of reflection principles is strict over PA if the respective stronger theory is consistent, by second incompleteness. No reversal for F is asserted.

### 6.1. A simultaneous range conclusion

Here is a further clause that can be checked separately. Write $\operatorname{Cov}(a,b)$ for
$$
 V_b=\bigcup\{\operatorname{ran}(f): f:V_a\to V_b
             \text{ elementary},\ f(\operatorname{crit}(f))=a\}.
$$
The critical point in this union may vary. We can conjoin $\operatorname{Cov}(p,q)$ to $\Phi(p,q)$ in (13).

First, in the ground structure, every $x\in V_\lambda$ is in the range of such an $h:V_\kappa\to V_\lambda$. Use the fixed auxiliary formula of two cutoffs and a set asserting that such a graph exists on their two ranks with the set in its range. At $\mathfrak d,\mathfrak b,u(x)$ the witness is $u$. Section 3 reflects the formula to $\mathfrak c,\mathfrak d,x$. This quantifies over the graph instead of naming $u$ as a fixed parameter. Any resulting graph is a subset of $V_\kappa\times V_\lambda$ in $W$, so is available in $N$ by subset agreement and belongs to $X_*$ by its rank.

Work now at $Q_\lambda$ in $X_*$. Fix a name $\tau$ from a bounded stage in $V_\lambda$, and an arbitrary condition $q$. Put them at a common bounded stage $\xi<\lambda$, carrying the name by canonical translation. Use the preceding range assertion for the single tuple of the stage and those representatives. We obtain $h:V_\kappa\to V_\lambda$ with $h(p_0)=\kappa$ at its critical point $p_0$, and
$$
                   h(\eta,q_0,\sigma)=(\xi,q,\tau)
$$
in tuple notation. Elementarity with the defining recursions shows that the preimages are a corresponding stage, condition and name. The ranks and the regular direct limits at $\kappa,\lambda$ have the same agreement as in §5. Here $p_0$ is rank-inaccessible by the same cofinal-map argument as §4. The critical restriction gives $V_{p_0}\prec V_\kappa$, so the recursion is cofinal there too and $Q_{p_0}$ is a direct limit. In particular the prefix identity needed for the master holds.

Apply the two regular endpoint argument of §5 to $h$ at $\kappa,\lambda$. Splice $q_0$, padded to $\kappa$, before the resulting master. This forces $h\,''G_\kappa\subseteq G_\lambda$, and hence $q\in G_\lambda$. Take a common refinement below $q$ and this splice. It forces that the lift sends the value of $\sigma$ to the value of $\tau$. The lift may depend on the starting condition. This proves density for each bounded name. The forcing theorem and local bounded-name coverage give the universal claim. No simultaneous master for all $h$ is needed.

The full extension preserves $M_\kappa$ and $M_\lambda$. Each graph remains a witness, as its elementarity concerns these two set structures. It lies below $\mu$ and is present in $M$. Hence $M\models\operatorname{Cov}(\kappa,\lambda)$. The two final reflections in §6 work with the extra conjunct.

For example every club in $p$ belongs to the range of some such $f:V_p\to V_q$. Its preimage is club in $\operatorname{crit}(f)$, and $f$ fixes every ordinal below that point. Closure places the critical point in the given club. Thus stationarily many cardinals below $p$ are almost huge with target $p$, by [BL, Lemma 8.1][BL]. The range statement does not assert that a single critical point works for every input, or that all subsets of $V_q$ are covered.

## 7. What remains open

The most valuable audit targets are (9) inside the full graph-record argument and the regular-stage forcing translation under the upper master. The lower conclusion about the full ground map can be checked independently of the recovery of Choice. The closest prior arguments are [Hu §§5–9 and 15–16][Hu], [the old graph proof][B], [the earlier crossing analysis][Shared] and [the linear row calculation][Linear]. See also [the project literature review][Lit]. I make no priority claim.

A tempting continuation is to pair labels **at** $\mathfrak d$ as well. Their cells are still fixed by the relaxed high witnesses. Relations there can code subsets of $V_\lambda$. A proof would need an extensional representation and a graph on the power sets. Even a successful ground construction would leave a serious forcing issue. A lift measuring all subsets available at the direct limit $\lambda$ need not measure those added at the next stage, which can add sequences of length $\lambda$. The regular-stage argument here only stabilizes ranks **below** $\lambda$. No reflection claim for ZFC plus a huge cardinal follows from the proof given here.

**Decision. Continue on F.** The critical finite interaction is the simultaneous availability of independent rows at the two original marks $U_0,U_1$ and at the transported block. It permits the genuine first-position witness while the longer witnesses retain only the shorter fixed interval. The new interaction occurs entirely in the proof of the original problem. The first question for a stronger bound is whether the extra subsets can be handled through the recovery of Choice.

[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[Audit]: ../full-domain-triples/reports/F-lower-bound-audit.md
[B]: ../exact-structural-reflection/F-bounded-embedding.md
[D]: ../exact-structural-reflection/F-super-A2.md
[Linear]: F-linear-columns.md
[Shared]: F-shared-columns.md
[Union]: F-uniform-reflection.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[BL]: https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf
[Ts]: https://myria.math.aegean.gr/~ktsap/ultrahuge_cardinals.pdf
[triple]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[Lit]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
