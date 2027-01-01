> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normality/columns.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# An intermediate rank from one extra inequality

This is a conditional reduction using the column and action notation of [F §§1–4][F], its graph and interpretation imports, and the endpoint argument [K §3][K]. The additional inequality below is **unproved**. The conclusion is a map on larger ground ranks. Agreement about the actual successor forcing is a separate question.

## 1. The hypothesis

Fix any height and tail length required in [F]. Use a marked starting column $S$ of height $H\ge8$ and a history
$$
                      S\to V^0\to V^1\to\cdots
$$
carrying the higher pairs and ZF envelope. Choose the following marks above the entire history, with auxiliary marks inserted as specified below,
$$
 r<v<w<s<u<c<d<b<k<m<n<M_H<N_H<\cdots<M_1<N_1 .
$$
Take rows $B_0:S_0\to r\to v$ and $T:r\to u\to c$ with the full-domain estimates into $w$ and $d$ respectively. Put $A=T\triangleright B_0$. The extra requirement on the choices is
$$
                             A^2s<b.                         \tag{*}
$$
Allow any finite number of additional marks between $w$ and $s$ or $s$ and $u$ if useful. We need configurations for arbitrarily large trials, with the same internal uniformity as in [F].

The issue with (*) is the argument $s$. For $x<r$ we have $A^2x=T B_0^2x<c$ by transport and the full bound for $B_0$. But $T$ skips the whole interval $[r,u)$, so this calculation does not cover $s$. The row $A$ starts at $S_0$ and sends $S_0$ to $u$ and $u$ to $Tv$. The interval hypothesis in F chooses some rows for marked triples and need not hold on this particular transported row.

## 2. Two sets of adjustments

Apply the first calculation of [F §1][F] to $B_0$ with first hit $r$ and second hit $v$. Reserve an extra mark between $r$ and $v$. Its descending block of $H$ pairs goes **above** $N_1$. Denote the adjustment by $E$, so that $E$ fixes through $r$ and preserves all the displayed marks. Thus $B=E\triangleright B_0$ gives
$$
                   R=BS=EB_0S,\qquad S\to R.
$$
The old chain $W^j=B^2 V^j=E B_0^2 V^j$ carries the ordinary $B$ pair with anchors $R,B^2S$, both leading to $W^0$. This follows by applying $B^2$ to $S\to V^0$ for the second anchor, and applying $B$ to the composite $S\to R\to BV^0$ for the first. The entries of this chain and its carried history are $Ex$ with $x<w$.

For the next adjustments work **before** $E$. We want a single column with entries obtained from
$$
                         L_i=AS_i=T B_0 S_i.
$$
In particular $L_0=u$ and $L_H<c$. We first supply actions $Z_i$ fixing below $L_i$, sending $L_i$ to $c$, and satisfying $Z_0\cdots Z_i c<d$.

Insert marks $a<t_H<\cdots<t_0$ between the old history and $r$. Choose rows $W:a\to r\to v$ and $K:v\to u\to c$. The action
$$
                            F_0=T K B_0 W
$$
agrees with $A$ on $S$, sends $a$ to $c$, and sends every $x<r$ below $d$. Indeed $Wx<v$, $B_0Wx<w<u$, $KB_0Wx<c$. Take $Z_i^*:S_i\to a\to t_i$ full into $t_{i-1}$, where $t_{-1}=r$. Then $Z_0^*\cdots Z_i^*a<r$. The actions $Z_i=F_0\triangleright Z_i^*$ have the required properties.

For $1\le i\le H$ take marked $C_i:c\to M_i\to N_i$, and put
$$
    D_i=(C_1\triangleright Z_1)\cdots(C_i\triangleright Z_i),
                  \qquad D_0=1,\qquad D=D_H.
$$
Each factor fixes below $L_i$, sends $L_i$ to $M_i$, and sends $M_i$ below $N_i$, since $Z_i c<d<M_i$. Thus $D$ fixes through $u$ and $D M_H<N_1$ by the descending order of the block. Set
$$
 X=(ED)\triangleright A,\qquad J=(ED)\triangleright T,
                    \qquad U=EDL.
$$
Here $X,J$ are single rows. We have
$$
 U=XS=JR,\qquad S\to U,\qquad R\to U,\qquad
          U_0=Eu,\qquad U_1=EM_1.                              \tag{1}
$$
For $i>0$, $U_i=E D_{i-1} M_i$. At position $i$ use $(ED_{i-1})\triangleright A$ on $S$, and $(ED_{i-1})\triangleright T$ on $R$. Both agree with the desired prefix. The bounds for the next coordinate before these truncated adjustments are
$$
       A^2S_{i-1}=T B_0^2S_{i-1}<c,\qquad
                  T^2 B_0S_{i-1}<d .
$$
For the second inequality $B_0S_{i-1}<v<u$ and $T$ is full. These witnesses fix below $S_0$ and $R_0=r$ respectively.

## 3. The two ordinary pairs and the crossing

Put $C^j=J^2W^j$. All coordinates are below $EDd$ by $T^2x<d$ for $x<w$. Transport the $B$ pair by $J^2$. Its critical column is still $S$ because $J$ fixes below $r$. Its first image is $J^2R$. The ordinary $J$ pair has critical column $R$ and anchors $U,J^2R$. Both lead to $C^0$. For the first anchor apply $J$ to $R\to U\to JW^0$, using $R\to W^0$. For the second use $J^2$ on $R\to W^0$. All these edges are ordinary.

Use the second calculation [F §1, (4)][F] at $s,L_0,\ldots,L_H,c,d,b,k,m,n$ with the $Z_i$. Denote the resulting row by $Y_0$, and put
$$
          Y=(ED)\triangleright Y_0,\qquad z=Es,\qquad P=Y\triangleright X .
$$
We have $R_H<z<U_0$, $Yz=EDb$, $YU_0=EDm$, $Y^2z<EDn$, and
$$
                  U\to_z PS=YU,\qquad S\to PS,\qquad R\to PS .
$$
Indeed $Y$ fixes $S,R$, and the high witnesses follow from the augmented column calculation. For position one transport the marked $u\to b\to k$ by $ED$, and the marked $s\to u\to M_1$ by $YE$. Compose as in [F §2][F], using $U_H<EDc<Yz$ and $EDk<YU_0$.

The only use of (*) is in the visibility estimate
$$
              X^2z=ED A^2s<EDb=Yz .
$$
It follows that $P^2q<P^2(Yz)=Y X^2z<Y^2z<EDn$ for every $q<EDd$. Hence the entire history at the $C^j$ survives the second transport by $P$.

Take $O=PU$, $D'=P^2U$, $T^j=P^2C^j$, and $\ell=Pz$. Then
$$
 O\to_\ell T^0,\qquad D'\to T^0\to T^1\to\cdots.
$$
The first edge comes from $U\to_z PS\to PC^0$ by applying $P$, since $S\to U\to C^0$. The second comes from $U\to C^0$. At $O$ the three columns $S,PS,PR$ have true edges to $O$, using $S\to PS$, $PS\to PU$, and $PR\to PU$. They are strictly separated in this order, and $(PR)_H<\ell$. Their $P$ images are ordinarily eligible at $D'$. The two ordinary pairs transported to the present by $P^2$ have critical columns **$P^2S$ and $P^2R$**. An additional final move off the base as in [F §2][F] preserves these statements.

## 4. Ground consequence and limits

Use the first six coordinates with endpoint boundary at each of $S,PS,PR,P^2S,P^2R$. Write their heights, in the same order, as $\kappa,\lambda,\alpha,\mu,\beta$. The order $PR<P^2S$ follows from $R_H<PS_0$. Apply [F §3][F] with all three source cells as distinguished arguments and the endpoint graph range of [K §3][K] through the cell of $PR$, inclusive. All three source cells are fixed by the high witnesses, and the graph can be recorded above the cell of $P^2R$. The position-one check and the passage of the image labels along $D'\to T^0$ are unchanged. This gives the ambient comparison with
$$
                (\kappa,\lambda,\alpha)\mapsto(\lambda,\mu,\beta).
$$
The two upper ordinary pairs supply actual rank-inaccessible heights $\mu,\beta$ and the rank identifications there. The source segment identification at $PR$ can also be obtained by reflecting the fixed assertions that the segment at $P^2R$ represents a full set rank and that its height is rank-inaccessible. These assertions can be expressed in the ambient interpretation by quantifying over the hierarchy and using the defining predicate of the segment on representatives. The hierarchy, power sets and cofinality tests agree by the usual envelope argument. Strictness between successive separated cells uses comprehension at the lower cell, which represents its entire lower well-founded rank, an element of the higher segment. Thus
$$
                 \kappa<\lambda<\alpha<\mu<\beta .
$$
Exactly the simultaneous comparison with coded assignments of [K §3][K] now gives
$$
        t:V_{\alpha+1}\longrightarrow V_{\beta+1},\qquad
        \operatorname{crit}(t)=\kappa,\quad
        t(\kappa)=\lambda,\quad t(\lambda)=\mu,\quad t(\alpha)=\beta .
$$
One may equally use only its restriction to $V_\alpha$. Its restriction through $V_{\lambda+1}$ gives the earlier endpoint map by the single graph selection.

Two gaps remain for the proposed huge lower bound. First, the finite inequality (*) was assumed. Second, a lifting argument using this graph would still need agreement on the actual successor iterations and name levels at $\lambda$ and $\mu$. In particular the ordinary pair starting at $P^2S$ has first image $P^2J^2R$, which is strictly above $P^2R$. The segment comparison from that ordinary pair alone does not give $V_\mu\prec V_\beta$.


## 5. How much room would suffice

One can avoid proving agreement of the whole iteration inside either new rank. Here is the precise additional size condition using [the earlier calibrated iteration][T]. Use the upper pair at $\mu$ and the original pair through $\lambda+1$ as in [T §2][T]. Write $Q_{\lambda+1}$ for the **actual** stage, and include its order, top, the projection and padding to the previous stage, and the bounded-name tags for $V_\lambda$ in a tuple $D_\lambda$. Define $D_\mu$ correspondingly. A sufficient assumption in addition to (*) is
$$
                          D_\lambda\in V_\alpha.                 \tag{5}
$$
In particular, this is automatic if the certified stopping rank $\rho_\lambda$ in [T §2.3][T] is at most $\alpha$, since the relevant stage data are bounded below $\rho_\lambda$. Condition (5) only asks for the particular stage and auxiliary data. There is no estimate here forcing $\rho_\lambda\le\alpha$.

Indeed $D_\lambda$ and $D_\mu$ are uniformly specified in the ambient interpretation by taking the indicated stages of the iterations in the certified stopping ranks. The only additional common parameters for that definition are fixed below $\kappa$ by [T §2.2][T]. These ranks compute the actual stages by the certification lemma. Apply the ambient comparison to the fixed test identifying the tuple at the named endpoint, with the tuple itself as a paired argument by (5). Thus $t(D_\lambda)=D_\mu$. This use of ambient truth avoids any claim about the least successor choice *computed inside* $V_\alpha$.

Here are further details of the conditional conclusion. Code names for subsets of the stabilized rank at $\lambda$ by relations between conditions in $Q_{\lambda+1}$ and the old bounded name tags for elements of that rank. The names for the elements still suffice, since the extra stage preserves the open rank. All such relations, their sets of codes and their finite tagging data lie below $\alpha$ by (5) and rank-inaccessibility. The same holds at $\mu,\beta$ by the tuple comparison. Membership in a top value is given by the density test of [K §6][K], now using projection of conditions for equalities of old bounded names. For equality require the same forced memberships at all stronger conditions. The mixed and existential clauses there use all relations as codes. These are tests on the indicated sets. In particular induction on formulas can use set satisfaction on the ground ranks, with no agreement on any later forcing required.

Use [K §6, last two paragraphs before the decision][K] to add the master at coordinate $\mu$. The source filter at $\lambda+1$ is already present at $\mu$. Its image conditions agree with the target filter on the lower projections by the old master. Directedness and the bound on the number of possible values there give the extra master, still below the higher master stage. As in that argument, after the successor stages the later tails preserve both entire power sets. Transferring the tests on the name codes gives the elementary map of the full successor ranks in the final ZFC model. Its graph is available there by the rank bounds. The seed argument of [K §3][K] now yields a huge measure, this time in ZFC.

Thus the two missing assertions for this route can be taken to be (*) and (5). This is a sufficient condition subject to the previous interpretation and forcing imports. Neither assertion is derived here from F.

[F]: ../columns-and-reflection/F-full-rank.md
[K]: ../columns-and-reflection/F-coverage-and-endpoint.md
[T]: ../columns-and-reflection/F-truth-above-the-image.md
