> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/crossings.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Two successive crossings in the lower-bound construction

Paper argument for F. The finite construction below extends [the crossing lemma][F] by an additional internal column and pair. It puts a column with **weakened** eligibility inside the interval fixed by the high witnesses of the graph construction. It does not yet supply an extra ordinary eligible cell or a stronger large-cardinal reflection theorem. Section 4 identifies a problem with a tempting use of the additional column.

## 1. Finite conventions and the result

Use the full-domain triples algebra of [F §1][F], with levels ordered by the cube preorder. Composition acts rightmost first. For a word $J$ of left translations and a row $L$, the transported row satisfies $(J\triangleright L)J=JL$. Write $A\to B$ for an ordinary column edge. An edge $A\to_x B$ allows fixation only below $x\le A_0$ at positions two and higher, with genuine fixation below $A_0$ at position one. As in [F], witnesses at position $i$ take $A_j$ to $B_j$ for $j<i$ and take $B_{i-1}$ at most to $B_i$. In all cases $A_H<B_0$.

Use a marked initial column $S$ of height $H\ge8$, and any old history $S\to V^0\to V^1\to\cdots$ obtained before the fresh blocks of [F §2][F]. The construction gives single rows $X,Y,P,Z,H^*$ and columns
$$
 U=XS,\quad R=PS=YU,\quad H^*=Z\triangleright P,\quad H^*S=ZR,
$$
with two thresholds $s,t$ such that
$$
 S_H<s<U_0,\qquad U_H<t<Ys<R_0,\qquad R_H<Zt<ZR_0.
$$
In addition to $S\to U,S\to R,S\to H^*S$ there are
$$
                 U\to_s R,\qquad R\to_t H^*S.                    \tag{1}
$$
There is an ordinary continuing chain $T^i$ supporting the original pair for $X$ transported by $Y^2$, with critical column still $S$, and
$$
        S\to T^0,\qquad R\to_{Ys} T^0,\qquad YR\to T^0.       \tag{2}
$$
The chain and its past survive under $(H^*)^2$. Consequently at the final chain $(H^*)^2T^i$ the graph anchors $H^*R,(H^*)^2R$ have edges
$$
 H^*R\to_{H^*t}(H^*)^2T^0,\qquad
 (H^*)^2R\to_{(H^*)^2(Ys)}(H^*)^2T^0 .                            \tag{3}
$$
The entire column $H^*U$ lies below the first threshold. At $H^*R$ it has the weaker edge with threshold $H^*s$ by (1). Also the transported original pair for $X$ has critical column exactly $(H^*)^2 S$.

## 2. Reserving a second block

Use letters $A,D,c,d,u,M_i$ of [F §§1–2][F] for the first calculation. Thus $X=D\triangleright A$, $U_i=D L_i$, $L_i=AS_i$, and
$$
 X^2x<Dd\ (x<u),\qquad L_0=u,\quad L_H<c,\quad U_1=M_1.
$$
Use also its $s$ and $Z_i$ fixing below $L_i$, with $Z_iL_i=c$ and $Z_0\cdots Z_i c<d$ for each $0\le i\le H$. In particular $Z_i c<d$ by extensivity.

Insert fresh marks with the following order.
$$
 d<e<b<k<m<B<K<M<N<M'_H<N'_H<\cdots<M'_0<N'_0<M_H.
$$
Here $e$ is just the name of a mark. Take $A':s\to b\to k$ full below $k$ into $m$, and $W':c\to b\to k$. Set
$$
 J'=A'W',\quad L'_i=A'L_i,\quad Z'_i=J'\triangleright Z_i.
$$
Then $J'L_i=L'_i$, $J'c=k$ and $J'x<m$ for $x<b$. Hence $Z'_i$ fixes below $L'_i$, takes it to $k$, and $Z'_0\cdots Z'_i k<m$. Also $b<L'_0<\cdots<L'_H<k$.

Take $C'_i:k\to M'_i\to N'_i$ and put
$$
 R'_i=C'_i\triangleright Z'_i,\qquad D'_i=R'_0\cdots R'_i,
 \quad D'_{-1}=1,\quad D'=D'_H.
$$
Each $R'_i$ fixes below $L'_i$, sends it to $M'_i$ and sends $M'_i$ strictly below $N'_i$, because $Z'_i k<m<M'_i$. By descending block order $D'M'_H<N'_0$, and all displayed levels through $N'_0$ survive $D$. Define
$$
 Y_0=D'\triangleright A',\qquad Y=D\triangleright Y_0,\qquad P=Y\triangleright X.
$$
Then $Ys=Db$, $R_i^{\rm col}=YU_i=DD'L'_i$ and $R_0^{\rm col}=DM'_0$. Below, omit the superscript on this column $R$. For $x<b$ we have $Y^2(Dx)=DD'(A')^2x<DD'm$. The adjusted row has the same prefix properties as (4) of F. Indeed the witness at position $i+1$ for $(s,L_0,\ldots,L_H)$ is $D'_{i-1}\triangleright A'$, with next bound $D'_{i-1}m<D'_{i-1}M'_i$. Transport by $D$ and drop the first coordinate. The independent position-one argument uses $u\to b\to k$ transported by $D$ and $s\to u\to M_1$ transported by $Y$. Here $Dk<R_0$. This gives $U\to_s R$. Also $S\to R$ by transport.

Use $t=De$, so $U_H<Dc<t<Db=Ys$. For the last adjustment apply the unmarked-input calculation [F (4)][F] to
$$
        e<L'_0<\cdots<L'_H<k<m<B<K<M<N
$$
with the $Z'_i$ just constructed. The resulting single row $Z_0^{\rm row}$ starts at $e$, sends $e$ to $B$, sends $L'_0$ to $M$, and has square below $N$ on inputs below $B$. Put $Z=(DD')\triangleright Z_0^{\rm row}$. Since $D'$ fixes $e$, this starts at $t$, with $Zt=DD'B$ and $ZR_0=DD'M$. The adjusted column starts with $(t,R_0,\ldots,R_H)$, and dropping $t$ gives all but the independent position-one witness in the second edge of (1).

For that witness the following elementary composition rule is useful. If $L$ fixes below $a$, $La=b$, $Lb<c$, and $Q$ fixes below $b$, $Qb=c$, $Qc\le d$, then $Q\triangleright L$ fixes below $a$, takes $a$ to $c$ and takes $c$ below $d$. Apply the rule to the following two pieces.

* $Z'_0$ takes $L'_0$ to $k$ and $k$ below $m$. Compose as above with a marked $k\to B\to K$. Transport by $DD'$ to get $R_0\to Zt\to{}<DD'K$.
* A marked $e\to b\to k$ transported by $D$ gives $t\to Ys\to Dk$. A marked $s\to u\to M_1$ transported by $Y$ gives $Ys\to R_0\to R_1$. Since $Dk<R_0$, composition gives $t\to R_0\to{}<R_1$. Transport this by $Z$.

As $DD'K<ZR_0$, one more composition gives the required position-one witness. This proves (1). Finally $S\to H^*S$ follows by transporting $S\to R$ by $Z$.

## 3. Survival and alignment

Set $W^i=X^2V^i$ and $T^i=Y^2W^i$. As in [F §2][F], $U\to W^0$ and $X^2S\to W^0$. All coordinates of $W^i$ have the form $Dx$ with $x<d$, so $T^i$ are below $DD'm$. The same bound holds for the earlier transported history. Also $YR=Y^2U\to T^0$ by transport. The composition $U\to_s R\to YW^0$, followed by transport by $Y$, gives $R\to_{Ys}T^0$. Now $S\to R$ composes with this last edge to give $S\to T^0$ because the second witnesses fix $S$ pointwise. All of (2) follows.

For the final transport use
$$
 P^2t<P^2(Ys)=YX^2s<Y(Dd)=DD'A'd<DD'k<Zt.
$$
All terms are ordinary by the previous bounds. In particular for $w<DD'm$,
$$
 (H^*)^2 w<(H^*)^2(Zt)=ZP^2t< Z^2t<DD'N.
$$
Transport the second edge of (2) by $(H^*)^2$ for the second edge of (3). For the first, compose $R\to_t H^*S\to H^*T^0$ and apply $H^*$. This proves the finite result.

## 4. What is missing

In the terminology of [the one-pair proof][L], consider the intermediate cell with boundary $p=s$ and first six coordinates from $U$. Its upper end is below $t$. At $R$ we have a position-six witness from $U$, but its guaranteed fixation threshold is $s$, not $U_0$. At position one the threshold is the genuine $U_0$. The same holds at $H^*R$ of the corresponding image cell. The extra pair in (2) is organized so that the first threshold $Ys$ is above the entire intermediate cell. These facts may help in arranging the source beyond the first successor rank. They do not by themselves give the missing interpretation.

In particular the obvious proposal to replace fixation below $A_0$ in eligibility and storage by fixation below the cell boundary $p$ fails at a specific inference. In [L §4][L], if $Q$ is the eligibility action and $W$ the storage action, then $Q\triangleright W$ is supposed to act by extension at time $T_0=QA_0$. With the weaker requirement one only knows fixation below $Qp$, which can be strictly smaller. Position one alone does not carry the stored rejection test of rank four. Changing the comparison of labels to ignore all coordinates other than $p$ also changes the eligibility guard on the two low-qualified arguments, so the monotonicity proof of [L §§2–3][L] would require new justification. The second edge in (3) is itself weakened, unlike the corresponding edge in the single crossing, though its guaranteed fixation extends past $(H^*)^2 U$. No improvement to arithmetic reflection or to the large-cardinal interval is asserted.

[F]: ../columns-and-reflection/F-full-rank.md
[L]: ../../../lean/cardinals/ONE-PAIR.md
