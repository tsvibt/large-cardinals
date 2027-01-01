> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-shared-columns.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: open. Changes at import: 4 links remapped. Not peer reviewed.

# Can a second column extend the graph past its endpoint?

27 December 2026 · Paper analysis of the lower bound for F

**Status.** I get a sufficient configuration for the next reflection bound and two obstructions to obtaining it by ordinary transport. The main unproved step is entirely about finite columns. I can realize the extra crossing at height one. I have no argument through the fixed number of positions needed in §5, and therefore no unconditional proof here of the stronger lower bound.

The finite question stays F. In a finite left-distributive algebra with left identity and right zero $e$, require $L_x^3(y)=e$ to be a total preorder. Mark arbitrarily many distinct levels below $\delta(e)$. Each increasing marked triple $a<b<c$ needs a row starting at $a$ and taking $a$ to $b$ and $b$ to $c$. For every further mark $d>c$ such a row must be available sending every ordinary $i<c$ below $d$. The 31-label example and the fresh-row construction are in [Two copies, §1][L]. Nothing about columns, interpretations or agreement predicates is added to F.

## 1. Moving the endpoint inside the graph

Use [the graph proof, §§2–6][B] with the finite comparison and record machinery of [the lower audit][A]. A column $S$ of height $H$ is a strictly increasing list $S_0,\dots,S_H$ of ordinary levels. An edge $S\to U$ requires $S_H<U_0$ and, for every $1\le i\le H$, an action fixing below $S_0$ which sends $S_j$ to $U_j$ for $j<i$ and sends $U_{i-1}$ at most to $U_i$. Edges compose and transport under actions while visible.

In the ordinary graph seed, $c$ is a cell at the start of $S$, its image $d=Pc$ starts at $O_0$, and $O\to T$, $PO\to T$ lead to the same continuing chain. The pairing from [B §3][B] reaches all labels whose cells lie strictly below $O_0$. It cannot take the cell $d$ itself as a fixed source input. This prevents applying the comparison to the satisfaction table for the entire source segment with cutoff $d$.

Here is a sufficient change in the **proof configuration**. Retain the same two edges, row $P$, past data, continuation, independent larger pair and final ZF envelope as in [B][B] and [the super-$A_2$ draft][D]. Assume

* $c$ and $d=Pc$ are both eligible at $O$, $P$ fixes below $p_c$, and $c<d<Pd$ in the strict cell order,
* the whole cell $d$ lies strictly below $O_0$,
* the larger pair and envelope are above $Pd$.

At height sufficient for all the fixed tests in §5, including position seven, the graph argument goes through with its source restricted to cells below $d$ and its target to cells below $Pd$. The earlier parameter still stores the action on labels at $O_0$ with output time $(PO)_0$. The cutoffs in the signed graph test are now the cells $d,Pd$. Their comparison to input cells is preserved and reflected by simultaneous action. For the fixation check in [B §2][B] both times are still in the past. In the one-edge pairing step from $O$ to a final column the position-seven witness fixes all cells below $d$, since it fixes every coordinate below $O_0$. No extra domain is needed for the graph record.

The gain is in the **comparison**. For a high-position witness $Q$ of $O\to T$, write $I=Q\triangleright P$ for the transported action, so $IQ=QP$. Now $Qd=d$, whence
$$
                           Id=Q(Pd).
$$
Both cells have the required eligibility, using $P$ on eligibility at $O$ and then the edge $PO\to T$. Thus the proof of [B §3, (4)][B] permits the additional moving cell parameter $d$ on the left and $Pd$ on the right. The comparison for $c,Pc$ works at the same time. Equalities of cells require no preorder argument. For the paired labels the old inequality $Ix\preceq Qx'$ at the common extension is unchanged. This is what fails at the ordinary endpoint.

Let $N_c,N_d$ be the two ordinary ZF segments, with ordinal heights $\kappa,\lambda$, inside the larger ZF envelope $N$. The segment argument uses $c$ eligible at $O$ and $d$ eligible at $PO$. That still holds by transport. The comparison with the additional parameter transfers the fixed assertion that $N_d$ equals an actual rank to the same assertion for $N_{Pd}$. More explicitly, the hierarchy witnessing $N_d=V_\lambda$ is available in $N$ and correct in the ambient Zermelo interpretation $W$ by subset agreement. Express the segment by its well-founded representatives at the designated cell. Its ordinal height and a hierarchy up to that height are a fixed assertion in the label interpretation. At $Pd$ the resulting ordinal $\mu$ and hierarchy compute the same rank as in $N$, since the cell is inside the envelope and all the relevant ordinals and subsets agree. This identifies $N_{Pd}=V_\mu$.

The graph restricted to $N_d$ therefore gives
$$
                 u:V_\lambda\longrightarrow V_\mu,\qquad
                 \operatorname{crit}(u)=\kappa,\qquad u(\kappa)=\lambda .
$$
The critical-point calculation uses the old comparison. For elementarity use the one fixed set-satisfaction test at the moving segment $d$, with an arbitrary formula code and assignment in $N_d$. Their images are the same code and the pointwise image assignment, as in [B §5][B]. The target test is satisfaction at $Pd$. All internal codes are covered. This replaces the old passage to a possibly shorter cofinal target. The test with the segment parameter is essential.

To check the endpoints, a cofinal map from a lower rank into $\kappa$ would belong to $V_\lambda$ and contradict the restriction of $u$ to a sufficiently high source rank. Thus $\kappa$ is rank-inaccessible in the choiceless sense of [B §5][B]. Transfer at the critical rank plus a finite margin yields the same for $\lambda$. Inaccessibility of $\lambda$ as an ordinal of $W$ agrees with that in $N$ by subset closure. The fixed assertion in $W$ that the height of the indicated segment is rank-inaccessible transfers from $d$ to $Pd$, giving the same for $\mu$. This last step would be invalid if the only comparison available were between the two open ranks without the moving height parameter.

These deductions are conditional on the imported graph and comparison arguments. They give the choiceless version of the full rank map, in addition to the comparisons in §2 of the uniform reflection note.

## 2. A finite way to get the required configuration

Suppose a marked base $S$ has an intermediate column $U$ and a row $P$ with
$$
 S\longrightarrow U\longrightarrow PS,\qquad
 \delta(P)=S_0,\qquad b=P(S_0).
$$
Suppose further that $U\to U^0\to U^1\to\cdots$ is the old chain, with its nested histories above $U$, all coordinates below $b$, and that $P^2$ is ordinary on all these data. It suffices to bound $P^2$ at their largest coordinate. For the standard fresh row of [L §1][L] this last bound is automatic from F. Take
$$
 O=PU,\qquad PO=P^2U,\qquad T^i=P^2U^i .
$$
Then $PO\to T^0$ follows by acting twice. For the other edge, $PS\to PU^0$ by acting on $S\to U\to U^0$. Compose with $U\to PS$ and act by $P$ to get $O\to T^0$. Both lead to the same chain.

Let $c$ start at $S_0$ with coordinates $S_0,\ldots,S_5$ and $p_c=S_0$. Then $d=Pc$ has last coordinate $P S_5<P U_0=O_0$. Also $c<d<Pd$ since $S_H<b$ and $P$ is strictly increasing before saturation. The edges $S\to PS\to PU$ and $PS\to PU$ give eligibility of $c,d$ at $O$. An older seed starting at $U$ transported by $P^2$ begins strictly above $Pd$ since $P^2 S_5<P^2 U_0$. Repeat the fixed number of older nestings for the larger pair and the ZF envelope, just as in [B §2][B] and [D §1][D]. A final fresh action moves the entire construction off the numerical base, with all inequalities preserved. As in the original proof this requires reserving marks above the resulting configuration.

This calculation isolates the extra edge $U\to PS$. The ordinary two-copy proof uses $S\to U$ and $S\to PS$. These two edges with a common source do not, by edge composition, supply the crossing.

### What can be done directly

At height one choose marked $S_0<S_1<U_0<U_1$. Then $S\to U$ uses a triple row for $S_0,U_0,U_1$. Build any required finite numerical chain from the marked $U$ by fresh rows below a later mark $b$. Take the ordinary fresh row at $S$ with block $b<t<c<d<M_1<N_1$. It gives $PS_0=b$ and $PS_1=M_1$. A triple row at $U_0$ with images $b,t$ witnesses $U\to PS$, since $t<M_1$. The same row $P$ acts twice on the entire old chain. For example one can take the four base marks first and then one six-mark block for each old prepending and the final row. This uses the independent triple at $U_0$. It does not handle the higher position witnesses required by the interpretation.

At position two, taking a second fresh row on a marked $U$ with the same $b,M_1$ matches the first two coordinates. Its action on $M_1$ must still be at most $PS_2$. The two individual fresh-row bounds put the relevant values below $N_1$, which does not order them. At higher positions even the equality of the next coordinates is missing. In the notation of [L §1][L] the next coordinate is $R_1(M_2)$, and the two rows have different transported $R_1$ factors. Identical choices of marked targets do not by themselves identify these values.

## 3. Two failed shortcuts

**Transporting a preexisting small row.** Let $X$ be a fresh row with $X S=U$, $a=XS_0$ and $b=Xa$. Take an older row $A$ starting at $S_0$ with $A^2 S_0<a$. The row $Y=X\triangleright A$ is a convenient way to transport a fresh edge to $U$ when all the required values are visible. The candidate $P=Y\triangleright X$ then satisfies $PS=YU$, since $Y$ fixes $S$. This gives precisely the desired formal crossing if $U\to YU$. It also destroys the second copy. Indeed $A(a)=\infty$ by the three-step law and monotonicity, and
$$
 P^2(S_0)=Y X^2(S_0)=Y(b)=X A(a)=\infty .
$$
This is an actual saturation obstruction at the first input. It does not depend on height or on estimates for the unmarked gaps. Any successful use of this pattern must depart from placing the whole earlier trajectory below $a$.

**Keeping a high cell literally fixed in one comparison.** In the ordinary seed take the position witness $Q$ with $QO_0=T_0$, and $I=Q\triangleright P$. If $(PO)_0\le z<T_0$, then
$$
                  I z<I T_0=Q(PO)_0\le Q z .
$$
The strict inequality uses visibility of $Q(PO)_0$, as in the original comparison. Thus a parameter at or beyond the image anchor and before the present cannot be compared by the naive identity $Iz=Qz$. This rules out one way to name an upper cutoff as a fixed cell. It leaves open a definable predicate on the labels or a parameter represented by compatible but different data.

## 4. What the extended graph would buy

This section uses the forcing and master-condition lemmas cited in §§3–4 of the companion uniform reflection note. Write $D_\omega$ for ZFC plus the single assertion $\forall n\ge1\,e(n)$. Here $e(n)$ requires inaccessibles $p<q<d$ and a cofinal elementary $h:V_q\to V_r$ with $q<r<d$, critical point $p$, $h(p)=q$, $V_p\prec V_q\prec V_r$ and $V_r\prec_{\Sigma_n}V_d$.

In the ZF envelope of §1 put $\theta=\sup u\,''\lambda$. Rank-inaccessibility of $\mu$ gives $\theta<\mu$. The usual witness-rank bounds on $V_\lambda$ transfer by $u$, giving $V_\theta\prec V_\mu$. Write $j$ for the cofinal restriction with codomain $V_\theta$. Its graph belongs to $V_\mu$. Thus for **each internal finite list** $\Gamma$, the rank $V_\mu$ sees a cofinal map from $V_\lambda$ to a smaller rank agreeing on $\Gamma$ with the evaluating universe. The witness is $j$ and the smaller rank is $V_\theta$. Apply $u$ backwards, leaving the domain height free and quantifying the critical point existentially. This gives
$$
 D(p,\kappa,r,h),\qquad r<\lambda,\qquad V_r\prec_\Gamma V_\lambda .
$$
Here $D$ is the embedding predicate of §1 of the uniform reflection note. For a variable internal list, form the code of the conjunction of the relativizations by recursion inside the envelope and use elementarity on that code between the two **set** ranks. No variable-code truth test for the ambient interpretation is used.

This is stronger than a procedure generating a separate proof at each external degree. In the ZF envelope one may take $\Gamma$ to be the list of forcing translations for any internal degree $n$ as in §4 of the uniform note. The original larger pair and ambient comparisons still provide the forcing bounds for $j$. For each $n$ the two masters give a condition forcing $e(n)$ in the rank at $\theta$. This argument is uniform inside the envelope since the two source and target ranks, their satisfaction relations, and the recursions on translated formulas are sets there.

There is no need to amalgamate all smaller masters. For a fixed $n$, the assertion that the rank at $\theta$ satisfies $e(n)$ has only ordinal parameters. Weak homogeneity of the collapse iteration, applied with empty fixed prefix, promotes the existence of a forcing condition to the top condition. One can equivalently use the invariant collection of bounded-name values in the singular-rank calculation. Doing this inside the envelope for arbitrary $n$ gives all the instances forced by the top condition. Since forcing adds no natural numbers, the same top condition forces the universal quantification over the model's $\omega$. The rank satisfies ZFC by the original stabilization argument. Subject to the imported forcing proofs and the configuration of §2, with the prefix reduction of §5, this would yield the desired arithmetic reflection for $D_\omega$ over PA.

## 5. Only the crossing needs a fixed prefix

There is a useful reduction of the open finite step. Keep the continuing chains, ordinary envelope, arithmetic support and auxiliary enumeration at arbitrarily large heights $H$ as before. Keep $S\to U$, $S\to PS$ and the old histories full height. For one sufficiently large **fixed** integer $h$, replace the extra edge in §2 by
$$
                       U_{\le h}\longrightarrow (PS)_{\le h}.
$$
All numerical separation and second-copy bounds of §2 remain in force. The size of $h$ depends on the fixed proofs in the interpretation. I have no optimized numerical value. The fixed-height claim concerns this one edge only.

Here is the bookkeeping.

1. The edge $PO\to T^0$ is still full height. The proof of $O\to T^0$ by composition now applies to the prefixes through $h$. All required inequalities between the ends of the past columns and the starts of the present ones still hold at full height by the numerical separation and ordinary images. The full-height availability of the present chain follows from $S\to PS\to P^2S\to P^2 U^0$. It does not use the crossing. The older envelopes above it have the original full-height witnesses.
2. Advancing along a full edge composes the shorter past edge with its truncation. Acting while the full continuing chain survives transports every required shorter prefix. For a position-seven witness $Q$ from $O$ to the last column $F_*$, a penultimate column $E$ has $QE_H<Q(F_*)_0\le(F_*)_7$. Thus the one-edge pairing step retains the **full** earlier chain. For a position-$r$ witness in the comparison proof, the proof uses equality of the first $r$ entries and the inequality at $r$. It passes signs along the transported $PO\to T$ on prefixes of length at most $r$ only. Take $h\ge r$ for each of these uses. Commands demanding unrelated high ranks still act on the full present chain. Their compression uses the full edges there and transports the shorter history as past data.
3. Choose only the special comparisons needed for the one graph. These include the formulas for well-foundedness, bisimilarity, the separating formula used for complementarity of the graph test, the height and hierarchy formulas, ordinal and tuple coding, inaccessibility, and the one formula for satisfaction in a set structure with code and assignment as inputs. Include the finitely many old-parameter comparisons used for the fixed collapse and stabilization lemmas. The graph test and its guarded comparisons introduce only a fixed number of further formulas. None of these formulas depends on the degree $n$ of §4. The later transfer for a variable internal list takes place entirely between the two set ranks by means of the graph already obtained.
4. The smaller segments do not have to be proved models of all of ZF by this special comparison. Fix finite ordinary ZF derivations of the rank theorem, existence of the rank hierarchy at each ordinal, existence of $\omega$ and the required closure of ordinals under successor and finite rank margins. Retain the finitely many axiom instances in these derivations. Apply the segment proof of [L §6][L] and [A L3][A] just to these instances. Directedness of old cells, its transfer to the next segment, and the formulas for a strict upper cell for a fixed finite list are fixed comparisons. If a list of parameters is needed it can be coded by one tuple. For each required Collection instance the proof uses the row of all old representatives at $c$ as bound in the larger segment and reflects existence of the collecting row back. This uses the indicated instance and its collecting formula, a finite list again. The ambient comprehension for coding well-foundedness, bisimilarity and subsets is available from the full interpretation. Thus these two transitive segments have correct power sets for their elements and compute the rank hierarchy correctly through their own ordinals. Every member has a rank there by the retained finite derivation. They are the actual ranks used in §1. After rank-inaccessibility has been proved, full internal ZF for an inaccessible rank follows in the full larger envelope by the usual rank-bounding argument.
5. Expand this finite list into the label language, take the signed closure comparisons and their prohibitions from [B §§3–4][B], and choose $h$ larger than seven and every required position. This is a constant in the proof of the one reflection implication. The surrounding ZF envelope can still accommodate an arbitrary proof code. Its own comparisons and the ordinary selection have not been truncated.

Thus prefix matching would be progress even if no common-target construction at growing height were possible. It still requires more than the first position of the height-one example.

**Why concatenation alone fails.** If one concatenates $S$ and $U$ in a single increasing column $V$ and constructs $V\to PV$, every positive-position witness of this edge moves $S_0$ to $P S_0$. A witness for $U\to PS$ has to fix $S_0$ because $S_0<U_0$. Even forgetting fixation, strict increase before saturation forces the former witness to send $U_0$ strictly above $P S_0$ or to saturation. Restricting it to the suffix cannot give the needed first image. Keeping the target suffix instead would give $PU$ in place of $PS$ and still fail the fixation requirement. Likewise simply composing $S\to U$ with $S\to PS$ is impossible since they have the same source.

## 6. A two-position calculation with a repeated target

[The later linear construction](F-linear-columns.md) extends the repeated target method to all heights. The matching question remains open.

Here is a small modification of the fresh-row proof that exposes the next equality explicitly. Use three marked source levels $S_0<S_1<S_2$ and marks
$$
 S_2<b<t_2<t_1<c<d<M<N .
$$
Choose $A:S_0\to b\to c$ full below $c$ with outputs below $d$, and $Z_i:S_i\to b\to t_i$ full below $t_i$ with outputs below $c$. Let $Y:c\to M\to N$. Put
$$
 R_i=Y*(A*Z_i),\qquad P=(R_1R_2)\triangleright A ,
$$
where juxtaposition denotes composition of actions. Both $R_i$ have first image $M$. Their second images are $YA(t_i)$. The apparent loss of visibility from repeating $M$ is repaired by the identity
$$
 R_1(YA(t_2))=YA(Z_1(t_2))<N .
$$
Indeed $t_2<t_1$ implies $Z_1(t_2)<c$, so the two successive outputs are below $d$ and $N$. For $x<b$ we have $A^2x<d<M$ and $R_2 A^2x<R_2 M=YA(t_2)$. Both $R_i$ fix through $b$. Consequently
$$
 P^2x=R_1R_2 A^2x<N,\qquad (PS)_0=b,\quad
 (PS)_1=M,\quad (PS)_2=YA(t_1).
$$
The edge $S\to PS$ is witnessed at positions one and two by $A$ and $R_1\triangleright A$. The latter sends $M$ to $R_1 A^2 S_1<R_1 M$. This construction works on the entire interval below $b$.

For another marked column $U$ between $S$ and $b$, choose $B:U_0\to b\to c$ full below $c$ with outputs below $d$. If some marked $b<t'<c$ satisfies $B(t')\le A(t_1)$, take $Z':U_1\to b\to t'$, $R'=Y*(B*Z')$. The two witnesses $B$ and $R'\triangleright B$ give $U_{\le2}\to (PS)_{\le2}$ since the second witness takes $M$ below $R'M=Y B(t')\le YA(t_1)$. This is a sufficient comparison of two unmarked outputs, not a consequence established here of F. Nor does the height-two calculation by itself extend the full-height availability condition in §5.

**Decision — continue with F.** The first missing step in this route is to obtain the crossing through a sufficiently long fixed prefix, together with the full second-copy and availability bounds. Neither the common marked first image nor the transported earlier crossing supplies it. The obstruction does not rule out a different alignment of the higher positions.

[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[A]: ../full-domain-triples/reports/F-lower-bound-audit.md
[B]: ../exact-structural-reflection/F-bounded-embedding.md
[D]: ../exact-structural-reflection/F-super-A2.md
