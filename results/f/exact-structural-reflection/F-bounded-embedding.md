> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-exact-structural-reflection, commit 2b086f618514, path jobs/2026-12-27-f-exact-structural-reflection/F-bounded-embedding.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped. Not peer reviewed.

# Full-domain triples, a bounded elementary embedding and extendibility

27 December 2026 · Theoretical proof draft for independent review

**Proposed lower bound.** For unchanged F, I get the following, relative to the project's two-copy interpretation and the forcing arguments identified below.

$$
 \mathrm{PA}+F\ \vdash\ \mathrm{RFN}_{\Sigma^0_1}
       (\mathrm{ZFC}+\text{there is an extendible cardinal}).
 \tag{1}
$$

There is a strengthening in §9. It gives the recursive scheme of a proper class of $C^{(n)}$-extendibles for each positive numeral $n$, and a rank satisfying the scheme. The same critical point works for all the correctness tests in a larger set model. The basic result (1) is independent of §9. The intermediate result before forcing is a single first-order assertion over ZF about sets, displayed in §6. It gives an $A_2$ embedding in ZF. I do not claim $A_2$ with Choice.

**Status.** This is a new argument on paper. It has no Lean verification or independent referee report. The risky steps to review first are the use of an earlier action as a parameter of a record (§§2–4), then reflection of a bounded forcing assertion (§8). For a shorter fallback, §§1–7 give arithmetic reflection for ZFC with a measurable cardinal. The proof does not assume the project draft on iterated ineffability, including its restart argument.

## 1. Problem and proof inputs

For every $k$ seek a finite table with $e*x=x$, $x*e=e$, $x*(y*z)=(x*y)*(x*z)$, and total preorder $x\le y\iff L_x^3(y)=e$ where $L_x(y)=x*y$. Write $\delta$ for the quotient level, $x(i)$ for the induced action. Mark $k$ levels below $\delta(e)$. Every increasing marked triple $a<b<c$ must have a row with $\delta(x)=a$, $x(a)=b$, $x(b)=c$. For each increasing marked quadruple $a<b<c<d$ such a row must be available with $x(i)<d$ for **every** level $i<c$. The row may depend on the quadruple.

For example, in the residue presentation of the classical table of size 32 remove label 1 and mark valuation levels $0,1,2,4$. The four triples in order use $17,13,3,2$, with 17 also passing the interval test. See [S §1][S].

The numerical fact behind the proof is $x^2(i)<d$ for every $i<b$, including points unmarked and built by earlier applications. It buys a full copy of a preceding configuration inside the second image of a chain. Only asking for the triples has a [direct finite construction][P]. Neither record labels nor embeddings are data in F.

### Reading key and dependencies

I use the [project revision][project] at commit 4407ff324c48cb16f221b3a9e9e639b0b52ed21a. References L, S and A below are [Two copies][L], [All finite subtleties][S] and the [lower report][A]. For the general calculus see [Hu][Hu], §§5–9. Here are the imports, with the precise change to the action monoid in §2.

* L §§1–6 and 7A, with A L1–L3, supply the columns, legal record construction, decision procedure on names and interpretations. In particular use the endpoint $p_a\le A^a_0$, the restricted rollback and the first bit of L §6B. Keep the common full-height enumeration. The shorter numerical chains are needed only as in the original bottom arithmetic proof.
* Use the late pairing and comparison calculations of S §3 and A L4. Their extension from a label at the critical cell to a label anywhere strictly below the image cell is proved below. We retain real pairs as conditions in the selection.
* For §8 use Hu §§15–16 for the collapse iteration, in particular the directed-tail union lemma, the rank stabilization proof and the name calculation. We give the changes needed for these hypotheses. Hu's theorem for LT and his full Theorem 16.3 are not premises of (1).
* A relation on labels is coded by a ternary reading $R(Z,x,y)$. On sets the quotient uses well-founded representatives and coded bisimilarity. Use the fixed formulas for these in L §5, with global interchangeability expanded when equality of labels is required.

Write $K A$ for the rejection of $A$ at every permitted image, and $[z;\Delta]$ for the prohibition of simultaneous premises at every permitted image, binding the indicated variables. Rank is one more than the maximum premise rank. Include all qualifications on bound variables when required. A family of premises *closes* if it cannot hold at the start of a sufficiently high and long chain, uniformly in the realization. Compression abstracts fresh premises at a cost of one extra edge. An assertion by branching on complementary tests uses compression, never a law of excluded middle for signed tests at a column.

The key idea is to make the question “does some compatible earlier representative give the opposite answer?” a finite test. Its rejection increases with both inputs, which is the direction required for recording. The question involves only old slots. It can be evaluated after the ordinary domains have been built.

## 2. Two nested configurations and the parameter for a record

### The action index

Use the finite monoid of transformations of the **original finite table**, generated by left multiplications, rather than identifying transformations that merely agree on levels. These actions induce the same level calculus. Choose a word for each to transport general edge witnesses. For the special action take a *single row* $P=L_p$. The fresh-edge construction gives such a row, since transporting a single row gives a single row. Under $J$ its new index is $Jp$. In particular

$$
 L_{Jp}J=JP,\qquad (KJ)p=K(Jp).
$$

The first identity holds on the table and on levels. The slot law makes it hold on auxiliary labels whenever both sides are defined. Fixation thresholds and the proof of the transport law for general words use their factors as in L §1. If $J$ fixes below the time of a parameter it still acts by extension, as required by the original slot filter. The old record proofs only use this filter, composition and transport, so one can run the selection with the finer action indices from the beginning. No operation on equivalence classes of words is presumed.

**Small algebra check.** In the 31-label example there are 31 transformations in the generated table monoid but just 25 induced level maps. Rows 5 and 21 have the same level action $(1,3,5,5,5,5)$, yet $5*5=6$ and $21*5=22$. Also row 4 fixes levels below 2 but $4*5=13$. Thus one really cannot transport an arbitrary raw row by its level action alone. I computed the monoid by closing the identity under left composition by each row and storing one word for each resulting function. On all 961 ordered pairs $(K,L)$, replacing factors of the chosen word for $L$ by their $K$-images gave $I$ with $IK=KL$ on every label and with fixation below $Ka$ for the maximal initial fixation length $a$ of $L$. This checks the algebra only, not the auxiliary slots or any interpretation.

### Nesting

Take the full L §6A seed. With base column $S$ and fresh $P$ write

$$
 O=PS,\qquad D=PO=P^2S,\qquad T^i=P^2U^i .
$$

There are edges $O\to T^0$, $D\to T^0$ and a long chain from $T^0$. The cells $c,d,b$ have six coordinates from $S,O,D$ respectively, with cutoff equal to the first coordinate, so $d=Pc$, $b=Pd$. In particular $p_d=O_0$ and $p_b=D_0$. The action fixes below $p_c$. We use $c<d<b$.

Arrange a second seed as follows. Before taking $P$, use the very same construction at $S$, with fresh row $R_0$ above a long chain $S\to W^0\to\cdots$. It has anchors $R_0S,R_0^2S$ and present columns $U^i=R_0^2W^i$. Indeed $S\to U^0$ by composition. Take the first image of $P$ above **all** this earlier data. L §1 gives visibility of $P^2$ there. Transport the second seed by $P^2$. Its critical cell is now $b$, its image cell will be called $f$, and it has the same present chain $T^i$. For the first seed, $S\to PS\to PU^0$ gives $S\to PU^0$, hence $O\to T^0$ by acting with $P$. Acting twice on $S\to U^0$ gives $D\to T^0$. As in L, finally move everything off the base by one more fresh action. The displayed symbols now stand for the transported data.

This gives two applications of A L3 on a single selection, with

$$
 N_c\prec N_d,\qquad N_b\prec N_f,\qquad
 N_c\in N_d\in N_b\in N_f .
$$

The middle membership follows by coding the well-founded representatives below $d$ at $d<b$. Each segment is a transitive ZF interpretation with ambient subsets of each of its sets. No elementarity of $N_d$ in $N_b$ has been used. The second seed supplies a ZF universe containing the eventual graph. It has no required interaction with the first row beyond the shared cell and chain. All histories persist under action and advancement.

### A parameter which actually obeys the slot law

For a current time $t$ above both past prefixes, retain $O_{\le6},D_{\le6}$ and the cells $c,d,b$. For each admissible $K$ keeping both prefixes visible, store the finite function

$$
 F_K:\{\text{labels at }KO_0\}\longrightarrow
       \{\text{labels at }KD_0\},\qquad
 F_K(u)=L_{Kp}u .
 \tag{2}
$$

This uses the ordinary auxiliary slots, since $L_{Kp}KO_0=KD_0$. All entries exist before testing any formula of this note. Call the resulting parameter $h$. Extension leaves it unchanged. Under $J$ act on the prefixes and cells and reindex by $K\mapsto KJ$. The action composes. In (2) keep the whole function including its domain, as opposed to just the values on transported inputs.

Here is the delicate fixation check. If $L$ fixes below $t$, it fixes the past coordinates. Compare $F_{KL}$ with $F_K$ for **any** later $K$ keeping the past prefixes visible. Write $I=K\triangleright L$ using a chosen word for $L$. Then $IK=KL$ on table elements and $I$ fixes below $Kt$. Both $KO_0,KD_0<Kt$, even if $Kt$ is saturation. Thus $I$ acts as the identity on labels at both times. For an arbitrary input $u$ at $KO_0$,

$$
 L_{KLp}u=L_{I(Kp)}(Iu)=I(L_{Kp}u)=L_{Kp}u .
$$

It follows that $Lh=h$ up to extension, including at all subsequent slots. Here the operation $K\triangleright L$ transports a word for $L$ factor by factor. Thus $IK=KL$ holds on the original table even when two words with the same level action differ there. This is the analogue of Hu Lemma 7.1. It would be unjustified to assert $Lp=p$ from level fixation. The stronger entrywise check avoids that claim. Prefixes and functions for actions saturating the *present* time may still be needed when evaluating storage at an earlier admissible time, which is why only survival of the past prefixes restricts $K$.

The parameter is external to the auxiliary language. It is used in the construction of one record, as a parameter in tests satisfying Hu (5.3). It introduces no extra labels or new quantifier sort. Its finite description is computed after the label enumeration. The proof of legality of a proposed record then shows that its ordinary fields already occurred in that enumeration.

## 3. Late pairs and a test for the graph

### Pairing on the entire open segment

At the present column $T$, take a fully qualified $x$ with $\operatorname{cell}(x)<d$. Pairing $x$ with $x'$ means there is a fully qualified $u$ at $O$ with

$$
 x\preceq u|_{T_0},\qquad x'=(Pu)|_{T_0}.
 \tag{3}
$$

The first comparison includes equality of cells. Then $x'$ is fully qualified by $D\to T$ and has cell strictly below $b$. Pairings survive action by $J$ using $Ju$ and $L_{Jp}$, and survive advancement by extension.

The generalization of S §3 costs one last edge. For last column $E$, use a position-seven witness $Q$ from $O$ to $E$. Act by $Q$ on everything except $E$. The penultimate last coordinate maps below $QE_0\le E_7$, so all retained data survive. Every coordinate of the cell of $x$ is below $O_0=p_d$, so $Q$ fixes that cell. The old $x$ extended to $E_0$ is qualified at $QO$ since the first seven entries agree. At $QT_0$ the fixed-cell lemma gives $Qx\preceq x|_{QT_0}$. This supplies (3) for the new pair. Neither eligibility of the original cell at the original $O$ nor fixation of $d$ by $Q$ is required.

For paired tuples, and additional old arguments in cells strictly below $c$, there is finite closure of opposite signs of

$$
 \psi(c,\vec x,\vec a),\qquad \psi(d,\vec x',\vec a).
 \tag{4}
$$

Indeed the argument in A L4 only uses $Qc=c$ and $Q$ fixing the cells of the source inputs, now true by $p_d=O_0$. More explicitly, after compressing the upper opposite sign into the prohibition of the first sign on old arguments raised in the preorder, take a fresh high-position witness $Q$ from $O$ to the current $T$. Set $I=Q\triangleright P$. It sends $c$ to $Qd$ and the required prefix of $T$ to that of $QD$. For each pair, $Ix\preceq I(Qu)=Q(Pu)$ by (3), since $Q$ acts by extension on $u$. Pass to the prefix of $QT$ along the transported edge $D\to T$. The two images of each old argument are below the extended argument, qualified by $Q\triangleright Q$. Monotonicity now violates the transported prohibition. The rank is chosen above all tests used. Only the relevant prefix of $QT$ is needed. In (4) the first cell argument and the extra old tuple may both be omitted.

In the selection require a pair for every name whose cell is below $d$. To implement this, first decide the literal range test, then use (3) on open realizations with one extra edge. Add the target name and retain the pairing as past data, just as for a record. A later demand for any finite number of such pairs still has arbitrarily long realizations. Compression and the decision argument preserve the data, since new command variables do not occur in them. Fair scheduling over all label names, including newly added ones, suffices. The selection is external to the interpreted model, so at this point it gives no graph set.

### A signed test

Fix an ordinary auxiliary formula $\phi(v,z)$, eventually “$v,z$ are well-founded and bisimilar”. For arbitrary labels $x,y$ in the range $x<d$, $y<b$ define $A^\epsilon(h,x,y)$ by the following finite search at the current prefix.

1. Find $u$ at $O_0$ fully qualified on $O_{\le6}$, with $x\preceq u|_{T_0}$.
2. Find $z$ at $T_0$ with $y\preceq z$ and full qualification at the current prefix.
3. Require $D^\epsilon_\phi((F_{\mathrm{id}}u)|_{T_0},z)$.

Choose a fixed rank strictly above the maximum needed by the current tests. This is an ordinary prefix test. Under $J$, use $Ju,Jz$. The identity
$F^{Jh}_{\mathrm{id}}(Ju)=J F^h_{\mathrm{id}}(u)$ follows from $L_{Jp}J=JP$. Extending a time uses the same old representative and extends the other labels. Raising the last coordinate is harmless. The search itself does not require qualification of either input. We impose it separately in the proofs below. The test decreases in both inputs at fixed cells, since either input occurs only on the left of a comparison. Define the new signs inside the range by

$$
 D_*^+=K A^-,\qquad D_*^-=K A^+ .
 \tag{5}
$$

Outside use constant false and true. The range is preserved and reflected on visible images by strict increase. Both signs are increasing in both inputs.

### Complementarity on the retained family

First, on a fully qualified tuple with a retained pair $(x,x')$, the two premises
$A^\epsilon(h,x,y)$ and $D_\phi^{-\epsilon}(x',y)$ close in bounded length. To see this, name the witnesses of the finite search temporarily in the proof of closure. Put $x''=(Pu)|_{T_0}$. Thus $(x,x'')$ is a second actual pair. Raising $y$ to $z$ gives opposite signs for $\phi(x'',z)$ and $\phi(x',z)$. These imply the positive sign for

$$
 \chi(v,w)\equiv\exists z\,(\phi(v,z)\land\neg\phi(w,z))
$$

on the upper arguments in the appropriate order. Positive conjunction and existential introduction follow directly by covariance of the constituent signs and the qualified instance, which refutes the inner denial at every image. The lower negative sign for $\chi(x,x)$ follows at bounded cost. In detail, under a qualified temporary $z$, the negative conjunction test denies the two rejections of the opposite constituents. The two rejections close by ordinary complementarity, giving this test by compression. A rejection of that negative conjunction therefore closes under the temporary $z$. Abstract $z$ once more to obtain the negative existential sign. This contradicts (4). All temporary witnesses transport with the history. This proof uses arbitrary $z$ solely as a bound witness in $\chi$. It does not attempt to fix $z$ as an old argument.

Consequently on an actual pair $D_\phi^\epsilon(x',y)$ implies $D_*^\epsilon$ after boundedly many edges, by compression against $A^{-\epsilon}$. Conversely $D_*^\epsilon$ conflicts immediately with $D_\phi^{-\epsilon}(x',y)$ since (3) and $z=y$ witness the forbidden test. Branching on the two ordinary signs now excludes both new signs together and excludes both rejections together. To obtain these closures with no pair supplied, apply the one-edge pairing step first to the offending tuple. The original tests, including (5), persist on the transformed chain by covariance of $h$. This proves uniform complementarity on fully qualified inputs. The out-of-range case is immediate.

This argument only needs the two historical edges at actual chain starts. Complementarity is never asserted at each prefix inspected by the universal quantifier of a command. The latter prefixes need only support evaluation and covariance of the tests.

## 4. Recording the test and obtaining a graph set

Take a cell $a$ above $b$ and the old data, eligible at a later record origin $U$, followed by $U\to V\to T$. Such cells are available by the two-edge argument. Use L §3 with the parameter $h$ at $U$ and with the two signs (5) in place of the ordinary signs. More precisely take

$$
 B^+=K[E,D_*^+],\qquad B^-=[E,KD_*^-]
$$

where $E$ lists the two cell eligibilities. These tests are complementary on low-qualified tuples by the temporary-eligibility proof in Hu §6.3. On fully qualified tuples they conflict with the opposite $D_*$ signs. The comparison argument with $u_0\preceq u_1\succeq u_2$ thus holds unchanged. All these closure assertions use chains carrying the two seeds.

Here are details of why this instantiation of L is allowed.

* With $r=1+\max(6,\operatorname{rk}KB^\pm)$ retain the two record prefixes through $r$, the recording cell and $h$. Use the readings of L §3. At $(v,t_1,t_2)$ seek $W$ fixing below $A^a_0$, sending $U_0,U_1$ to $v,t_1$, with $C=WV_{\le r}$ and $C_r<t_2$. Forbid at this prefix, through $t_2$, low-qualified $u_1,u_2$ with $u\preceq u_1\succeq u_2$ and $KB^\epsilon(Wh,u_2)$. Here $u=(x,y)$ is extended to $C_0$. Use the ordinary constant answers outside the lower range of $a$.
* Under $L$ use $L\triangleright W$ and the equality $(L\triangleright W)(Lh)=L(Wh)$. For rollback from $L$-data use $WL$ and $W(Lh)=(WL)h$. A row fixing below the record time fixes the earlier data as parameters by §2, also for subsequent slots. These are exactly the additional identities the record needs. The bits are those of L §6B. Their legality only uses the lower readings, qualification, rollback and the filter at eligible columns. It does not use complementarity of the formula being recorded on arbitrary image prefixes.
* For the first comparison closure of L §3, the position-two witness $W$ from $U$ to the last column sends the whole earlier chain into the query bound. A failure by $J$ leaves that earlier chain and both seeds visible under $JW$. The guarded sign transports with $JWh$ and the two-comparison contradiction occurs on this genuine retained chain. For the reverse closure take $Q$ at position $r+1$ from $U$ to $T$ and put $I=Q\triangleright W$. Here $Q$ fixes the parameter at $U$ up to extension, so $Ih=I(Qh)=Q(Wh)$ at the common time. Passing the guarded rejection to $QC$ uses only its prefix. The comparison $Qu\preceq u\succeq Iu$ and qualification there contradict the reading command as in L. This direction uses covariance, without a new instance of complementarity at $QC$.
* The two closures imply $KR^\epsilon\Rightarrow_{\rm fin}KB^\epsilon$ and $R^\epsilon\Rightarrow_{\rm fin}KKB^\epsilon$ by compression. As in A L2 they give the two storage conditions and a fully qualified record after a fixed cost. The raw fields of this record use only the previously enumerated domains. In particular (2) is computed on the final finite domains before we identify this record in them. For legality the record itself is specified by its two bits, current readings on lower labels and strict future slots, verified by descending time. No filter asks whether a candidate already has the intended graph meaning.

On a fully qualified pair of named arguments with (3), the wrong reading now closes by §3 and guarded comparison. Selecting this one record $Z$ gives

$$
 R(Z,x,y)\ \longleftrightarrow\
 x<d\ \land\ y<b\ \land\ \phi(x',y)
 \tag{6}
$$

for any retained image $x'$ of $x$ when in range. This follows by realizing the record, the pair and the signed assertions together. Outside the range the constant choice of signs and the same comparisons give the negative answer.

Take the specified well-founded bisimilarity formula. By (4), well-founded representatives have well-founded images and equivalent representatives have equivalent images, including when a source has two different pairings. Thus (6) defines a function on classes. The full graph is an ambient set. For example separate from $N_d\times N_b$ using the represented relation. More explicitly one may form the product by the Zermelo power-set construction, then use ambient label comprehension on its raw elements with the predicate “some representatives of the two coordinates satisfy (6) and are well-founded”. The product belongs to $N_f$. By closure under ambient subsets, the graph belongs to $N_f$ too.

This is the crucial distinction between an externally scheduled list of pairs and an internal function. The actual label $Z$ works on every later input. Nothing requires the upper cell to stay numerically fixed while adding a pair.

## 5. From the graph to rank embeddings

Work in the ZF interpretation $N_f$. Put $\kappa=\mathrm{Ord}\cap N_c$, $\lambda=\mathrm{Ord}\cap N_d$, $\mu=\mathrm{Ord}\cap N_b$. We have

$$
 N_c=V_\kappa,\quad N_d=V_\lambda,\quad N_b=V_\mu.
$$

Indeed each transitive segment computes its ranks correctly by induction, using ambient subset closure at successors, ordinary unions at limits, and its own rank theorem to exhaust its sets. This argument is available in the interpretation via the fixed rank and hierarchy formulas. It needs only the corresponding ZF theorems in the segments. Rank segments through any given ordinal in them are sets. Equivalently compare the two hierarchy sequences inside $N_f$ up to that ordinal. All the fixed assertions about transitivity, power sets and sequences used here are absolute to $N_f$ by the same subset argument.

Call the function from §4 $j:V_\lambda\to V_\mu$. We use (4) in the surrounding interpretation for the following **fixed** formulas.

1. $j$ fixes $V_\kappa$ pointwise by comparing a paired representative with itself as an extra old argument, using bisimilarity. The ordinal height defined from $c$ transfers to the ordinal height defined from $d$, so $j(\kappa)=\lambda$. Ordinals and their order are preserved.
2. For $\alpha<\lambda$, $j(V_\alpha)=V_{j(\alpha)}$ by the formula for a hierarchy sequence. To justify use in the surrounding Zermelo interpretation, a sequence witnessing the lower fact already exists in $N_d$ and its powers are ambient powers. An upper sequence exists in $N_b$ for $j(\alpha)<\mu$ and is similarly correct. Uniqueness identifies the transferred value.
3. For all $\alpha<\lambda$ the map $j|V_\alpha:V_\alpha\to V_{j(\alpha)}$ is elementary for **all internal codes**. Use the single assertion for satisfaction of a set structure, on a formula code and a finite assignment in $N_d$. The satisfaction witnesses are sets there, absolute by the recursion on formulas. The corresponding sets exist in $N_b$ for the target. One can use partial tables just for subformulas of the given code. $j$ fixes the code and maps finite assignments entry by entry, by transfer of evaluation and fixation of each index. This yields the indicated universal statement in $N_f$ without a truth predicate for the surrounding interpretation.

Here and below the way to get assertions in $N_f$ is to quantify over its arbitrary representatives. Its elements of the specified domain have representatives below $d$. All computations of the graph agree with (6) by subset closure and the class equality theorem. No external induction over the ordinals of the selected structure is involved.

Both $\kappa$ and $\lambda$ are strongly inaccessible in the choiceless sense used here, meaning limit ordinals above $\omega$ receiving no cofinal map from a strictly lower rank. For $\kappa$, such a map would itself lie in $V_\lambda$ and an adequately long rank embedding in item 3 would send it to a cofinal map to $\lambda$ with the same domain and the same values. Transfer this property from $\kappa$ to $\lambda$ by item 3 at $\kappa+\omega$, since all candidate maps have small finite rank overhead. The limit heights above $\omega$ needed here follow from the original segments, which are closed under ordinal addition.

## 6. The cofinal target

All the rest of the rank argument takes place in ordinary ZF. The following is the promised intermediate sentence, with all structures and maps coded by sets.

$$
 \begin{gathered}
 \exists\kappa<\lambda<\theta\ \exists j\quad
 A=V_\kappa\prec B=V_\lambda\prec C=V_\theta,\qquad
 j:B\longrightarrow C\ \text{elementary},\\
 \mathrm{crit}(j)=\kappa,\qquad j(\kappa)=\lambda,\qquad
 \sup j''\lambda=\theta,\qquad
 \kappa,\lambda\ \text{strongly inaccessible}.
 \end{gathered}
 \tag{7}
$$

Take $\theta=\sup j''\lambda\le\mu$. The graph has range in $C$, because $j$ carries each rank to the indicated rank. The target is cofinal in the sense that every element of $C$ is a member of some $j(V_\alpha)$. It need not contain $j$ as an element.

Here is an explicit elementarity argument. For any finite list of formulas closed under subformulas, take cofinally many $\alpha<\lambda$ at which $V_\alpha$ reflects this list in $B$. This is the ordinary reflection theorem inside a ZF rank. For a proof simultaneous in formula codes one can instead bound in $B$ the least ranks of witnesses to the existential subformulas on each input rank, using **set** satisfaction for $B$ in the surrounding ZF. Strong inaccessibility bounds each range, including the finitely many subformulas. Iterate the resulting bounds through $\omega$ and take the supremum. No choice of witnesses is needed.

For two such ordinals $\alpha<\beta$, agreement between the ranks on the list transfers to agreement between $V_{j(\alpha)}$ and $V_{j(\beta)}$. Express it by relativization in a still larger rank of the domain, using §5.3. These target ranks exhaust $C$ and agree with the union on the list by induction on subformulas, taking any existential witness into a later rank. This proves $j:B\to C$ elementary. Also $A\prec B$ directly by §5.3 at $\kappa$. For each formula, transfer by $j$ the assertion in $B$ that it agrees with its relativization to $A$ for every parameter tuple in $A$. This gives $B\prec C$ since $j(A)=B$. The assertions for all codes follow by the uniform syntactic operation on set satisfaction. The inaccessible ranks satisfy every ZF axiom code by set satisfaction and rank bounding for functional images. Hence $C$ does too by elementarity.

Two useful consequences of (7) are

* $j|X\in C$ for every $X\in B$, since the graph lies in a bounded rank of $C$.
* If a rank-definable construction is given by the same parameter-free recursion in $B,C$, elementarity yields its image rule under $j$. The inclusion $B\prec C$ separately gives agreement on its initial segment. These are different uses of elementarity.

## 7. A short fallback with Choice

In ZF with (7) put $U=\{X\subseteq\kappa:\kappa\in j(X)\}$. This is a set, a nonprincipal $\kappa$-complete ultrafilter by the ordinary complement and short-sequence argument. Every relevant function and short sequence belongs to $B$. Normality follows by evaluating regressive functions at $\kappa$.

Use the relativized constructible hierarchy $L[U]$ in this ZF universe, taking $U$ as a unary predicate on elements of each level. This model has Choice via its definitional well-order. The trace of $U$ on its subsets of $\kappa$ is a set in the model. Indeed those subsets form a subclass of the ambient power set cut out by a fixed formula. Replacement bounds their first levels, and a further definability step using the predicate selects exactly the ones in $U$. The trace measures all the model's subsets and has the required completeness there. The usual proof translation for this definable hierarchy therefore gives the measurable version of (1) without the next two sections.

There is also a direct answer to the late-block problem inside any such ZFC model. Every set in a normal measure is stationary. Given a list, choose the measure-majority bit for each coordinate and take the diagonal intersection of the chosen measure-one sets. Intersect with the current set. The result is homogeneous and still in the measure. Ordinary transfinite induction within the model now gives *every* set-sized iteration of the list operator at that same cardinal, in particular $\omega^2$. This local observation alone says nothing about a proper class. The rank-model argument in §10.3 handles the proper-class requirement.

## 8. Recovering Choice and reflecting an extendibility witness

We prove in ZF from (7) that a set forcing forces a rank model of ZFC with an extendible. The proof only handles one requested source rank at a time. In particular it avoids taking a master condition for a forcing of length $\theta$.

### 8.1. Justifying the iteration under (7)

Use [Hu §§15–16][Hu] with $U$ there equal to $C$, and with $A,B,C$ from (7) in the proof of his Lemma 15.1. The iteration starts with trivial forcing and $d_0=\gamma_0=\omega$. At stage $\xi$ it uses a collapse $R(d_\xi,\nu)$ of all lower ranks onto well-orderable sets of size at most $d_\xi$, by partial functions on $d_\xi\times\nu$ of size $<d_\xi$ with values in the corresponding column ranks. Choose the least qualifying strongly inaccessible $\nu>\gamma_\xi$ from that lemma, with $\gamma_{\xi+1}=d_{\xi+1}=\nu$. At limits take the supremum of the $\gamma$'s. Use a direct limit at a strongly inaccessible supremum, with $d=\gamma$, and otherwise the inverse limit with $d$ the extension's successor cardinal of $\gamma$. Use the same bounded names, supports, tail order and bounds as in Hu. Denote the resulting set forcings at the various stages by $Q_\xi$.

There is one important change to the justification of Hu Lemma 15.1. The full $j$ need not be in $C$. Here are the details of the adapted step.

* By $A\prec C$ it suffices to establish the lemma in $A$ for parameters there. In $B$ test the candidate $\nu=\kappa$ for those parameters, then reflect existence to $A$. The small preliminary forcing $P\in A$ and its conditions are fixed. Lift $j$ with the common preliminary generic $H$. It fixes $A[H]$ pointwise. For $d<\kappa$ the target collapse $R(d,\lambda)$ splits at $\kappa$. Its first factor is exactly the smaller collapse computed in $B[H]$, and each condition of that factor is fixed by rank and regularity.
* For the two factors with generics $g,k$, lift to $h:B[H][g]\to C[H][g\times k]$. For **each** set $X$ on the left, the restriction $h|X$ is available on the right. Start with $j$ restricted to a bounded set of ground names in $B$, which is in $C$ by §6. At either lift, pair the values of the names in the domain of a name for $X$ with the values of their image names, and restrict to $X$. Transfer of equality makes this a function. This uses no graph on the full domain inside $C$.
* A short cofinal sequence contradicting regularity of $\kappa$ on the left would map to a sequence with the same entries cofinal in $\lambda$. Closure and $\mathrm{DC}_{<d}$ give no new shorter sequences in the second factor. Here $B[H][g]=(C[H][g])_\lambda$ by small forcing at the strongly inaccessible $\lambda$. For a rule on $X$ on the left, the larger collapse well orders its bounded supply of names on the right. Recursively choose a legal sequence of length $d$ there for the original rule, since every proper history belongs to the left side. Apply $h|X$ termwise. Because $d<\kappa$, proper histories map termwise and the result solves the image rule. Reflect to the left. This gives $\mathrm{DC}_d$ there, hence $\mathrm{DC}_{<\kappa}$ by the first-failure argument and collapse of all ordinals below $\kappa$ to size at most $d$.
* This proves the forcing assertion in $B$ by the forcing theorem, and therefore the lemma in $C$ as above. Generic notation here and below abbreviates set-forcing arguments with names in the surrounding ZF universe. All posets mentioned in a lift are sets there. No generic over a proper class is being postulated.

We now have the hypotheses for Hu §§16.1–16.2 **inside $C$**. In particular the tail from $\xi$ is $<d_\xi$-closed over the prefix and adds no shorter sequences of old elements there, with $\mathrm{DC}_{<d_\xi}$ available. For any of the strongly inaccessible heights $\zeta=\kappa,\lambda$, the recursion below $\zeta$ belongs stage by stage to $V_\zeta$ by elementarity. Thus $\gamma_\zeta=\zeta$ and $Q_\zeta$ is a direct limit with conditions individually in $V_\zeta$. Both heights stay regular, by the small-prefix and tail argument in Hu §16.2.

The same stabilization proof as Hu Lemma 16.2, stopping at $\lambda$, gives for each $a<\lambda$ some successor $\xi<\lambda$ such that

$$
 V_a^{C[G_\lambda]}=V_a^{C[G_\xi]},\qquad
 C[G_\xi]\models |V_a|<d_\xi .
 \tag{8}
$$

For a successor rank, code subsets by short sequences once the preceding rank is small. For a limit, regularity bounds the first stabilization stages for all preceding ranks. A later collapse gives the strict size bound. Consequently $V_\lambda^{C[G_\lambda]}$ satisfies ZFC, and likewise the lower stable rank at $\kappa$. The facts about the small ranks and their well-orders also hold as facts about these set structures in the outer extension. We use $C$'s name values in defining them. No assertion about ambient Choice is needed.

### 8.2. Lifting only a bounded part of the generic

Fix $\kappa<\alpha<\lambda$ and *any* $p\in Q_\lambda$. In $C$ first strengthen $p$ to force (8)'s size bound at a specified successor $\kappa<\xi<\lambda$ for $a=\alpha+\omega$, using (8) and density of deciding conditions. Such witnesses exist arbitrarily late, by stabilization and later collapses. Use $p_0$ for this strengthening. It suffices that the bound hold in the prefix extension by $G_\xi$.

By the two kinds of elementarity, $j(Q_\xi)=Q_{j(\xi)}$ with the same restriction maps, and $j(\xi)>\lambda$. **In $C$** we can form the set $j|Q_\xi$. We can therefore work in $C$ over $Q_\lambda$ with the directed set of tails of $j(q)$ for $q\in G_\xi$. Their prefixes at $\lambda$ are $j(q|_\kappa)=q|_\kappa\in G_\lambda$. Common strengthenings in $G_\xi$ map to witnesses to directedness in the quotient order.

The two hypotheses of Hu Lemma 16.1 are especially simple for this bounded source.

1. At each direct limit $\rho$ with $\lambda<\rho\le j(\xi)$ the individual ground supports are bounded below $\rho$. The single ground function on $Q_\xi$ giving those bounds has bounded range, since $Q_\xi\in V_\lambda$ and $\rho$ is strongly inaccessible in $C$. Hence even the union of the possible supports is legal.
2. The whole set $Q_\xi$ has size $<\lambda$ after $Q_\lambda$, by stabilization at some rank below $\lambda$. The possible coordinate values of this directed family therefore have size $<\lambda\le d_\tau$ at each coordinate $\tau\ge\lambda$ in its prefix extension.

That lemma gives a ground tail joined to $p_0$ forcing $j''G_\xi\subseteq G_{j(\xi)}$. There is no requirement to cover $j''G_\lambda$. The construction works below every $p$ and all data used to find this tail are in $C$.

Under that condition lift

$$
 B[G_\xi]\longrightarrow C[G_{j(\xi)}].
$$

The source is the rank of height $\lambda$ in $C[G_\xi]$ by small forcing. It sees the size bound from (8) since the witnessing injection has rank below $\lambda$. Transfer to get $|V_{j(\alpha)+\omega}|<d_{j(\xi)}$ in the target. No tail from $\xi$ through $j(\xi)$ adds any subsets needed for the rank of height $\alpha$, by the source bound in $C[G_\xi]$. As in Hu §16.5, the lifted restriction to rank $\alpha$ is a set in the target by the name-pairing argument. It is elementary by transfer of set satisfaction, with critical point $\kappa$ and image $\lambda$ of $\kappa$.

### 8.3. The assertion that reflects

Here is the exact first-order assertion in $C$ with parameters $(p,\alpha,\kappa)$, all of which are in $B$. Use the definable iteration and the embedding of a condition into a later stage by empty tail.

> There are ordinals $\eta,\beta,\delta$ and a condition $q\in Q_\eta$ strengthening $p$, with $\alpha<\delta<\beta$, such that $q$ forces
> $|V_{\beta+\omega}|<d_\eta$ and the existence of an elementary map $i:V_\alpha\to V_\beta$ with critical point $\kappa$ and $i(\kappa)=\delta$.

One may require $\eta$ to be a successor and larger than a stage containing $p$. The witnesses just obtained use $\eta=j(\xi)$, $\beta=j(\alpha)$ and $\delta=\lambda$. Formally, the argument with the lifted map can be carried out in the surrounding ZF on the two set structures. For each generic over the surrounding universe containing the master condition, its restrictions are generic over the indicated models and the displayed assertion holds in the target extension. If the condition failed to force this in $C$, a stronger condition there forcing the negation would give the same contradiction. This is the ordinary two-model set-forcing argument and only the resulting *existence* statement is evaluated inside $C$.

Reflect the quoted assertion to $B\prec C$. Now $\eta,\beta,\delta$ are all below $\lambda$. The very same condition at that stage forces the assertion in $C$ by elementarity, applied to the forcing predicate. The tail to $\lambda$ preserves the two ranks by the size bound and closure, and keeps the witnessing graph. Satisfaction for those fixed set structures is absolute. Thus conditions supplying an extendibility witness at $\alpha$ are dense in $Q_\lambda$. This works for every such $\alpha$. No uniform choice of conditions over all ranks is needed.

For precision, all density assertions for a fixed source and the property of being an extendibility witness can be made in $C$ by its forcing predicate. The forcing at a reflected successor stage and its inclusion in $Q_\lambda$ agree in $B,C$. A name for a counterexample ordinal can always be decided below a stronger condition, so density separately for every ordinal suffices.

It follows that in the forced rank of height $\lambda$, $\kappa$ is extendible. For the definition one can require an elementary $i:V_\alpha\to V_\beta$ with $\mathrm{crit}(i)=\kappa$ and $i(\kappa)>\alpha$ for every $\alpha>\kappa$. Taking a larger source rank first gives the usual equivalent restrictions. This proves the set-theoretic part of (1).

## 9. Correct images and a rank satisfying the whole scheme

This strengthening can be reviewed separately. Write $C^{(n)}=\{\delta: V_\delta\prec_{\Sigma_n}V\}$. Use the convention of [Bagaria][Bag] that a $C^{(n)}$-extendible requires $i(\kappa)\in C^{(n)}$ in addition to the preceding extendibility tests. Let $T_{\rm corr}$ be ZFC with one axiom for each positive numeral $n$ saying that there is a proper class of these cardinals. This is the usual strength benchmark associated with the first-order Vopěnka scheme. Use $T_{\rm corr}$ itself for proof codes.

### 9.1. Preserving a finite list of correct formulas

Here is a way to do this with set forcing only. For a ground rank $M$ carrying the recursion as a definable operation at each of its ordinals, use as conditions the union of its stages, and as name parameters all names from a bounded stage in $M$. Regard a name at a stage as its canonical translation along the complete inclusions. For each fixed formula $\varphi$ there is a first-order predicate $F_\varphi$ over $M$ on such parameters.

* For equality and membership use ordinary forcing at a common stage containing the condition and names. This is independent of the stage by factorization. Use the ordinary conjunction clause.
* For negation require no stronger condition satisfying the predicate for the subformula. For existence require density below the given condition of stronger conditions satisfying the subformula with some bounded-stage name.

Only the syntax of $\varphi$ drives this translation. For $M=V_\zeta$ a strongly inaccessible direct limit with the correct earlier recursion in $C$, this predicate evaluated in $M$ gives precisely forcing over $Q_\zeta$ for truth in the *rank* of height $\zeta$ of the extension. Indeed every condition is from a bounded stage. Every bounded-stage name in $M$ has value in the rank by its name rank. Conversely every member of the rank has such a name locally on a dense set of possibilities by (8), small forcing below $\zeta$ and bounded name ranks. The atomic calculation agrees since the small posets and names have their forcing recursion in $M$. Induction with the above clauses proves the assertion. In the existential clause density suffices in the absence of a global choice of names. This reasoning applies to $\kappa,\lambda$ and to the smaller reflecting heights below. It makes no assertion of a forcing theorem for an arbitrary proper class forcing.

Suppose $\delta<\lambda$ is ground strongly inaccessible, $Q_\delta$ is a direct limit of the correct earlier stages there, and $V_\delta$ agrees with $B$ on the following finite list of formulas, with all parameters in $V_\delta$.

* Include the definitional formulas for the stage data of the iteration, the stage inclusions and forcing names. Require correct common recursion through all stages below $\delta$. This can also be imposed explicitly as one assertion comparing the set structure $V_\delta$ with the ground recursion at each such stage.
* Include $F_\varphi$ for the desired formulas, with the condition and name arguments free.

For a smaller name tuple, every condition in the prefix forcing which decides the smaller-rank assertion transfers its decision to the larger forcing. Indeed the positive decision uses agreement on $F_\varphi$ and the negative decision uses $F_{\neg\varphi}$, which we include as well. The projected generic meets the deciding dense set. The smaller rank is unchanged by the tail by stabilization. Hence the two generic ranks agree on the desired formulas. Taking the finite list for a universal $\Sigma_n$ formula with code and assignment parameters, and its negation, gives $\Sigma_n$ correctness. Correctness of all stages below $\delta$ includes their rank bounds so that $\gamma_\delta=\delta$. The proof of (8) at this height uses precisely those bounds, strong inaccessibility and the direct limit.

### 9.2. Applying this to the image of $\kappa$

In §8.3 additionally require the **ground** $\delta$ to be strongly inaccessible, to meet those iteration conditions and to agree with the ambient universe on the finite list of translated formulas for $n$. These are first-order assertions for a fixed $n$ via relativization. The actual witness $\delta=\lambda$ satisfies all of them in $C$ by $B\prec C$. Reflect the entire assertion, retaining the same list. The reflected image ordinal below $\lambda$ therefore satisfies §9.1 relative to $B$. In the forced rank it is $\Sigma_n$-correct. This proves $C^{(n)}$-extendibility of the same $\kappa$ for each $n$.

Moreover $V_\kappa[G_\kappa]\prec V_\lambda[G_\lambda]$ where these symbols denote the stable rank models. This follows by §9.1 on each formula, since the ground inclusion is elementary. In the larger rank the cardinal $\kappa$ witnesses existence of a $C^{(n)}$-extendible above each bound below $\kappa$. Reflect to the smaller rank to see that it satisfies the proper-class assertion. By the same elementarity so does the larger rank.

Uniformity here can be expressed in the surrounding ZF with (7). $A,B,C$ are sets. Transforming a formula code into $F_\varphi$, its relativizations and finite agreement conditions is a recursion on syntax. Agreement of the forcing predicates with forcing for the two rank models is an induction on codes using the satisfaction relations of the ground sets and the set-forcing relation. For each internal $n$ construct the usual partial-truth formula for $\Sigma_n$ by recursion on the alternations starting with bounded truth. Verify it by induction for the two set structures. Thus the argument works internally for every such $n$ in the surrounding ZF. No one predicate for truth in $B$ is defined *in* $B$. All uses of $B\prec C$ are via set satisfaction in the surrounding universe. Fixed numerical codes and arithmetic are unchanged by the forcings.

In particular the larger forced rank satisfies the single statement that there is an inaccessible $\tau$ with $V_\tau\models T_{\rm corr}$ under set satisfaction, as well as $T_{\rm corr}$ itself. Take $\tau=\kappa$. This last assertion uses the uniform argument and absoluteness of satisfaction for the smaller set structure. It is optional if only (1) or individual correctness degrees are wanted. It does not assert that $\tau$ is a Vopěnka cardinal for arbitrary subsets of $V_\tau$.

## 10. Calibration and uniformity

### 10.1. The named choiceless benchmark

The embedding in (7) has the shape called $A_2$ by Solovay, Reinhardt and Kanamori. See [Strong axioms of infinity and elementary embeddings][SRK] and the explicit definition in [Hou, p. 68][Hou]. The domain reaches the first image of the critical point. Here the base is **ZF**. Arguments in the literature that go from $A_2$ to almost huge via ultrapowers in ZFC cannot simply be applied to (7) in ZF.

One can obtain arbitrarily many separate instances of (7) in the same ZF model, as a recursive scheme with a numeral for the number wanted. To see this, at each nesting step of §2 insert the entire earlier history as the configuration transported by the new $P^2$. Its base cell becomes $b$ of the outer pair. At any specified finite depth the induction still starts at $S$ with a chain from $S$, and every old coordinate is put below the next fresh first image. Include one final pair as an envelope. Retain the pairing requests and one record separately for each of the preceding pairs. Every action is simultaneous on the finite list. The compression bounds for each comparison are unchanged. Every graph is coded in the final envelope. In increasing order the critical ordinals $\kappa_i$ and first images $\lambda_i$ satisfy $\kappa_i<\lambda_i<\kappa_{i+1}$. For any adjacent two recorded embeddings the cofinal target of the first is bounded strictly below $\kappa_{i+1}$, by the latter's regularity and the length $\lambda_i$ of the first sequence of ordinal images. Thus the first graph belongs to the next critical rank. This observation gives no claim of a single internal infinite sequence.

### 10.2. What the arithmetic implication says

Let $R(T)$ mean uniform arithmetic $\Sigma^0_1$ reflection, using the project proof and bounded truth conventions. Let $E$ denote sentence (7). The new finite argument gives the proposed

$$
 \mathrm{PA}+F\vdash R(\mathrm{ZF}+E).
$$

Here are the proof-code details to add to A's final L3 section.

1. The full table action monoid is bounded by the set of maps from the finite table to itself. Word representatives are obtained by finite closure. The retained seeds are fixed finite data for $E$. A search in (2) or (5) uses the completed label tables and fixed signed tests. It is finite and uniform. The histories in the openness predicate include the actual rows and columns as well as the designated pairs. The parameter of (2) can be recomputed from them. At each step prescribe a fixed syntactic demand, using the old open-extension procedure for ordinary commands, and its fixed-cost extensions for a pairing or the special record. Each earlier demand persists. The arithmetical complexity of the definition of a history does not grow with its length.
2. For a new pairing, use the selected literal cell test, an actual extra last edge and the transformation in §3. The branch requiring no pairing adds no new demand. For a new record, use the fixed number of extra edges, with a cell above the past prefixes. The proof on named inputs of (6) is a finite common-realization contradiction with costs independent of the names. Deciding the ordinary language and constructing all its ordinary comprehensions are left unchanged. In particular induction on the bottom sort is still only for ordinary formulas.
3. Interpret ZF in $N_f$ by A L3, using the second distinguished pair. The new axiom $E$ uses a **fixed** formula with a set-coded satisfaction relation. The assertions about $j$ used in §5 are translations of finitely many fixed formulas, including satisfaction for set-sized structures. Their universal quantifiers follow by the named-input argument. The passage in §6 is one ZF argument using induction on sets of formula codes. In particular we never infer internal elementarity merely from an external list of agreements. For the finite multiplicity variant, choose the maximum numeral in the supplied proof, add one envelope, and perform the seed construction and the finitely many recording requirements by PA induction. Only the single instance $E$ is needed for (1).
4. The ordinary uniform scheme and proof-line inductions in A now apply. If a purported proof of a false halting assertion exists, the common bottom arithmetic satisfies its conclusion. A named computation and bounded truth in one common finite realization give the actual computation, a contradiction. This establishes the asserted kind of reflection, as distinct from constructing an actual transitive model from F in the external world.
5. Inside ZF with $E$, §§8–9 give set-forced models of the stated theories with unchanged arithmetic. Proof soundness by set satisfaction and invariance of arithmetic under set forcing give their arithmetic reflection there. Equivalently translate a proof of a specified halting assertion to a proof of the same assertion in ZF with $E$. This translation is PA-verifiable. For (1) use the fixed transfer proof, the supplied proof code and the computation numeral, with PA verifying the finite proof check. One may use a fixed universal halting formula throughout. For the scheme use the set-model verification of all its codes in §9.2. This avoids making the surrounding PA reason about a satisfaction predicate for its own unbounded formulas.

Combining the arguments gives (1) and, subject to the separate uniformity check of §9, the stronger proposed

$$
 \mathrm{PA}+F\vdash R\big(T_{\rm corr}
     +\text{“some inaccessible }\tau\text{ satisfies }V_\tau\models T_{\rm corr}\text{”}\big).
$$

### 10.3. Strict improvement over the earlier lower bound

Let $T_{\rm old}$ be the theory in [Iterated ineffability][I], §§1–7, with one proper-class axiom for each $\omega\cdot r$ for positive numerals $r$. In ZFC an extendible $\kappa$ is measurable by using a restriction high enough to measure all its subsets and sequences. There are unboundedly many measurables below $\kappa$. For any earlier bound use a sufficiently tall embedding above $\kappa+\omega$ and transfer back the existence of a measurable between that bound and the image of $\kappa$, witnessed by $\kappa$ in the target. Its measure has rank below the target height. Hence $V_\kappa$ satisfies $T_{\rm old}$ by §7, including the whole recursive scheme. The recursion at a smaller measurable is computed there and the normal measure works for every internal index. In particular that rank satisfies the corresponding proper-class axiom at $\omega^2$.

Thus $T=\mathrm{ZFC}+$ “there is an extendible” proves $R(T_{\rm old})$. For the forward implication $R(T)\to R(T_{\rm old})$ over PA, use the fixed proof in $T$ of arithmetic soundness for $T_{\rm old}$ to turn each halting proof in $T_{\rm old}$ into a halting proof in $T$. This uses only the rank-model assertion in $T$. A PA reversal would make $T$ prove its own consistency if $T$ is consistent. This comparison only requires the basic bound (1). It does not depend on the correctness of the previous proof from F.

## 11. What to try to break next

| Check | What would fail |
|---|---|
| Recompute (2) after any later action, even one for which the present time saturates. Use the full table monoid. | Storing a raw row without the slot-fixation argument would invalidate the proposed record. |
| Test (3) for an input with cell between $c$ and $d$. The next pairing moves $d$ itself. | The argument needs strict inequality below $O_0$ for every source cell coordinate. It cannot pair a label at $d$ itself. |
| Trace the first and second record closures in §4 with the past prefixes and two actual seeds. | A use of complementarity at arbitrary image prefixes would leave a gap. Only comparison on the retained chain may use it. |
| Verify the middle containment and the bounded-rank transfer in §§5–6. | The proof has no premise $N_d\prec N_b$. The elementary target used for forcing is the cofinal restriction. |
| Recheck Hu Lemma 15.1 with the restrictions of $j$ in $C$ and the local master condition for $Q_\xi$. | Requiring $j\in C$ would fail. The local master handles a chosen $\xi<\lambda$, without a common lift through all of $\lambda$. A failure here leaves §§1–7 separate. |
| Recheck §9 by translating one universal formula and its negation. | A gap specific to this strengthening leaves the direct reflection argument in §8.3 intact. |

The first unresolved upgrade I would pursue is **ZFC with an $A_2$ embedding**. To preserve the whole embedding with Choice one wants a lift with domain reaching $\lambda$ in one model. The present proof reflects individual bounded lifts into the domain. Its target $V_\theta$ sees all the restrictions but need not contain their full sequence. Even an external sequence of compatible choices need not belong to the recovered ZFC rank. The analogous issue affects claiming a single coherent tower witnessing almost hugeness in ZFC.

**Project decision — continue with F.** This uses the same finite statement, with the complexity in the lower-bound proof. The nearest methods are Hu's shifted recording and choice recovery, the project's two-copy comparison, and the older $A_2$ and $C^{(n)}$-extendibility benchmarks. I found no prior identification of this specific finite question with these bounds. Priority remains open. The two surviving copies play different roles in (3) and (4). The elementary control without the interval requirement and the existing [2-huge upper report][upper] remain relevant. Nothing here proves an implication to LT or a reversal of any proposed lower bound.

[project]: ../full-domain-triples/README.md
[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[S]: ../full-domain-triples/drafts/F-all-finite-subtleties.md
[A]: ../full-domain-triples/reports/F-lower-bound-audit.md
[I]: ../full-domain-triples/drafts/F-iterated-ineffability.md
[upper]: ../full-domain-triples/reports/F-upper-bound-audit.md
[P]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[SRK]: https://doi.org/10.1016/0003-4843(78)90031-1
[Hou]: https://diposit.ub.edu/dspace/bitstream/2445/215069/1/TFM_Hou_Nai_Chung.pdf#page=64
[Bag]: https://arxiv.org/pdf/1908.09664

