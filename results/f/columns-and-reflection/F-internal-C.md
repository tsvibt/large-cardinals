> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-internal-C.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for sections 1 to 6 (F implies every C_r, and the finite claim), which are checked by a second reader (Claude, claude-opus-5-6, two reports) as parts of the argument in F-C-separation.md. The bound (1) under “Proposed bound” and sections 7 and 8 stay draft. Changes at import: 6 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-f-one-column-separation-summary.md](../../../reviews/2026-12-31-claude-f-one-column-separation-summary.md), for sections 1 to 6 only.

# Recovering columns inside the arithmetic of F

27 December 2026 · Paper proof for review · [Project criteria](../../../method/criteria.md)

## Proposed bound

Let $R(S)$ be uniform $\Sigma^0_1$ arithmetic reflection for a recursively presented theory $S$. Equivalently, every $S$-proof of a halting assertion has a corresponding halting computation. Put
$$
 T_0=T=E_{\rm sch},\qquad T_{i+1}=T_i+R(T_i),\qquad T_\omega=\bigcup_{i<\omega}T_i .
$$
I propose the following improvement over PA for the **unchanged** full-domain triples problem.
$$
 \boxed{\quad F\ \Longrightarrow\ R(T+\{C_r:r\in\mathbb N\})
             \ \Longrightarrow\ R(T_\omega).\quad}                 \tag{1}
$$
Here the braces denote **separate numeral axioms**. The intermediate finite questions $C_r$ are defined in §1. Even the consequence $F\Rightarrow R(T+C)$ for [the original one-column question](F-one-column.md) would separate F from C over PA assuming $\operatorname{Con}(\mathrm{PA}+C)$. See §8.

**Status.** This is conditional on the earlier interpretation and transfer arguments. Sections 1–6 give the new finite argument separately. Section 7 describes the change to the selection, then lists the imports needed for reflection. Section 8 gives the proof-code argument for the limit. There has been adversarial informal review of the new steps. There is no Lean check of this lower bound or new end-to-end verification of the imports.

The scheme $T$ adds to ZFC, separately at each positive numeral $n$, the existence of inaccessible $p<q<d$, an ordinal $q<t<d$, and an elementary $i:V_q\to V_t$ with
$$
 \operatorname{crit}(i)=p,\qquad i(p)=q,\qquad \sup i\,''q=t,\qquad
 V_p\prec V_q\prec V_t\prec_{\Sigma_n} V_d.
$$
The subscript $\omega$ on $T_\omega$ counts **iterations of reflection**. The earlier $D_\omega$ instead quantifies over the degrees $n$ in a single set-theoretic axiom. This argument does not establish $R(D_\omega)$.

**What changes in the proof.** Previously the other marked triples were discarded after making the copies for one interpretation. Keep a small collection of them. An integer in the interpretation is supported by the length of a chain. Use that chain to build another one-column witness of the required size, even if the integer far exceeds the column height. Then use the other rows with a common start to charge each separated productive interval of a small generated table to a unit of numerical support. This second use is what lets the interpreted arithmetic itself certify the new table.

## 1. Finite statements

In a nonempty finite table require
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z),
 \qquad x\le y\ \Longleftrightarrow\ L_x^3(y)=e
$$
with the last relation a total preorder and $L_x(y)=x*y$. Write $\delta$ for the quotient level, $\infty=\delta(e)$, and $x(\delta(y))=\delta(x*y)$. Ordinary levels are below $\infty$. A row $x:u\to v\to w$ starts at $u$, sends $u$ to $v$ and $v$ to $w$.

**F.** For arbitrarily many marked ordinary levels, require a row for each increasing marked triple $u<v<w$. For each further mark $d>w$ require such a row with $x(i)<d$ for every level $i<w$. For example, delete label 1 from the classical size-32 residue table and mark valuation levels $0,1,2,4$. Triple witnesses in lexicographic order are $17,13,3,2$ and 17 works for the quadruple. See [L §1][L].

**C.** For each $n\ge1$ take ordinary levels $U_0<\cdots<U_n$. Set $w_0=U_n$. At move $j=1,\ldots,n$ choose a row $P_j$ starting at $U_0$ with
$$
 w_{j-1}<P_jU_0,\qquad w_j=P_j^2 w_{j-1}<\infty .
$$
For each $1\le i\le n$ there is a row $Q$ starting at $U_0$ agreeing with $P_j$ on $U_k$ for $k<i$ and satisfying $Q(P_j U_{i-1})\le P_j U_i$. All moves use the same list.

**$C_r$.** Add $r$ low marks below $U_0$ and one common mark $v$ with $U_n<v<P_1 U_0$. For each move $j$ put $b_j=P_j U_0$ and choose $r$ more marks strictly inside $(b_j,P_j U_1)$. Form the ordered set
$$
 \Lambda_j=\{\text{low marks}\}\cup\{U_0,v,b_j\}
                    \cup\{\text{the }r\text{ interior marks of move }j\}.
$$
For every increasing triple $u<b<c$ in $\Lambda_j$ choose one row $g:u\to b\to c$. For every $d>c$ in $\Lambda_j$ require
$$
              y<c\ \Longrightarrow\ g(y)<d                       \tag{2}
$$
when $y$ is a mark of $\Lambda_j$ or the value of **any** of these chosen triple rows on such a mark, including $g$ itself. Only rows in that move's list of triples enter this test. In particular $P_j U_1$ need not be a mark of $\Lambda_j$. Write $C_r(n)$ for one instance. The $C_r$ are auxiliary finite statements about the same operation. No witnesses for model construction occur in them.

Deleting marks gives $C_{r'}\Rightarrow C_r$ for $r'\ge r$ and forgetting all extras gives $C_r\Rightarrow C$. Moreover
$$
                        F\ \Longrightarrow\ \forall r\, C_r .     \tag{3}
$$
Use [the linear construction §§2–3](F-linear-columns.md) with height and length $n$. Its first two outputs in block $j$ are exactly the marked $b_j,M_j$ by the calculation of $T_0,T_1$. Use its common $a$ as $v$, add $r$ marks at the bottom and $r$ inside each $(b_j,M_j)$ before choosing witnesses. This costs $5n+3+r+nr$ marks. For each triple of $\Lambda_j$ use the full-domain row for the least subsequent mark of $\Lambda_j$ if there is one. This proves (2).

## 2. Columns and the extra data to retain

An action is a word of left translations, composed rightmost first. Use [L §1][L]. Actions are extensive and strictly increasing before saturation, and a row fixes levels below its start and strictly raises ordinary levels from its start on. Transport $J\triangleright P$ applies $J$ to the row labels of $P$, with
$$
                         (J\triangleright P)J=JP                    \tag{4}
$$
on labels and levels. A single row transports to a single row. Fixation below $a$ transports to fixation below $Ja$, since each factor must fix below $a$. Equality of level maps does not identify raw row labels.

An edge $X\to Y$ of height $h$ between increasing ordinary lists of length $h+1$ requires $X_h<Y_0$. For each position $1\le i\le h$ some action fixes below $X_0$, takes $X_k$ to $Y_k$ for $k<i$ and takes $Y_{i-1}$ at most to $Y_i$. Edges compose, truncate and transport while endpoints remain ordinary. In particular C gives $U\to P_jU$.

Fix a base $B$ of height $h\ge7$. A column $T$ is available if $B\to T$. For $t>B_h$ let
$$
 D(t)=\max\{\ell:B^-=X^0\to\cdots\to X^\ell,\ X^\ell_{h-1}<t\},
$$
where the minus drops the last entry, edges have height $h-1$ and **all** actions are allowed. Bottom numbers present at time $t$ are exactly $0,\ldots,D(t)$. If $B\to T$, then
$$
                  D(T_h)\ge D(T_0)+1 .                            \tag{5}
$$
Indeed the position-$h$ witness sends a maximizing chain below $T_0$ to one starting at $T^-$ and ending below $T_h$. Prepend the truncated edge. We use the same observation with $h$ fixed while the length varies.

### Preparing the interpretation from $C_{r+4}$

Take $C_{r+4}(n)$ with $n$ as large as necessary for the requested height and length. Use $h=n$ and reserve the last two moves. On base $U$ the preceding moves build the usual long chain with the fixed number of nested pairs and final envelope of [B §§2,10][B] and [the union proof §2](F-uniform-reflection.md). Here is the geometric argument. A move $P$ can carry everything through the previous bound twice. To lengthen a chain, act once and prepend $U\to PU$. To nest a pair over a chain $U\to X^0\to\cdots$, act twice on that history. Both $PU$ and $P^2U$ lead to $P^2X^0$. For the first edge compose $U\to PU\to PX^0$ and act once more. Transport every previously distinguished row on raw labels. A further ordinary move off the base is allowed. Every coordinate used so far is at most $w_{n-2}$. This needs only a fixed number of moves in addition to the requested length.

Act on that configuration by $P_{n-1}$, then by $P_n$. Put
$$
 B=P_n U,\qquad O_{*}=P_{n-1}U,\qquad O=P_n O_{*} .
$$
Use **$B$ as the numerical base**. We have $U\to B$, $B\to O\to T^0$ where $T^0$ starts the transported present chain. In particular the transported positive cells lie strictly above $B_h$. The old position witnesses and comparison rows remain available by (4). The final move's $\Lambda_n$ lies below $B_1$ and its chosen rows are available in the original table.

Take the first $r+2$ low marks in order as $s$, then $r$ marks for the next low list, then $S_0$. Write $z$ for the first mark after $s$, possibly $S_0$. In the penultimate move choose three interior marks $d<e'<f$. Its chosen rows
$$
 L:s\to z\to d,\qquad H:z\to v\to e'
$$
give $L((O_{*})_0)<e'$ and $H(L((O_{*})_0))<f$ by (2). Also $Hd>e'$ because $d>v$. Thus for $J_{*} = HL$,
$$
 J_{*}s=v,\qquad (O_{*})_0<J_{*}z<J_{*}((O_{*})_0)<(O_{*})_1.
$$
Transport by $P_n$. Retain the column $O$, the action $J_0=P_n\triangleright J_{*}$ and $a=P_n v$. They satisfy
$$
 B_h<a<O_0,\quad J_0s=a,\quad O_0<J_0z<J_0O_0<O_1.              \tag{6}
$$
Here $v>U_h$ and $v<(O_{*})_0$. These inequalities and $B\to O\to T^0$ persist under advancing the present chain and under simultaneous actions fixing through $B_h$, transporting $O,J_0,a$ along with the other histories. The low data $U\to B$ and the last list $\Lambda_n$ can simply be read anew from the same table. We use no assertion that a row label at a fixed level is itself fixed.

## 3. Turning length into a new list

**Finite claim.** In any configuration just described with $T^0\to T^1\to T^2$, suppose $p\ge1$ and
$$
                   3p+5\le D(T^0_0),\qquad x=D(T^2_0).
$$
There is a witness of $C_r(p)$ whose code is bounded by a primitive recursive function of $(r,p,x)$ alone. The bound is independent of the ambient table and the height. We prove the claim through §6.

Take a single chain of $3p+5$ edges in the definition of $D(T^0_0)$. Copy it by the position-$h$ action for $B\to T^0$ as in (5). Truncate the copied columns to height two. Take successive columns in this order, ignoring any spare ones,
$$
        V^1,\ldots,V^p,\quad W^1,\ldots,W^p,\quad N,\quad
        D_p,\ldots,D_1,\quad A .
$$
All coordinates are below $T^0_h$. Each column is reachable from $B$ and $U$ at height two and each earlier column leads to each later one. Put $S_i=W^i_0$ for $1\le i\le p$. Our common mark above $S_p$ will be $A_0$.

Let $Y$ be a position-one witness for $N\to A$ and $Q_i$ such a witness for $W^i\to D_i$. Put
$$
 Z_i=Y\triangleright Q_i,\qquad a_i=Y(D_i)_0,\qquad a_0=A_1,
 \qquad E_i=Z_1\cdots Z_i,\quad E_0=1 .
$$
Here $Y(D_i)_k$ means the image of coordinate $k$. Since $Y N_0=A_0$ and $YA_0\le A_1$, the reverse order of the $D_i$ gives
$$
         A_0<a_i,\qquad Z_i S_i=a_i,\qquad
         Z_i a_i\le Y(D_i)_1<a_{i-1}.
$$
Each $Z_i$ fixes below $S_i$ because $Y$ fixes $S_i$. These may be words. Feeding the inequalities through the factors from right to left gives
$$
                   E_i A_0<A_1,\qquad E_{i-1} a_i<A_1 .            \tag{7}
$$
This use of length works even when $p$ is much larger than $h$. Mixing columns from unrelated copies without edges between them would not justify the construction.

## 4. The $p$ moves and their extra triples

In the last old list $\Lambda_n$ choose the $r+4$ interior marks in order
$$
             B_0<b<\xi_1<\cdots<\xi_r<c<m<d'<B_1 .
$$
Use the chosen rows
$$
       A^*:S_0\to b\to c,\qquad W^*:U_0\to b\to c,\qquad
       Y^*:c\to m\to d'.
$$
Since $A^* B_0,W^* B_0<c$, test (2) gives
$$
            (A^*)^2 B_0<m,\qquad Y^*A^*W^*B_0<d'.               \tag{8}
$$
These are comparisons on two specific inputs to $A^*$. Transport of a full interval of arbitrary new inputs is unnecessary.

Let $\Xi$ be the position-two witness for $U\to A$. For move $j$ let $J_j$ be the position-two witness for $B\to V^j$ and put $G=\Xi J_j$. Thus $G$ fixes the low marks, $GU_0=A_0$, and
$$
          A_1<G B_0=\Xi V^j_0<G B_1=\Xi V^j_1<A_2 .
$$
Indeed $U_1<V^j_0<V^j_1<A_1$, $\Xi U_1=A_1$ and $\Xi A_1\le A_2$. The intervals $[G B_0,G B_1]$ strictly increase with $j$.

Transport the three rows of (8) by $G$ to $A',W',Y'$. Put
$$
             K=Y'A'W',\qquad \beta=Gb,\qquad \mu=Gm .
$$
As $W'$ starts at $A_0$ and $Y'$ at $Gc$,
$$
 KS_i=A'S_i\ (0\le i\le p),\qquad KA_0=\mu .
$$
Here $W'A_0=\beta$, $A'\beta=Gc$, and $A'S_i<Gc$. From (4) and (8),
$$
       KA_1<K(G B_0)<G B_1,\qquad (A')^2(G B_0)<\mu .           \tag{9}
$$

Define for this move
$$
 R_i=K\triangleright Z_i,\quad M_i=R_1\cdots R_i,\quad M_0=1,
 \quad P^{[i]}=M_i\triangleright A',\qquad P=P^{[p]} .
$$
The $R_i$ fix below $KS_i=A'S_i>\beta$ and send that point to $K a_i$. Consequently every $M_i$ fixes through $\beta$, every $P^{[i]}$ is a **single row** starting at $S_0$, and
$$
 M_i K=K E_i,\qquad M_i\mu=K E_i A_0<G B_1 .
$$
For $k\le i$, the factors with index above $i$ fix $A'S_k$, so $P^{[i]}$ agrees with $P$ through $S_i$. Also
$$
 PS_0=\beta,\qquad
 PS_i=M_{i-1}K a_i=K E_{i-1}a_i>M_{i-1}\mu\qquad(i\ge1)
$$
with ordinary outputs by (7) and (9). Therefore
$$
 P^{[i-1]}(PS_{i-1})=M_{i-1}(A')^2 S_{i-1}<M_{i-1}\mu<PS_i.
$$
If $w\le G B_0$, then $w<\beta$ and
$$
                     P^2 w=M_p(A')^2 w<M_p\mu<G B_1 .
$$
Start at $w=S_p$ and proceed in order. This proves all the ordinary C clauses.

The new list of marks for this move is the $G$-image of the $r$ reserved low marks together with
$$
                   S_0,\ U_0,\ b,\ \xi_1,\ldots,\xi_r .
$$
In particular $G\xi_i$ lies strictly between $\beta$ and $\mu<PS_1$. We deliberately leave room before $PS_1$. Transport the old chosen triple rows on this subset by $G$. For a required test (2) its new input is $G y$ by (4). If $Gy<Gc_0$ for the third old mark $c_0$, then $y<c_0$, and the old conclusion transports strictly since the new upper bound is ordinary. This proves every extra test, including those using a different row's value. The action $G$ may change between moves, which is why the tests refer to one list at a time.

## 5. Charging the generated table to numerical support

The whole ambient table might be much too large. Generate a subalgebra, including $e$, by the following labels.

* For each move take the $p+1$ rows $P^{[i]}$ and the $\binom{2r+3}{3}$ chosen new triple rows.
* For each $i=1,\ldots,p$, use a position-two action $I_i$ for $B\to W^i$ to transport the old chosen row $B_0\to b\to c$. Include the resulting row at $S_i$. This ensures that $S_i$ itself occurs as a level of the subalgebra.

Thus $d_0=p(p+1)+p\binom{2r+3}{3}+p$ generators besides $e$ suffice. Every mark of a new list occurs in a triple since its length is at least three. Hence it is a start or an output in the subalgebra. All required move outputs and bounds are below $T^1_0$.

**Companions.** Each generator $g$ starts at or above $z$ and has a row in the ambient table
$$
                       q_g:s\to\delta(g)\to g(\delta(g)).         \tag{10}
$$
For the $P^{[i]}$ use $G\triangleright(s\to S_0\to b)$, where the parenthesis denotes the chosen row. For each new triple use the same $G$ on the old triple with $s$ prepended to its first two entries. For the last $p$ generators use $I_i\triangleright(s\to B_0\to b)$. All these old triples belong to $\Lambda_n$. The companions need not be included as generators.

**Cut.** At an ordinary level $t$, take a label $y$ there and use the endomorphism $L_y^3$. By the preorder it sends all levels at least $t$ to the singleton top and preserves each lower level, possibly changing the label. Use the identity at the top. Take the image of the generated subalgebra under this map at $t=T^1_0$, choosing $y$ in the ambient table. Subalgebras and such images have the inherited level comparisons, since the test is an equation in the table. All required data survive. In (2), a value sent to the top cannot make a new antecedent true. A true antecedent has its prescribed output below the cut. Denote this image algebra by $D'$.

Call $u$ productive if the interval $[\delta(u),u(\delta(u))]$ has ordinary right endpoint. Order intervals by requiring the previous right endpoint to be **strictly** below the next left endpoint. Every productive interval $[l,b']$ of $D'$ lifts to the same interval in the original table. There it has a companion $q:s\to l\to b'$. Indeed, before cutting, write the label as $F'g$ by following a term to its rightmost generator. A rightmost $e$ could only give $e$. All left factors start at or above $z$ by extensivity, so the action $F'$ fixes $s$. Apply (4) to $F'\triangleright q_g$. This uses the actual uncropped label and both surviving endpoint levels.

Take a position-one action $Q$ for $O\to T^1$ and let $J=Q\triangleright J_0$. From (6) and $Q T^1_0\le T^1_1$,
$$
             Js=a,\qquad T^1_0<Jz<J T^1_0<T^1_1 .
$$
For the last strict inequality use $J T^1_0=Q J_0 O_0<Q O_1<Q T^1_0$. Thus
$$
          O_h<T^1_0<Jl<Jb'<T^1_1,\qquad
          R=J\triangleright q:a\to Jl\to Jb'.
$$
The row $R$ fixes $B$ and transports $O$ to an available column with
$$
                 Jl<(RO)_0\le(RO)_h<Jb' ,
$$
because $a<O_0\le O_h<Jl$. By (5) and monotonicity,
$$
                         D(Jb')\ge D(Jl)+1 .                      \tag{11}
$$
The **same** $J$ works for every interval and preserves their strict separation. All the images are below $T^2_0$. Telescoping (11) bounds any ordered family of productive intervals in $D'$ by $x=D(T^2_0)$.

## 6. A primitive recursive bound from separated intervals

Here is the algebraic size argument in full. Use any such table generated by at most $d\ge1$ labels besides $e$, with $k$ ordinary levels numbered from zero. A left-associated word survives if every nonempty prefix has ordinary value.

**Erasing a nonproductive prefix.** Let $u*u=e$, with $\sigma=\delta(u)$ ordinary. Then $L_u^2=L_u$ by left distributivity. If $u*y=y$ and $y$ is ordinary, its level is below $\sigma$. The actions $L_y,L_u$ commute by left distributivity. Hence $y(\sigma-1)$ is fixed by $u$, yet lies above $\sigma-1$, so it must be the top. Thus $y*u=e$, and
$$
                         y*(u*v)=y*v.
$$
When $\sigma=0$ no ordinary such $y$ exists. If a surviving word has prefix value $u$ and a nonempty suffix, its value is $u$ times the left-associated value of the suffix alone. Induct over the suffix using the displayed identity at each ordinary partial value fixed by $u$ and then left distributivity. The suffix alone survives and its successive levels equal those obtained after the prefix, since all are below $\sigma$.

**Length and generation.** A surviving word has length at most $2^k-1$. Induct on $k$, cutting below the highest ordinary level. If no prefix reaches that level the entire word survives the cut. Otherwise split at its first occurrence. The earlier part survives the cut and so does the suffix alone, by erasure at that highest level. This gives $2(2^{k-1}-1)+1$ with base zero.

Every ordinary element is represented by a surviving word in the generators. More precisely, if a surviving word $w$ has value $y$ and $y*V$ is ordinary for a term $V$, extend $w$ to such a word for $y*V$. Induct lexicographically on $(2^k-1-|w|,\operatorname{size}(V))$. Append a generator in the base case. The constant $e$ there is impossible. For $V=I*K$ write
$$
                     y*V=(y*I)*(y*K).
$$
If $y*I=e$, use the smaller term $K$. Otherwise extend $w$ strictly for $y*I$ and apply the induction with that longer prefix to the term $y*K$, writing $y$ as its word. This proves the extension assertion. Structural induction now represents any ordinary term, dropping any left child equal to $e$. Therefore the table has at most $1+\sum_{i=1}^{2^k-1}d^i$ elements.

**Bounding $k$.** A shortest surviving word reaching a given level has only productive proper nonempty prefixes, by erasure. Suppose there are at most $m$ strictly separated productive intervals in a family. With none we have $k\le d$. Otherwise let $t$ be the greatest productive start. Cutting below $t$ gives $t$ ordinary levels and decreases the bound on family size by one. Indeed every family in the cut lifts and one may append an interval starting at $t$. Every proper prefix of a shortest word to a level survives the cut retaining levels through $t$. Thus its length before the last letter is at most $2^{t+1}-1$. Counting words yields a bound $k\le f(m,d)$ with
$$
        f(0,d)=d,\qquad f(m+1,d)=\sum_{i=1}^{2^{f(m,d)+1}}d^i .
$$
These functions are primitive recursive. Use $m=x,d=d_0$ for $D'$. Renumber the surviving table and all its designated data by consecutive integers. For definiteness take the largest code for any array of these dimensions with entries up to the table bound, allowing all smaller dimensions as well. With a primitive recursive array coding this gives a primitive recursive bound $g(r,p,x)$ for a certificate of $C_r(p)$. This finishes the finite claim. In particular no prior reflection or estimate on the growth of marked gaps enters the bound.

## 7. Adding the finite statement to the selected arithmetic

Let $G_{\rm set}$ denote the two-pair theory called $G$ in [the union proof §2](F-uniform-reflection.md). The intended uniform step in PA is
$$
 \begin{aligned}
 &\forall r\ \bigl(C_{r+4}\ \Longrightarrow\ R(G_{\rm set}+C_{\bar r})\bigr),\\
 &\forall r\ \bigl(R(G_{\rm set}+C_{\bar r})\ \Longrightarrow\ R(T+C_{\bar r})\bigr).
 \end{aligned}
$$
The second implication uses the earlier forcing transfer. Inside a theory code $C_{\bar r}$ means the instance with a numeral obtained from $r$ by the proof coding.

**Conditions.** Use the selection of [L §§2–6][L], [the audit L1–L3][audit] and [B §§2–6,10][B]. Use $h\ge8$ here so that $h-1\ge7$ for the shorter chains in the audit. For fixed $r$ restrict the realizations to the enlarged histories of §2, including (6), $B\to O\to T^0$ and the low rows and edge there. After transport require just the displayed data. The two final moves are used to obtain them initially. The empty condition is open by §2. The retained extra data lie before the first present column, and compose or transport as in (4)–(6). They do not enter the label domains or signed formulas. Thus the closure and compression operations on chains in the old proof still apply. Reserve one bottom name with numerical value $r$, using $r+1$ extra initial edges and (5) if needed. The constant value is maintained at every realization. Equivalently require a finite list of successive values from zero through $r$.

**Additional requests.** Let $D_r(p,x)$ be the primitive recursive test that some certificate of $C_r(p)$ has code at most $g(r,p,x)$. Give the test an arbitrary default at $p=0$. For every pair of bottom names $p,q$ schedule a request for a fresh bottom name $x$ and the static condition
$$
                   p=0\ \lor\ q\ne 3p+5\ \lor\ D_r(p,x).           \tag{12}
$$
This is a condition on the numerical values in the finite realization. It is not an extra satisfaction test on auxiliary labels. To show openness, start with an arbitrarily high realization longer by two edges. In the first two cases use $x=0$. In the remaining case $q$ is already admitted, so §§3–6 give (12) with $x=D(T^2_0)$. Advance two edges so that $x$ is present. The choices of values may vary with the realization. All earlier requirements persist. Later actions and advancement keep numerical values unchanged and can only increase the available initial segment. In particular we do not require the value of $x$ to continue maximizing anything.

The openness predicate remains arithmetic of fixed complexity. Enumerate these requests fairly alongside the previous ones. For the command decision argument, a failed extension still has the same finite obstruction after transport because the added predicates only test the unchanged numbers. The common-realization property for every internally finite list of requirements is the same induction on selection histories as before.

**Why (12) holds in the interpretation.** Now use bottom PA and agreement for fixed bounded formulas from [L §4][L] with the [audit][audit]. For any positive named $p$ take a name $q$ for $3p+5$ using arithmetic totality in the completed selection. Use the $x$ from the corresponding request. If the interpreted arithmetic rejected $D_r(p,x)$ it would have a named rejecting computation of its primitive recursive decider. A fixed bounded verifier, including any auxiliary coding witnesses as inputs, checks that computation. In one common realization its verification and $q=3p+5$ hold by bounded agreement. Include the rigid numeral data for $r$. This contradicts (12) by determinism and correctness of the decider in the arithmetic doing the construction. Hence the interpreted PA accepts $D_r(p,x)$ and supplies a certificate by the correctness proof of bounded search in PA.

This is why bounding the **code** mattered. Simply exhibiting a finite subtable in each realization does not put its code in the selected arithmetic. Conversely we never had to fit $g(r,p,x)$ below $D(T^2_0)$. Only $x$ had to be present there. One fixed computation verifier works uniformly with $r$ as input.

**Imports and transfer.** The interpretation of sets uses the same bottom arithmetic for the natural numbers, including in the transitive segments. Apply the old proof-line argument to a purported proof of a false halting assertion in $G_{\rm set}+C_{\bar r}$. The additional axiom has just been handled. This gives the first implication. It requires the old signed-test, recording, arithmetic satisfaction and pair-comparison proofs, including the envelope and uniform verification on given proof codes. The finite claim alone does not imply those results.

For the second implication use [the union proof §§3–4](F-uniform-reflection.md) on a supplied $T+C_{\bar r}$ proof. The same forced rank realizes the finite part of $T$ used in the proof. The arithmetic sentence $C_{\bar r}$ holds there by agreement on natural numbers between the transitive ranks and arithmetic absoluteness for set forcing. This uses the same fixed arithmetic formula with a numeral and is uniform by induction on its numeral code. Soundness for the supplied proof returns the arithmetic conclusion as before. This step inherits in particular the singular rank stabilization and forcing comparison in the old draft.

The [direct arithmetic separation proof](F-C-separation.md) reconstructs the entire numerical argument with just commands on numbers. It uses §§1–6 to prove $C_{r+4}\Rightarrow R(\mathrm{PA}+C_{\bar r})$ separately from the older label interpretation, the graph argument and forcing.

## 8. Passing to the union

Write $S_r=T+C_{\bar r}$ and $S=T+\{C_{\bar r}:r\in\mathbb N\}$. By (3) and §7, F supplies $R(S_r)$ uniformly in $r$. Take the greatest extra index used by an $S$-proof, with zero as default. A PA-checkable proof substitution replaces its lower instances by monotonicity from this one. This gives $R(S)$.

For clarity here is the uniform proof-code argument for $R(S)\Rightarrow R(T_\omega)$. Use a uniform proof predicate for the progression, with instances $R(T_i)$ given by the fixed reflection formula at numeral $i$ for that presentation. One may use the usual fixed point for the axiom predicate allowing $R(T_j)$ for $j<i$, or generate successive theory codes by primitive recursion with the corresponding code evaluations. Proofs record their axiom indices. All arithmetic is interpreted in the set theories by their natural numbers.

Let $H(i)$ say that there is a coded list of $S_{4i}$-proofs of $R(T_j)$ for every $j<i$. This is $\Sigma^0_1$. Finite substitution shows in PA that
$$
             H(i)\land R(S_{4i})\ \Longrightarrow\ R(T_i).
$$
Indeed such a list translates every $T_i$-proof to one in $S_{4i}$. By §7 this gives the fixed PA theorem
$$
           \forall i\ \bigl(H(i)\land C_{4(i+1)}
                                  \ \Longrightarrow\ R(T_i)\bigr).
$$
Prove $H(i)$ by induction in PA. Start with the empty list. Given $H(i)$, formalized $\Sigma^0_1$ completeness gives a proof of $H(\bar i)$ in $S_{4(i+1)}$ by verifying the supplied codes. Instantiate the fixed theorem there and use its extra axiom to get a proof of $R(T_i)$. Lift the earlier list by monotonicity and append that proof. This proves $H(i+1)$ without reflecting an arbitrary varying PA theorem. Taking the required finite list for any $T_\omega$-proof and including its proofs in $S$ gives (1).

**Strictness, conditional on the stated consistencies.**

* The new bound implies $R(T+C)$ and $R(T+C_{\bar r})$ for each fixed $r$, by restricting proofs and forgetting the extra marks. In particular it implies $\operatorname{Con}(\mathrm{PA}+C)$, and likewise for $C_{\bar r}$. Thus if $\mathrm{PA}+C$ is consistent it cannot prove F, by the second incompleteness theorem. The analogous statement holds for each fixed $r$ with its own consistency assumption.
* $R(T_\omega)$ implies every $R(T_i)$ over PA. If $T_{i+1}$ is consistent, $\mathrm{PA}+R(T_i)$ cannot prove $R(T_\omega)$, since then $T_{i+1}$ would prove its own consistency. In particular this would strictly improve the former $R(T)$ bound.
* The maximum-index argument gives reflection for the scheme of $C_{\bar r}$, without asserting reflection for $T+\forall r\,C_r$. The proof spends four extra marks in each list per application. It does not place $R(D_\omega)$ below F.

**Position of the reflection progression.** One can sharpen the comparison for the pure progression to
$$
                         D_\omega\vdash R(T_\omega).
$$
Work inside $D_\omega$. For every finite fragment of $T$ there is a transitive rank satisfying that fragment. Here is a short version of [the earlier argument §§5–6](F-uniform-reflection.md). Let $m\ge1$ cover the degrees used. Make a sentence asking for the embedding configuration in $e(m)$ with its target $\Sigma_m$-correct in the evaluating universe, leaving off the top inaccessible. Choose $b(m)$ covering the complexity of that sentence and take $e(b(m))$ with data $p,q,t,d,i$. The sentence holds in $V_d$ by the given map, so in $V_t$ by correctness and in $V_q$ by elementarity. The witness inside $V_q$ gives $V_t\models e(m)$ using $q$ as the inaccessible top, since all the smaller set tests agree. The partial truth formulas are generated uniformly on codes, with their correctness checked by satisfaction on sets. Also $V_t$ satisfies ZFC by $V_q\prec V_t$.

Now prove $R(T_i)$ by strong induction on $i$. For a given $T_i$-proof, take a rank for its finite part of $T$. By the induction hypothesis each additional $R(T_j)$, $j<i$, holds, and agrees in this rank by arithmetic absoluteness. Use the uniform numerical formula for the progression, so this argument covers varying $j$. Apply set-model soundness and arithmetic absoluteness to the conclusion. A $T_\omega$-proof uses only finitely many indices, giving the assertion. Thus if $D_\omega$ is consistent, $R(T_\omega)$ is strictly below $R(D_\omega)$ over PA by the same incompleteness argument. This comparison concerns the pure progression. It supplies no upper bound on F or on the intermediate scheme involving the $C_r$.

## Review and next question

The nearest precedents are [Hu §§5–9][Hu] for the finite interpretation, [the two-copy draft][L] for the preparation, and [the linear column proof](F-linear-columns.md) for the simultaneous action identity. See also the [literature review][lit] and the [elementary construction without the interval clause][triple]. There is no new priority or LT separation claim.

The reviewers checked the length-versus-height issue, retention of the earlier column, missing generators at the $S_i$, the two-input use of (2), the separated-interval bound, and the arithmetic and proof-code steps. The construction above incorporates their corrections. The highest priority for independent checking is the interface between the enlarged histories and the old open-condition argument in §7. Next check the stronger old graph and forcing imports separately. The direct proof of separation from C can be checked without those imports.

**Decision. Continue on F.** The statement remains the original short question. The new family isolates how much simultaneous choice can survive when passing to a generated subtable. The next mathematical question is whether one can regenerate a number of extra marks indexed by an arbitrary *selected* integer. The present proof uses the low marks from the source and only manufactures the long column from numerical support. Simply identifying those two resources would skip a quantifier.

[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[audit]: ../full-domain-triples/reports/F-lower-bound-audit.md
[B]: ../exact-structural-reflection/F-bounded-embedding.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[lit]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[triple]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
