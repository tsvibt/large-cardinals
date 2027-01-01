> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-linear-columns.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for sections 1 to 3 (the implications (1)), which are checked by a second reader (Claude, claude-opus-5-6, two reports) as parts of the argument in F-C-separation.md. Sections 4 and 5 stay draft. Changes at import: 2 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-f-one-column-separation-summary.md](../../../reviews/2026-12-31-claude-f-one-column-separation-summary.md), for sections 1 to 3 only.

# Reusing the auxiliary rows in full-domain triples

27 December 2026 · Finite lemma over PA

**Result.** The two-copy argument for F can use one fixed collection of auxiliary rows at every step. I obtain

$$
                   F(2H+3+3L)\ \Longrightarrow\ C(H,L),
                   \qquad F(5n+3)\ \Longrightarrow\ C(n).
                   \tag{1}
$$

Here $C(H,L)$ uses a list of $H+1$ levels and $L$ moves. Assume $H,L\ge1$. More precisely the extraction uses $H+3L$ particular rows of the F witness. It yields simultaneous control on all old inputs, a common second list carried by every move, and a second action agreeing with the chosen row on an initial interval. The old [fresh-edge argument][L] as used in [the one-column note](F-one-column.md) reserved $H+1+L(2H+4)$ marks. This improvement concerns finite witnesses. The individual reductions give the same implication on taking the universal closures.

## 1. Objects and notation

The algebra is a finite nonempty set with a distinguished $e$, satisfying
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$
Put $L_x(y)=x*y$. Require $x\le y$ iff $L_x^3(y)=e$ to be a total preorder. Write $\delta(x)$ for its quotient levels and $\infty=\delta(e)$ for the greatest level. A row $x$ starts at $\delta(x)$ and acts by $x(\delta(y))=\delta(x*y)$. A trajectory $x:p\to q\to r$ specifies its start $p$ and the two values $x(p)=q$, $x(q)=r$. A bound $x[<r]<s$ in this note means $x(i)<s$ for **every** level $i<r$.

In $F(k)$ mark $k$ increasing levels below the top. Each triple $p<q<r$ needs a row with that trajectory. Given a fourth mark $s>r$, one such row must also satisfy $x[<r]<s$. For example, in the classical table on residues modulo 32 delete 1 and mark the valuation levels $0,1,2,4$. Triple witnesses in lexicographic order are $17,13,3,2$. Row 17 meets the interval requirement. This is the small control from [L][L].

In $C(H,L)$ choose $S_0<\cdots<S_H<\infty$. Start with $w=S_H$. At each of $L$ moves ask for a single row $P$ starting at $S_0$ with $w<P(S_0)$ and $P^2(w)<\infty$. For each $1\le i\le H$ require a row $Q_i$ starting at $S_0$ with
$$
      Q_i(S_j)=P(S_j)\quad(j<i),\qquad Q_i(P(S_{i-1}))\le P(S_i).
$$
Then update $w$ to $P^2(w)$. In $C(n)$ take $H=L=n$.

Use the [finite action lemmas][A]. Actions are compositions of rows, rightmost first, and are strictly increasing before saturation. A row fixes all points below its start. For an action $D$ and row $A$, the row $D\triangleright A$ is the result of acting on the label of $A$. It starts at $D(\delta(A))$ and satisfies

$$
                   (D\triangleright A)D=DA.                       \tag{2}
$$

These equations apply on table labels and on levels. No equivalence of different row labels with the same level function is assumed.

## 2. The initial rows

Allocate the marks in order

$$
 S_0<\cdots<S_H<a<t_H<\cdots<t_1<b_1,
$$
followed for $1\le j\le L$ by three new marks $c_j,M_j,b_{j+1}$ with
$$
                     b_j<c_j<M_j<b_{j+1}.
$$
This gives exactly $2H+3+3L$ marks, since the end of each block serves as the start of the next. Put $t_0=b_1$. Choose just once
$$
     Z_i:S_i\to a\to t_i,\qquad Z_i[<t_i]<t_{i-1}
                    \qquad(1\le i\le H).
$$
Write $E_i=Z_1\cdots Z_i$, $E_0=1$ and $z_i=E_i(a)$. Then
$$
                    a=z_0<z_1<\cdots<z_H<b_1.                    \tag{3}
$$
Indeed $Z_i(a)=t_i<t_{i-1}$, and each remaining factor applied from right to left has its entire input interval controlled up to the next threshold. Thus $E_i(a)<b_1$, including $i=1$. Strict increase follows from $E_i(a)=E_{i-1}(t_i)>E_{i-1}(a)$. Also $E_H(S_i)=z_{i-1}$ for $1\le i\le H$ because factors further to the right fix $S_i$. The list $(z_0,\ldots,z_H)$ is the image of $(S_1,\ldots,S_H,a)$ under one action.

## 3. Three rows per move

In block $j$ suppress subscripts and write $b=b_j,c=c_j,M=M_j,N=b_{j+1}$. Choose
$$
 \begin{aligned}
         W&:a\to b\to c,\\
         A&:S_0\to b\to c,\qquad A[<c]<M,\\
         Y&:c\to M\to N.
 \end{aligned}
$$

Define $K=YAW$ and $R_i=K\triangleright Z_i$. The following calculations are simultaneous for the entire initial list.
$$
 K(S_i)=A(S_i)\ (0\le i\le H),\quad K(a)=M,\quad
                   K(x)<N\quad(x<b).
$$
The last inequality holds because $W(x)<c$, then $A(W(x))<M$, then $Y(A(W(x)))<N$. In particular $R_i$ starts at $A(S_i)>b$ and sends that point to $M$.

Let $D_i=R_1\cdots R_i$, $D_0=1$. Iterating (2) gives
$$
          D_i K=K E_i,\qquad D_i(M)=K(z_i)<N.                    \tag{4}
$$
This is the reason the **same** intermediate target $M$ works at every position. Upper estimates on individual factors alone would not guarantee ordinary values for their product. Formula (4) moves the estimate to the previously constructed list (3).

Set $P_i=D_i\triangleright A$, $P=P_H$. Every $D_i$ fixes through $b$, so every $P_i$ starts at $S_0$. Write $T_i=P(S_i)$. For $i\ge1$ the factors after $R_i$ fix $A(S_i)$. Equations (2) and (4) therefore give
$$
         T_0=b,\qquad T_i=D_{i-1}(M)=K(z_{i-1})\qquad(1\le i\le H).
$$
Furthermore $P_i$ agrees with $P$ through $S_i$. For $x<b$ we have $A^2(x)<M$ by the interval bound, so
$$
 \begin{aligned}
       P_i(T_i)&=D_i A^2(S_i)< D_i(M)=T_{i+1}\quad(i<H),\\
       P^2(x)&=D_H A^2(x)< D_H(M)=K(z_H)<N\quad(x<b).           \tag{5}
 \end{aligned}
$$
Here the identity $P_i^2D_i=D_iA^2$ follows from (2). We can take $Q_i=P_{i-1}$. Initially $w=S_H<b_1$, and the second line keeps the new $w$ strictly below the next $b$. This proves (1), with strict inequalities in all the competing rows.

All products and row constructions are finite and explicit after bounded selection of the original witnesses. PA proves the identities by induction on word lengths. In the $H+3L$ row count, only the $A$ rows and the $Z_i$ with $i<H$ need the interval clause. For $Z_H$ its two prescribed images suffice. The construction takes place in the given table and introduces no new marked points.

## 4. A second action and an exact comparison test

For every block there is a companion action $J=K E_H=D_H K$ satisfying
$$
 \begin{aligned}
           J(x)&=P(x) &&(x<a),\\
           J(a)&>P^2(x) &&(x<b),\\
           J(a)&<N .
 \end{aligned}                                                   \tag{6}
$$
Indeed $W$ fixes $x<a$ and $Y$ fixes $A(x)<c$. Therefore $J(x)=D_H A(x)=P(x)$ on this interval. The remaining inequalities are (5). In particular the agreement includes all unmarked levels below $a$. The same $a$ works for every block. The identity is on levels. It does not imply raw label agreement or that $J$ is one row.

The exact output list also isolates a finite alignment problem in [the shared-column approach](F-shared-columns.md). Suppose two separate initial lists give the construction above with the same $b,M$ and respective data $K,z$ and $\widehat K,\widehat z$. To send the second list to the first image list by its position witnesses through height $h\ge2$, the following suffice.

$$
 \begin{aligned}
   \widehat K(\widehat z_i)&=K(z_i)&& (0\le i\le h-2),\\
   \widehat K(\widehat z_{h-1})&\le K(z_{h-1}).
 \end{aligned}                                                   \tag{7}
$$

The first equality for $i=0$ is automatic. The two target prefixes through $h-1$ agree, and the last comparison can only relax the final witness inequality in (5). Require the second source's last level below $b$ as usual. With common final factor $Y$ the tests on $K$ can be reduced to the corresponding tests on $AW$ since all the outputs are ordinary. This is a sufficient test. It does not produce the intermediate source with all the edges and history required in the shared-column argument.

## 5. What survives passage to a subalgebra

For $H=L=n$, take the subalgebra generated by $e$ and just the $4n$ chosen labels ($n$ original $Z_i$ and $n$ triples $W,A,Y$). It satisfies $C(n)$.

Indeed left distributivity, the identities at $e$ and the preorder test restrict to any subalgebra containing $e$. Its levels embed as the corresponding subchain. Each $S_i$ is realized by a $Z_i$ for $i>0$ and $S_0$ by the first $A$. The distinguished rows $P_i$ and their applications to these elements belong to the subalgebra. The word calculations used to bound their actions take place in the original table, so no assumption that an interval of levels survives restriction is needed. All inequalities on the retained values still hold in the subchain.

Thus for **every** way of choosing witnesses for this pattern, even in a much bigger table, its generated subalgebra has size at least the minimum size of $C(n)$ whenever these witnesses exist. [The quantitative lower bound](F-size-lower.md) applies to these subalgebras. For the lower-bound proof itself, $L$ successive moves suffice for $L$ fresh applications at one base as in [the two-copy reduction](F-one-column.md). The extra initial marks are paid for once.

**Scope.** This generalizes [the repeated target calculation](F-shared-columns.md) from height two. The idea of sharing the intermediate target, the bound in (4), the reuse of marks and the initial-interval identity were checked during the adversarial review. The proof makes no claim that $5n+3$ is optimal. In particular the one-sided bound at the last point in (7) gives no solution to the preceding equalities.

**Decision — continue with F.** The estimate (5) is stronger than the single input needed at each step of $C$. A proof raising the reflection strength still needs to use data beyond those moves. The most concrete candidate is to synchronize the transported lists in (7), retaining an earlier source linked to both lists.

[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[A]: ../full-domain-triples/reports/F-lower-bound-audit.md

