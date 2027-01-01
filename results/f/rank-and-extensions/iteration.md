> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/iteration.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Iterating the weak crossings

This strengthens [the preceding two-crossing calculation](crossings.md) to an arbitrary finite number of crossings. The proof is finite, using the algebra and edge notation of [the full-rank argument][F]. It supplies arbitrarily many intermediate columns inside the fixation interval of the last comparison. They still have weakened edges, so this alone does not resolve the label-storage problem.

## Statement

Let $h$ be the column height, $S$ the initial marked column, and $S\to V^0\to V^1\to\cdots$ the old history of [F §2][F]. For any $n\ge1$, with $O((n+1)(h+1))$ fresh marks, there are single rows $P_0=X,P_1,\ldots,P_n$ and $Y_1,\ldots,Y_n$, columns $U^i=P_i S$, and thresholds $t_i$ for $1\le i\le n$ such that
$$
 P_i=Y_i\triangleright P_{i-1},\quad U^i=Y_i U^{i-1},\quad S\to U^i,\quad U^{i-1}\to_{t_i}U^i .
$$
Here position one of every weakened edge still has full initial fixation. The interlacing is
$$
 S_h<t_1<U^0_0,\qquad U^{i-1}_h<Y_i t_i<U^i_0,
 \qquad U^{i-1}_h<t_{i+1}<Y_i t_i\quad(i<n).
$$
Put $T_0^j=X^2V^j$ and $T_i^j=Y_i^2 T_{i-1}^j$. These are ordinary continuing chains with
$$
 S\to T_i^0,\quad U^0\to T_0^0,\qquad
 U^i\to_{Y_i t_i}T_i^0\quad(1\le i\le n).
$$
Moreover $P_i^2$ preserves the entire chain $T_{i-1}^j$ and its carried history for $i\ge1$. Thus the final construction using $P_n$ has all the columns $P_n U^j$ for $0\le j\le n-2$ below the threshold $P_n t_n$ of the first graph anchor $P_n U^{n-1}$.

## Blocks and transport

Start with the first calculation of [F §1][F], using superscript zero on its adjustment $D^0$ and data $L^0_j=AS_j, Z^0_j$. Here $b_0=u$, $c_0=c$, $d_0=d$, $E_0=D^0$, $U^0=E_0 L^0$. The $Z^0_j$ are the actions of F §2 fixing below $L^0_j$ and taking $L^0_j$ to $c_0$ with
$$
              Z^0_0\cdots Z^0_j c_0<d_0.
$$
Set $e_1=s$ as there. For $1\le i\le n$ use marks $d_{i-1}<b_i<c_i<d_i$ and, when $i<n$, insert $e_{i+1}$ strictly between $d_{i-1}$ and $b_i$. Nest descending blocks of fresh marks
$$
 d_n<M_h^n<N_h^n<\cdots<M_0^n<N_0^n<M_h^{n-1}<\cdots<N_0^1<M_h^0
$$
where the zero block is the original one. Each positive block has pairs indexed from $h$ down to zero.

Choose $A_i:e_i\to b_i\to c_i$ full below $c_i$ into $d_i$, and $W_i:c_{i-1}\to b_i\to c_i$. Put
$$
 J_i=A_iW_i,\qquad L^i_j=A_iL^{i-1}_j,\qquad Z^i_j=J_i\triangleright Z^{i-1}_j.
$$
Since $e_i<L^{i-1}_0\le L^{i-1}_h<c_{i-1}$, $J_i$ agrees with $A_i$ along the column. It sends $c_{i-1}$ to $c_i$ and takes inputs below $b_i$ below $d_i$. Hence $b_i<L^i_0<\cdots<L^i_h<c_i$. Also $Z^i_j$ fixes below $L^i_j$, sends that point to $c_i$, and $Z^i_0\cdots Z^i_j c_i<d_i$. In particular each individual $Z^i_j c_i<d_i$.

Use marked $C^i_j:c_i\to M^i_j\to N^i_j$ and set
$$
 R^i_j=C^i_j\triangleright Z^i_j,\quad D^i=R^i_0\cdots R^i_h,
 \quad E_i=E_{i-1}D^i,\quad t_i=E_{i-1}e_i,\quad Y_i=E_i\triangleright A_i.
$$
Each $R^i_j$ fixes below $L^i_j$, takes it to $M^i_j$, and sends $M^i_j$ below $N^i_j$. Thus $D^i$ fixes through $b_i$ and $D^i M^i_h<N^i_0<M^{i-1}_h$, proving by induction the needed visibility under $E_i$. In particular
$$
 Y_i t_i=E_i b_i,\quad U^i=E_i L^i,\quad
 Y_i^2(E_{i-1}x)=E_i A_i^2 x<E_i d_i\quad(x<b_i).
$$
The asserted interlacing follows, since $D^i$ fixes $e_{i+1}$ when present. The prefix calculation of F §1 uses the truncations $R^i_0\cdots R^i_{j-1}\triangleright A_i$, including the empty truncation. Their next bounds before applying the corresponding truncated adjustments are at most $d_i<M^i_j$. After transport by $E_{i-1}$ and dropping the first coordinate $t_i$, this gives all the weakened position witnesses. Also $Y_i$ fixes $S$, giving $S\to U^i$.

## The independent first positions

Write $a\leadsto b\le c$ here to mean that some action fixes below $a$, takes $a$ to $b$ and takes $b$ at most to $c$. If $a\leadsto b\le c$ and $b\leadsto d\le f$ with $c<d$, transport the first witness by the second to get $a\leadsto d\le f$.

We have $t_i\leadsto U^{i-1}_0\le U^{i-1}_1$. At $i=1$ this is the marked row $s\to u\to M_1^0$. For the induction, transport by $Y_i$ to get $Y_i t_i\leadsto U^i_0\le U^i_1$. Precede it by the image under $E_{i-1}$ of $e_{i+1}\to b_i\to c_i$, since $D^i$ fixes $e_{i+1},b_i$ and $E_{i-1} c_i<E_{i-1}M^i_0=U^i_0$.

For each $i$ we also have $U^{i-1}_0\leadsto Y_i t_i\le E_{i-1}c_i$. Compose the action $Z^{i-1}_0$ with the marked $c_{i-1}\to b_i\to c_i$ by the rule above and transport by $E_{i-1}$. Again use $E_{i-1}c_i<E_{i-1}M^i_0=U^i_0$. Combine with the previous paragraph to get the genuine first position from $U^{i-1}$ to $U^i$.

## Continuing chains

The original zero-stage assertions follow from [F §2][F]. All entries of $T_0^j$ have the form $E_0x$ with $x<d_0$. By the square estimate each $T_i^j$ has entries $E_ix$ with $x<d_i$, also for the transported histories. For $i\ge1$ compose
$$
 U^{i-1}\to_{t_i}U^i=Y_iU^{i-1}\longrightarrow Y_i T_{i-1}^0.
$$
The second edge at $i=1$ is ordinary. Otherwise its threshold is $Y_i Y_{i-1}t_{i-1}>Y_i t_i>U^{i-1}_h$, so its witnesses fix the earlier column and the usual composition works. Transport by $Y_i$ to obtain $U^i\to_{Y_i t_i}T_i^0$. Precomposing with $S\to U^i$ works by the same fixation argument.

Finally, $P_0^2 x<E_0 d_0$ for $x<E_0 b_0=b_0$. Inductively, $t_i<E_{i-1}b_{i-1}$ gives
$$
 P_i^2(Y_i t_i)=Y_i P_{i-1}^2 t_i<Y_i(E_{i-1}d_{i-1})
 =E_i A_i d_{i-1}<E_i c_i<E_i d_i.
$$
Here $d_{i-1}<b_i$. This proves the claimed preservation since the entries at the preceding stage are below $E_{i-1}d_{i-1}<Y_i t_i$. For the first graph anchor compose $U^{n-1}\to_{t_n}P_n S\to P_n T_{n-1}^0$ and apply $P_n$, obtaining the threshold $P_n t_n$ as claimed.

[F]: ../columns-and-reflection/F-full-rank.md
