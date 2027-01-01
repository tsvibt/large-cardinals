> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/Stopping.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Stopping and advancing

An alternative elimination of the relation in [Two equal maxima](Maxima.md). No special argument or prescribed set occurs in the statement. It uses the outputs of one member and the arguments of the family as a whole.

## Question

Let $X=\{0,1\}^{2n}$, $Y=2^{[n]}$, $T_h=T\cap[h]$, with positions numbered from 1. Compare sets by membership strings, with position 1 first and $1>0$. Partial maps conflict if they disagree at some common argument.

**For every $k\ge4$ does some $n>k$ work?**

Take any family $P$ of $k$-entry partial maps $X\times Y\rightharpoonup Y$ such that **every $2^n$ rows support $2^{nk}$ pairwise conflicting members**. Support means all their arguments lie on those rows.

Some $f\in P$ admits $k\le a<h\le n$ such that each entry $f(x,T)=F$ satisfies one of
$$
\begin{array}{ll}
\text{Stop} & F=T_h\subseteq[a],\\
\text{Advance} & F_h\ge T_h,\quad |F_h|>a.
\end{array}
$$
The advancing outputs must satisfy the following.

* They depend only on the row $x$.
* The third smallest member of $F$ has the parity of the first difference of $x$ from each other advancing row.
* If $F$ meets $[k]$, then $(x,F)$ agrees through level $h$ with an argument of some member of $P$. Agreement through level $h$ means agreement in the first $2h$ bits of the strings and the first $h$ bits of the sets.

The last requirement is an inclusion of projections. Write $\pi_h(x,T)=(x\restriction 2h,T_h)$. The projection of the output pairs meeting the test must be contained in $\pi_h(\bigcup_{g\in P}\operatorname{dom}g)$. Stopped outputs satisfy this automatically by their own arguments.

## Claim

Replace $[k]$ only in the last bullet by $[d]$, $d\ge1$. Use width $w\ge4$ in place of $k$ elsewhere. This assertion for all widths is equivalent over PA to [the original finite game](Proofs.md#the-starting-principle) $L_d$. The displayed diagonal assertion is equivalent to $\forall d\,L_d$. A single lower threshold $a$ works on all rows, so in reverse one sequence of increases per round takes care of every live record.

## Forward

Use the [forward proof for maxima](Maxima.md#forward-proof), with the default of parity $d+3$, $K=2^{10(w^2+1)}(2d+30)$ rounds and a corresponding horizon $n$. Form the auxiliary relation
$$
 A=\bigcup_{g\in P}\operatorname{dom}g\ \cup\ \{(x,B):x\in X\},\qquad B=[d+1,n].
$$
Use its grid construction and commitment to get $2^n$ rows $C$ with first differences of the selected parity. Take a full conflict family supported on $C$. Its members partition the total maps on those rows by completion since each fixes a fraction $2^{-nw}$. The [extremal-family search](Maxima.md#the-extremal-family) finds a member by at most $w^2$ adaptive queries, all at actual arguments in the family.

Apply the answer procedure for maxima. On each used row the first visit stores a representative $(y,U)\in A$. An answer is either this full $U$, with $T_h\le U$ at the eventual level, or the entire trace $T_h$ already fixed at the time of the answer. Indeed a visible first difference in favor of $T$ enables a quiet attack after settling visibility of its first three positions. If fewer than three can be seen, the visible trace is already fixed. In the other direction the answer stays $U$.

Let $a$ be the cut after all coordinate queries and $h$ the cut after $d+2$ final filler rounds, leaving a spare inspection. Then $a\ge w$. Every stopped trace lies in $[a]$. Every stored grid choice has more than $a$ marks through $h$ by the final inspection, and the default has $h-d>a$. All advancing outputs on a row are the same $U$ and $T_h\le U_h$. If $U$ meets $[d]$, the pair witnessing it is an argument of $P$, since $B$ misses $[d]$. The spare round ensures the required agreement with $y$. Third-position parity follows from the grid and default. These properties survive restriction to the member located by the search. Take $d=w$ for the diagonal.

## Reverse

To solve $r$ rounds of $L_d$, use
$$
 D=d+8,\qquad v=1+r(D+1),\qquad w\ge\max(2v+2,d+4).
$$
Use the asserted dimension $n$ for width $w$, with $N=\lfloor n/D\rfloor>r$. The proof works with either $[d]$ or $[w]$ in the last bullet.

Build the [board relation](Maxima.md#encoding-a-board) $A$ at the projected pairs $D,2D,\ldots,ND$. In the fiber of each long string put $B=[d+1,n]$, the sets $\{1,2,t\}$ for $4\le t\le n$, and
$$
 \{g,d+2+i,d+4+i+j+((d+i)\bmod 2)\}\cup\{Dt:t\in Q\}
$$
for each grid path $Q$ on the projected play at $(g,i,j)$. The three initial positions order the entries and precede all tail marks. The default and all grid codes miss at least one of positions 1 and 2.

### Recovering the commitment

For a homogeneous $2^n$-set $C$ of rows with parity $p$, call a partial assignment on $A_C$ good at $(a,h)$ if it meets the stop and advance tests with $a\ge w$, and each advancing value has third parity $p$ with **some pair in $A$** agreeing through $h$ with $(x,F)$. Goodness at the same pair survives restriction.

Suppose for contradiction that on every such $C$ there is a query procedure forcing failure within $v$ queries. Branch over all answers to get a partition of the total maps on $A_C$ by bad terminal assignments. Refine each by fixing answers at $(x,B)$ on every used row and at two prescribed distinct rows of $C$, in all ways. This takes at most $2v+2$ entries. Pad to $w$ by fixing answers at $B$ on fresh rows of $C$. The resulting $2^{nw}$ assignments conflict pairwise.

Every used row contains $B$ and must advance if the test is met, since $B_h$ contains $h$ when $h>w>d$. Thus at least two advancing rows determine the required parity. An advancing $F$ missing $[d]$ on such a row must coincide with the advancing answer on $B$, so $F_h\ge B_h$. Missing $[d]$ forces equality. Its prefix is therefore witnessed by the real default in $A$ even if the family's last requirement was silent about this $F$.

For each nonhomogeneous $2^n$-set choose three rows exhibiting both parities. Such a triple exists by fixing one row and examining the parities to the others. Take all assignments on $w$ distinct $B$ arguments in those rows and the rest of the block, including the triple. All rows would have to advance, and one of the three rows is incident to both parities.

Take the union of all the families. Every argument belongs to $A$, and every $2^n$ rows support a full conflict family. A successful member must come from a homogeneous block. Its advancing values meeting $[d]$ have prefix witnesses in $A$ by the last bullet, and the others by the default argument. Restricting to the original terminal assignment contradicts badness.

Hence some $C,p$ admit answers to $v$ successive queries with a good pair $(a,h)$ at every stage, by finite backward induction. This supplies a bit commitment by the maximal splitting property of $C$. Project it by fixing skipped opponent bits and simulating skipped strategy bits, producing a canonical lift $x$ of each compatible play.

### Recovering the windows

Take the least good $h=H$ after the queries so far, allowing any $a$. These least levels never decrease. First fix an answer to $(x_*,B)$ at an arbitrary $x_*\in C$. We start with $H>w\ge Dr$. On any row with a $B$ answer it must always advance, fixing an entire set $F$. At every later good level its trace comes from a grid code or the default since the three-element sets cannot satisfy the count. It therefore misses position 1 or 2.

Querying $(x_*,\{1,2,H\})$ forces a stop. At every subsequent good $h\ge H$ this input beats the fixed advancing value on its row. Hence $a\ge H$ and $h>H$. Such a query could not have been fixed already since it rules out the current least level.

At the start of a round let $H_0$ be the least good level. Maintain $Dp_0\le H_0$, where $p_0$ is the old board cut, initially $r$.

* On a play request query $(x,B)$ at its lift, reusing any prior answer. Choose $(y,S)\in A$ maximizing the simultaneous agreement length $\ell$ of $x,y$ through $2\ell$ and of $F,S$ through $\ell$. Use the full default if applicable. For a grid code reply with the corresponding path through times $t$ with $Dt\le\ell$. This is legal by prefix dependence, and agrees with the fixed trace at every later good level since each is at most $\ell$.
* For an attack query the grid code of its path on the same lift. A default cannot attack since all default replies are full.

Then force $D$ successive increases at $x_*$. At the final least level $H_1$ every associated $a$ satisfies $a\ge H_0$. Also $H_1\ge H_0+D$, so $q=\lfloor H_1/D\rfloor>p_0$. At most $1+r(D+1)=v$ queries have been used.

Every older live grid record has more than $H_0$ visible marks including its three initial positions, hence more than $p_0$ tail marks through $q$. Full defaults meet the count. At the end of the attack round the attacking code already beats the selected trace, since an earlier entry differs at a position visible by the selected triple, and a same-entry first difference was visible at the old cut. This persists. The attacking code therefore always stops, as it cannot advance to the fixed value on its row. Its fixed answer equals the entire visible trace at the end of the attack round and at every later good level. No further mark is possible in a strictly later window.

This finishes the reversal. The arguments are finite paper reductions over PA. No formal verification is claimed.
