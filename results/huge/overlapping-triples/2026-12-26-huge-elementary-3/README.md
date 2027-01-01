> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-3/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# Crossing a cut while carrying a hidden action

[Problem P][P] · [Five marks][five] · [Hidden rows][lower] · [Checker](check.py)

Two constructions address different parts of the induction problem.

1. **A crossing for any given table.** Keep all of $T$ with its original multiplication. Add one level below it, keeping all the old levels in place. There are simultaneous witnesses $-1\to0\to r$ for every proper level $r>0$ killed by all old rows at level 0. Their labels carry the higher action of $T$. This endpoint condition is exact if the images of the witnesses under old level-0 multipliers must have at most one visible output.
2. **A crossing with a genuine overlap.** There are five-mark configurations indexed by an arbitrary finite table $K$. The first witness $x_t$ has the same mask for all indices $t\in K$. Its square also has a fixed mask. Four multiplications by one fixed right argument turn $x_t$ into a witness $0\to1\to d(t)$, reaching into $K$ for every proper $t$. The intermediate multiplier producing this new crossing works on **every** $x_s$. A fifth test reads a distinct code for $t$.

Section 5 combines them. For any $K$ the family of new crossings can have one common mask, with its common endpoint starting a trajectory that reads the hidden index.

The gap between the two results is substantial. The first works for an arbitrary table above the cut, but the chosen endpoint cannot be the middle of an old triple starting at 0. The second allows that overlap in a particular family. Neither proves P for arbitrarily many marks.

## 1. The endpoint test

Use a finite algebra with $e*y=y$, $y*e=e$, left distributivity, and total preorder $x\le y$ iff $L_x^3(y)=e$, where $L_x(y)=x*y$. Write $d(x)$ for the level and $p(i)$ for the action of $L_p$ on level $i$. The mask is the list of visible outputs, those below the top $\infty$. A witness $x:i\to j\to k$ has level $i$ and moves $i$ to $j$ and $j$ to $k$.

We use the [standard action calculations][laws]. Every left translation is an endomorphism, fixes the levels below its first move and increases strictly until saturation. Put $U_t=L_t^3$, an idempotent cutting at $d(t)$. For each endomorphism $F$ fixing $e$ one has $F L_t=L_{F(t)}F$ and $F U_t=U_{F(t)}F$. If $p*t=e$ then $L_p U_t=L_p$.

Let $T$ be any such table with at least one proper level, numbered from 0. Write

$$
Z=\{p:d(p)=0\},\qquad
A=\{t:d(t)>0,\ p*t=e\text{ for all }p\in Z\}.
$$

The set $A$ is a final segment by levels, including $e$. All higher multipliers preserve it by extensivity. If there are at least two proper levels it contains the highest proper level.

Suppose we have added just one new level $-1$ below $T$, with $x:-1\to0\to r$. For $p\in Z$ put $j=p(0)$. Transport forces

$$
d(p*x)=-1,\qquad (p*x)(-1)=j,\qquad (p*x)(j)=p(r).
$$

Thus if $p*x$ has at most one visible output then $p(r)=\infty$. Conversely the construction below achieves exactly this restriction for all endpoints in $A$. If one wants to allow $p(r)$ visible, there is already a numerical constraint. The interval $[-1,j]$ must embed increasingly into $[j,p(r)]$, so $p(r)\ge 2j+1$. In particular a table with an old $0\to1\to2$ cannot simply acquire $-1\to0\to1$ while keeping the old spacings.

## 2. Construction above the new level

First add formal cuts $C_t$ for $t\in T$ of strictly positive level, with $C_e=e$. As in the [tail construction][tail], extend every identity-preserving endomorphism $F$ used here by $C_t\mapsto C_{F(t)}$. Use these extensions of $L_p$ for old rows $p$, and the extensions of $U_t$ for $C_t$. Transport for $L_t,U_t$ proves left distributivity, and cubing either row at $t,C_t$ gives the same action. So $d(C_t)=d(t)$.

Call the resulting table $H$ and put $V=H\setminus Z$. On $V$ define $\kappa(t)=C_t$ for old $t$ and $\kappa(C_t)=C_t$. Thus $p*\kappa(h)=\kappa(p*h)$ on $H$ for $h\in V$.

Adjoin labels $B(z,t)$ at level 0 for $z\in Z$, $t\in A$. Write $M$ for $Z$ together with these new labels and $P_0=V\cup M$. Use these rules, with the overlap at two new labels giving $C_t$ from both directions.

- $B(z,t)*q=C_t$ for $q\in M$ and $B(z,t)*q=e$ for $q\in V$.
- $p*B(z,t)=B(p*z,p*t)$ for $p\in V$.
- $p*B(z,t)=\kappa(p*z)$ for $p\in M$.

Here $p*z,p*t$ in the second rule belong to $Z,A$ respectively, also for formal cuts. The map $\kappa$ still commutes with the action of every $p\in P_0$ on $V$. In particular every row in $M$ kills every $C_t$ for $t\in A$.

**Verification on $P_0$.** On this table $p*q\in M$ exactly when $p\in V$ and $q\in M$. This and $C_t*C_t=e$ show that each $B(z,t)$ preserves multiplication. For an old left multiplier $p\in H$, preservation on two old arguments is already known.

- For $p*(B(z,t)*q)$ the case $p\in V$ just transports $C_t$ and preserves the two classes $M,V$. If $p\in Z$, both sides give $e$. Indeed $p*B(z,t)$ is a cut at $p(0)$ and $p*q$ is at least that high.
- For $p*(q*B(z,t))$ with $q\in H$, if both $p,q$ are in $V$ both indices transport by distributivity. Otherwise the two answers are $\kappa(p*(q*z))$ and $\kappa((p*q)*(p*z))$.

This proves distributivity. A $B$ row moves 0 to $d(t)$ and kills higher inputs. Old rows act on all new level-0 inputs as on level 0. Hence all comparisons agree with the stated levels.

## 3. The new bottom and its crossings

Put two families at level $-1$, namely $X(z,t)$ for the same indices as $B$, and $W(h)$ for $h\in V$. For $p\in P_0$ define

$$
p*W(h)=W(p*h),\qquad
p*X(z,t)=
\begin{cases}
X(p*z,p*t)& p\in V,\\
W(p*z)& p\in M.
\end{cases}
$$

The remaining rows use only the type of the right input.

| Left input | Right in $V$ | Right in $M$ | Right of type $X$ | Right of type $W$ |
| --- | --- | --- | --- | --- |
| $W(h)$ | $e$ | $e$ | $\kappa(h)$ | $\kappa(h)$ |
| $X(z,t)$ | $e$ | $C_t$ | $B(z,t)$ | $B(U_t z,e)$ |

In particular $X(z,t)*X(z,t)=B(z,t)$ and $X(z,t)*B(z,t)=C_t$. This proves the claimed crossing for $t\ne e$. The whole index $t$ can be read from that last label, even for two equivalent levels. The formula for $p*X$ carries the action of every positive old row on both indices. All shifted rows $p*X$ for $p\in Z$ are of type $W$ and have at most one visible output.

**Checking distributivity.** For $p,q\in P_0$, transport on $W$ follows from the old identity. Transport on $X$ gives another $X$ with both indices transported if $p,q\in V$. Otherwise the comparison is between $W(p*(q*z))$ and $W((p*q)*(p*z))$.

It remains to check $p*(a*y)=(p*a)*(p*y)$ when $a$ is new and $p\in P_0$. For $a=W(h)$ use commutation with $\kappa$ and preservation of the bottom. For $a=X(z,t)$ and $p\in V$, all four columns are preserved by transport, using $p*(U_t z)=U_{p*t}(p*z)$. For $p\in M$, the two old columns give $e$ on both sides. The two bottom columns both give $\kappa(p*z)$ since $p*(U_t z)=p*z$.

Finally a $W$ row preserves products because $a*y$ is bottom exactly when $a$ is old and $y$ is bottom, and $\kappa(h)$ kills itself. For a fixed $X(z,t)$ row, write $D=B(z,t)$ and $D'=B(U_t z,e)$. It sends the four columns to $e,C_t,D,D'$. Check the left argument of the input product in turn.

- A row in $V$ preserves the four columns.
- A row in $M$ takes the first two columns into $V$ and both bottom columns into $W$. Left multiplication by $C_t$ kills $e,C_t$ and takes $D,D'$ to $D'$ by idempotence of $U_t$.
- An $X$ row takes the old columns into $V$ and the bottom columns into $M$. Left multiplication by $D$ kills $e,C_t$ and takes $D,D'$ to $C_t$.
- A $W$ row always lands in $V$, and $D'$ kills all four images.

This proves the identity. All old rows fix the new bottom level. The masks of $W(h)$ and $X(z,t)$ are $(d(h))$ and $(0,d(t))$ respectively, with an invisible final entry omitted. Their third iterates kill everything. Both identity laws are immediate, so the stated levels give the intrinsic comparison.

**Limit of this construction.** If an old $p$ witnesses $0\to r\to s$ then $p(r)=s$ is visible, excluding $r$ from $A$. The preceding test says exactly why the $W$ rows will need more visible outputs for a general induction.

## 4. A hidden multiplier that produces an overlapping crossing

We now allow longer shifted rows in a specific family. This example uses the [five-mark table][five] at width 17 with its changed row 12. Adjoin just the classical residue $65529$ to its 2,932 elements. Its period is $(0,65530,131068,131070)$, with all outputs already present. Every proper old row reads it just as it reads $131065$, since the two agree modulo $65536$. It reduces to 25 at width five. Hence the same [one-row argument][five] applies to the enlarged 2,933-element table $B$. The checker verifies the level tests, the small homomorphism and the products below.

The unique highest proper element is $u=65536$. Replace that level by any finite table $K$ satisfying the laws of P, using the [tail construction, §§1–2][tail]. Explicitly, add cuts $C_t$ to $K$ for all $t\in K$, with $C_e=e$. Write $i_t(y)$ for the copy of a lower label $y$ with endpoint $C_t$ and $i_t(u)=C_t$, $i_t(e)=e$. Identify $i_t(u*y)=i_e(y)$ for lower $y$. The essential rules for lower $y,z$ are

$$
i_t(y)*i_s(z)=i_t(y*z),\qquad p*i_t(y)=i_{p*t}(y)\quad(p\in K).
$$

An upper cut acts by the corresponding power $U_p$ on the index. A lower row kills all of $K$ and its cuts. These are precisely the hypotheses and operations checked in the linked proof.

Put $a=i_e(131065)$, $b=i_e(131042)$ and $x_t=i_t(65529)$. Here the cut for **crossing** is immediately above level 0. Thus the upper subalgebra includes the old levels 1 through 15 as well as $K$ and its cuts. For $p\in K$,

$$
p*x_t=x_{p*t}.
$$

All $x_t$ have mask $(1,2)$ and trajectory $0\to1\to2$, and all $x_t*x_t$ have mask $(0,2)$. Nevertheless, with $R(y)=y*a$,

$$
R^j(x_t)=i_t(65529+j)\quad(0\le j\le4).
$$

In fact the first step is also the square. Put $h_t=R^3(x_t)$. Then for every $s\in K$,

$$
h_t*x_s=R^4(x_t)=i_t(65533),\qquad R^4(x_t)*b=C_t.
$$

For proper $t$ the multiplier $h_t$ has level 2 and sends 2 to the level of $t$ in the new table. It changes **any** of the original trajectories into $0\to1\to d(t)$. A shorter test $R^2(x_t)*b=C_t$ recovers the code directly. In particular no identification of labels having the same mask would preserve these products.

These crossings participate in the consecutive triples

$$
x_t:0\to1\to2,\qquad b:1\to2\to4,\qquad i_t(12):2\to4\to d(t).
$$

Every proper $t$ therefore supplies a five-mark configuration. For any $p\in K$, applying $p$ to its first witness before decoding gives $C_{p*t}$, including when $p*t=e$. The decoder recovers labels of cuts. It does not identify those cuts with the elements of $K$ as a multiplication table.

**Where the overlap ends.** The upper subalgebra starting at 1 is special here. The copy of $K$ itself begins at 16. Every label strictly below 16 still kills every input at or above 16. Consequently these many configurations cannot be combined by taking two marks from $K$ and one from below it. An arbitrary extension needs replacements for the single moves of §3 that realize the forced values at $j$ in §1 while respecting all the transported products.

## 5. Combining the two constructions

As a concrete instance of §§1–3, take $T$ to be the original 2,932-element example. Its 738 elements on level 0 kill exactly the levels from 9 onward **in common**. This gives 114 indices in $A$, of which 46 are at level 9. All of $A$ fixes $z=131065$. Thus $p*X(z,t)=X(z,p*t)$ for every $p,t\in A$. The entire action of this upper segment is represented by new bottom elements. The 46 labels for indices on level 9 have one mask and all witness $-1\to0\to9$.

We can make the family arbitrarily large, keeping the same endpoint. Apply the replacement rule of §4 to the original 2,932-element table, with any $K$ as the replacement. Call the result $T$ and use it as the input of §§1–3. Every level-0 row still kills all inputs from 9 onward because replacing the last output does not extend a mask. Every element on levels 9 and higher still fixes $z=i_e(131065)$, by the replacement rules and $65536*131065=131065$ in the base.

For each $s\in K$ put $t_s=i_s(61952)$, and call the cut for $s$ inside the replacement $D_s$ to distinguish it from the new cuts $C_t$ of §2. The original products $61952*61952=64512$ and $61952*64512=65536$ give

$$
t_s*t_v=i_s(64512),\qquad t_s*(t_s*t_v)=D_s.
$$

In particular the $t_s$ are distinct. For every $p,s,v\in K$, putting $y_s=X(z,t_s)$ gives

$$
p*y_s=y_{p*s},\qquad y_s*(y_s*y_s)=C_{t_s},\qquad
t_s*(t_s*y_v)=X(z,D_s).
$$

The first equality carries the entire action of $K$ inside a single mask. The second distinguishes all indices as actual labels. The last produces a new crossing by acting twice with the indexed upper multiplier. For $s\ne e$ the trajectories involved are

$$
y_v:-1\to0\to9,\qquad t_s:9\to10\to d(s),\qquad
X(z,D_s):-1\to0\to d(s).
$$

Here $d(s)$ is the level inside the combined table. The common endpoint 9 is the *first* level of the upper triple. To add a mark by the consecutive-triples argument one would need a triple with 9 as its *middle* level and 0 as its first. This is precisely the excluded case of §3. The equations use $t_s$ as a left multiplier. Recovering the cut $C_{t_s}$ by right tests alone does not give access to that multiplier.

## 6. Reproduction

Run `python3 check.py` with assertions enabled. The checker implements §§2–3 and tests the full law on examples obtained from the first five classical tables by keeping elements whose third iterate kills themselves. The largest test gives 197 elements and 7,645,373 ordered triples. For §§4–5 it checks the finite base cases and the 114-element index set. The arbitrary-$K$ statement uses the general algebraic construction.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
[five]: ../2026-12-26-huge-elementary-2/README.md
[tail]: ../2026-12-26-huge-elementary-2/tail.md
[lower]: ../2026-12-26-huge-lower-2/README.md
[laws]: ../2026-12-26-huge-lower/README.md
