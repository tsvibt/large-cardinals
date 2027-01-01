> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-2/tail.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# The whole action of a table inside one mask

[Five marks][five] · [Four marks][four] · [The lower-bound question][lower]

Let $T$ be any finite table satisfying the laws of [P][P], with or without marked levels. Thus $e*x=x$, $x*e=e$, multiplication is left-distributive, and $L_x^3(y)=e$ defines a total preorder, where $L_x(y)=x*y$.

**Construction.** There is another such table containing $T$ and a family $x_t$ indexed by every $t\in T$, including $e$, such that

$$
p*x_t=x_{p*t}\qquad(p,t\in T).
$$

All the $x_t$ have exactly the mask $(0,2)$ on the full table. They fix level 0, move 1 to 2 and kill every level from 2 onward. Two fixed right arguments $a,b$ distinguish every member, even indices with identical level actions. In fact $(x_t*a)*b=C_t$ for distinct elements $C_t$.

So it is possible to realize the whole left action of $T$ inside one mask, a stronger phenomenon than recovering just its levels. This is an existence construction. It does not show that every witness to P must contain such a family.

## 1. Remembering an element while cutting at its level

Make a larger upper table $H$ from $T$ by adjoining a formal $C_t$ for each $t\ne e$, with $C_e=e$. Extend any identity-preserving endomorphism $F$ of $T$ to a function $\widehat F$ by $C_t\mapsto C_{F(t)}$ and the old rule on $T$. Use the following left translations on $H$.

$$
L_p^H=\widehat{L_p},\qquad L_{C_t}^H=\widehat{L_t^3}.
$$

The rules agree at $e$. For any such $F$, the transport identity $F L_p=L_{F(p)}F$ on $T$ holds also with the two translations cubed. Extending both identities shows $\widehat F$ is an endomorphism of $H$. In particular every left translation is one.

Write $U_t=L_t^3$. Reflexivity gives $U_t(t)=e$, hence $U_t L_t=U_t$ and $U_t^2=U_t$. Thus cubing the two displayed translations gives identical operators for $p$ and $C_p$. Their level is the old level of $p$, since sending $C_s$ to the identity is equivalent to sending $s$ there. The levels of $H$ are exactly those of $T$. In particular

$$
C_t*C_t=e,\qquad p*C_t=C_{p*t}.
$$

The set $D=\{C_t:t\in T\}$ is closed under every left translation of $H$.

## 2. Replace a last level by the upper table

Start with any lower table $B$ satisfying the laws of P and having a *single element* $u$ at its highest proper level. Put $X=B\setminus\{u,e\}$. Then $u*u=e$, and $x*u=e$ for $x\in X$ by strict increase until saturation. Write $U=L_u$. It fixes lower levels, $U^2=U$, and for $x,y\in X$,

$$
x*U(y)=x*y,\qquad U(x)*y=U(x*y).
$$

Indeed $L_x L_u=L_{x*u}L_x=L_x$, and $U(x)*y=U(x)*U(y)$ by the same identity.

Keep $H$ and add symbols $i_c(x)$ for $c\in D$ and $x\in X$. Identify $i_c(Ux)=i_e(x)$ for all $c$. Explicitly, every $U$-fixed element has one copy, and every other element has one distinct copy for each $c\ne e$. Its copy at $e$ is the fixed element $Ux$. Also write $i_c(u)=c$ and $i_c(e)=e$. Use the old products on $H$ and, for $p\in H$, $c,d\in D$, and $x,y\in X$, set

$$
p*i_c(x)=i_{p*c}(x),\qquad i_c(x)*p=e,\qquad
i_c(x)*i_d(y)=i_c(x*y).
$$

These are well defined. The right identification in the last rule uses $x*U(y)=x*y$, and the left one uses $U(x)*y=U(x*y)$ together with $i_c(Uz)=i_e(z)$ for every $z\in B$. This last equality holds also at $u,e$.

Each $i_c$ is a homomorphism on $B$. The only mixed check needing attention is $c*i_c(x)=i_{c*c}(x)=i_e(x)=i_c(Ux)$. For the full distributive law let $\rho$ collapse $H$ to $e$ and send $i_c(x)$ to $Ux$. This is a homomorphism to $B$ by the rules. A lower left translation by $i_c(x)$ is $i_c L_x\rho$, hence preserves products. An upper left translation by $p$ satisfies $L_p i_c=i_{p*c}$ on $B$. This identity verifies preservation of lower products and of products with lower left input and upper right input. For an upper left input $q$ and a lower right input one uses $p*(q*c)=(p*q)*(p*c)$ in $H$.

The levels consist of the levels of $X$ followed by those of $H$. An upper multiplier leaves lower levels fixed. A lower multiplier acts as before on lower inputs, replacing the old output level of $u$ by the level of $c$, and kills every upper input. This description proves the comparison by three applications. Any lower trajectory that hit $u$ now reaches $c$ instead and is killed at the following step.

## 3. A fixed two-argument test

Use the [28-element table][four] inside $A_5$ for $B$. Here $u=16$ and the lower levels are 0 through 3. Three direct products are

$$
16*10=26,\qquad 10*25=11,\qquad 11*2=16.
$$

Take $x_t=i_{C_t}(10)$, $a=i_e(25)$ and $b=i_e(2)$. In $B$ the mask of 10 is $(0,2)$, so the replacement leaves its outputs unchanged. Yet

$$
(x_t*a)*b=i_{C_t}(11)*i_e(2)=i_{C_t}(16)=C_t.
$$

The first multiplication rule gives $p*x_t=x_{p*t}$. There are 14 fixed elements of $X$ under $U$, namely residues 18 through 31, and 12 others. For $n=|T|$ the resulting table therefore has $(2n-1)+14+12(n-1)=14n+1$ elements. Taking $T=B$ gives a 393-element test case, checked on all 60,698,457 ordered triples. Taking the [five-mark table][five] gives 41,049 elements with all 2,932 members of its left action visible in this single mask.

**Where this stops.** Any old triple ending at $u$ now has a copy ending at any chosen proper upper level. The original upper table and all its triples survive. But every lower multiplier kills every upper input. Consequently **no trajectory has a lower first level and two proper upper levels**. This explains how to reproduce the hidden action while still missing the overlapping triples needed for an induction adding marks.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
[four]: ../2026-12-26-huge-elementary/README.md
[five]: README.md
[lower]: ../2026-12-26-huge-lower/README.md
