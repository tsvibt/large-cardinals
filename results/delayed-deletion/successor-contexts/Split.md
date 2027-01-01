> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-successor-contexts, commit 4bffeea187e7, path jobs/2026-12-31-dd-successor-contexts/Split.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# The fifth test forces two copies of one mask

Take a DD algebra with names as in [README.md](README.md). Work in the normalized coordinates of [First-tests.md](First-tests.md), with $h(0)=1$, $h(1)=2$ and $r=h(2)<s$. Keep the names if coordinates are compressed. For readability use a name also for its mask when writing its entries. Let $Sx=x*g$.

**Theorem.** Assume just the following fragment of the one-way test for all generated $x,y$.
$$
P_5\big((x*y)*(x*g)\big)\ \Longrightarrow\ P_5\big(x*(y*g)\big). \tag{F}
$$
Then some generated name $p$ has mask $(0,2)$ and $Sp$ has mask $(2,t)$ with $2<t<s$. On the other hand, if the left comb returns to the identity mask, some generated name $q$ has mask $(0,2)$ and $Sq$ has mask $(2)$.

Consequently any solution of the return and contraction criterion must distinguish two names for $(0,2)$ even in choosing its successor. This holds when every other product can depend on the names. Only **two instances** of (F) will be used.

### Obtaining a cut with a prescribed first move

If $d(a)=r<s$ and $a(r)<s$, put $b=a*a$. Then $d(b)=a(r)>r$, so $b$ fixes $r$. Hence $a'=b*a$ still has first move $r$, while
$$
a'(r)=a'(b(r))=b(a(r))>a(r).
$$
Iterate until the value at $r$ reaches $s$. Thus every attained first move has its prefix identity among the generated masks. No enlargement is necessary. In particular $g*(g*(g*g))$ has first move $h^3(0)=r$. We obtain a generated name $x$ that fixes positions below $r$ and sends everything from $r$ on to $s$.

### Two contractions force the long successor

Put $y=g*g$. Its entries at $0,1,2$ are $0,2,r$ by the DD equations. Write $c=y*g$. Then $c(0)=2$ and $c(2)=r$, so
$$
2<c(1)<r.
$$
In particular $r\ge4$. The product $x*c$ begins with $2,c(1)$ because $x$ fixes both inputs and both outputs. By the scalar formula in [First-tests.md](First-tests.md), for a mask starting with 2 the test $P_5$ says precisely that its second entry is invisible. Thus $P_5(x*c)$ is false.

Apply (F) by contraposition to $x,y$. With $p=x*y$ this says
$$
\neg P_5\big(p*(x*g)\big).
$$
The mask of $p$ is exactly $(0,2)$ since $x$ fixes $0,1,2$ and kills $r$. Apply (F) a second time, now to $p,x$, to get
$$
\neg P_5\big((p*x)*(p*g)\big).
$$
Here $p*x$ is terminal since $p(r)=s$, so the displayed product has the same mask as $p*g$. The fifth test depends only on the mask, whether or not the two names agree. Finally $(p*g)(0)=2$ and $(p*g)(2)=s$. Failure of the test gives the asserted visible middle entry.

### Return forces the short successor

No $g_1,\ldots,g_6$ is terminal, by the scalar formulas at $g$. If $g_m$ is terminal put $q=g_{m-6}$. Then $P_5(Sq)$ holds. The same formulas give $Sq=(2)$ as masks, since the other branches give $0,1,2<s$. Thus $q(0)=d(Sq)=0$. Evaluating $(Sq)q=qh$ at 0 gives $q(1)=2$ and evaluating at 1 gives $q(2)=s$. This is the claimed second copy.

### Consequences and scope

* Over normalized masks alone, the fourth offset is the last one that can be automatic for returning choices. If there is a return, one of the two explicit generator triples above fails at the fifth offset.
* The uniform selector in Section 4 of [First-tests.md](First-tests.md) makes the long choice for $(0,2),h$. It cannot return. The split theorem shows this tradeoff is inherent to any selector depending only on normalized masks that meets (F).
* At classical level five, tags 18 and 26 have the same mask $(0,2)$. Their successors 19 and 27 have masks $(2,3)$ and $(2)$ respectively. These are precisely the two occurrences produced by the proof. [check.py](check.py) repeats the construction through level 10.
* Normalization can merge different original masks. The theorem forces two names over the normalized image. It makes no claim that a selector on uncompressed positions necessarily identifies them. Nor does this argument exclude a history-dependent construction or the restricted tests in [Sparse.md](Sparse.md).

## A matching construction with just one duplicated mask

Here is a positive result at the same offset. Start with a normalized board closed under cuts, with $r=h(2)<s$. Suppose there exists **some** path from $h$ to the identity by legal successor steps. Then, duplicating only the mask $P=(0,2)$, one can retain a shortest such return and satisfy (F) simultaneously for all names. All tests at smaller offsets hold as well. The construction also works at offset five with $g$ in the last argument replaced by any $z$ with $z(0)\ne 1$ or $z(1)=2$.

Take a shortest path. Its masks are distinct by deleting loops, so one can prescribe the corresponding successor answers by mask. The short-successor argument above applies to the last six steps, as the scalar formulas do not depend on choices. Thus $P$ occurs exactly once and is followed by $(2)$. It is preceded by a mask whose first entry is 1, since its successor has first move $d(P)=1$.

Make two copies $P^-,P^+$, called short and long. The following rules specify an operation. Use the right name unchanged for a terminal left operand. Otherwise apply the rules in order.

1. If the left name is $P^-$ and $b(0)=1$, take the output mask $(2)$. This is legal because $P(b(1))=s$.
2. For all other pairs with $a(0)=0,a(1)=2,b(0)=1,a(b(1))=s$, take a fixed mask $(2,t)$ as in Section 4 of [First-tests.md](First-tests.md).
3. Otherwise keep the prescribed path answers for right operand $g$ wherever prescribed, and choose arbitrary legal answers elsewhere.
4. When the output mask is $P$, assign $P^-$ if the left operand has first entry 1, and $P^+$ otherwise.

Rule 2 can apply to a successor only when the left mask is $P$, since $h(1)=2$. The unique path occurrence of $P$ is assigned $P^-$ by rule 4. Thus the entire shortest path is preserved.

To verify the test take $L=x*(y*z)$ and $D=(x*y)*(x*z)$. If $x$ is terminal these are the same name. Otherwise the only possible failure has $x(0)=y(0)=0$, $z(0)=1$, $(xy)(1)=2$, $L(1)<s$ and $D(1)=s$, by the fifth-test calculation. Put $X=x*y$ and $Y=x*z$.

* If $x(1)=1$, then $X$ starts with $0,2$ and $Y(0)=1$. Even if the mask of $X$ is $P$, it is the **long** copy by rule 4, since $x(0)=0$. Hence $D(1)$ is visible.
* If $x(1)=2$, then $y(1)=1$ and $(y*z)(0)=1$. The short copy for $x$ would give $L(1)=s$, so it is excluded. Therefore $Y(1)$ is visible. For $z(1)=2$ we have $Y(2)=x(2)$, so $Y(1)<x(2)\le d(X)$. As $X$ fixes 1, this gives $D(1)=X(Y(1))=Y(1)<s$.

This proves the claim. If (G) is available for the nonspecial pairs with $a(b(1))<s$, the same construction gives the fifth test for all triples. For the long special answers choose the second entry below $a(2)$ using the prefix of $a*h$ if $a(2)<s$, as in Section 5 of [First-tests.md](First-tests.md). The case $a(2)=s$ already works. Prescribing a shortest path is compatible with these constraints because for a nonspecial pair with $b=h$ every answer has second entry strictly below the visible third entry $a(2)$.

Thus, conditional on existence of a returning path, **one extra name is both necessary and sufficient** for return together with (F) on a normalized board closed under cuts. This addresses the first nonautomatic offset. It does not construct the return in arbitrary width or ensure the offset-six test.

## The sixth test forces a second split

Suppose in addition that terminal names act as left identities and the same generator-triple implication holds at offset 6. Use the notation from the necessity proof above. Then **the mask $(1,2)$ must also have two names**.

Indeed $u=g_{m-7}$ exists, since $q=g_{m-6}$ has mask $P$ and cannot be $g$. Since $Su=q$, we get $u(0)=d(q)=1$, $u(1)=q(1)=2$ and $u(2)=q(2)=s$ by the square. The name $v=x*g$ has that very same mask because $x$ fixes $0,1,2$ and kills $r=h(2)$.

The two occurrences have opposite behavior with **one common right argument**. We have $\neg P_6(p)$ by the long successor and $P_6(q)$ by return. Apply the sixth test for $x,g,g$ by contraposition, using $p=x*(g*g)$, to obtain
$$
\neg P_6(v*v).
$$
For $u,x,g$ the distributed term is $(u*x)*(u*g)=q$ because $u(r)=s$ makes $u*x$ terminal. Contracting now gives
$$
P_6(u*v).
$$
Thus $u\ne v$. This argument uses only two generator contractions at offset 5 and two at offset 6. In particular no 27-name extension keeping all 26 level-five masks can have a return and pass the two offsets. The argument does not show that a second extra name suffices.

At level five the two new names are tags 25 and 17, and the common right argument is 17. This identifies the next obstruction without searching over selectors.
