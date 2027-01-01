> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-successor-contexts, commit 4bffeea187e7, path jobs/2026-12-31-dd-successor-contexts/First-tests.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# The first four successor comparisons and the obstruction at five

Use the notation of the [recognition theorem](README.md). We compare the critical points after repeated appends of the single generator. No compatibility of answer choices is assumed in Sections 1–3, even when two occurrences have the same pair of masks.

## 1. Normalization

Take at least two surviving passes. Generate from $h$ using selected DD answers, restrict to the set of their first moves together with the marker and renumber in increasing order. This preserves the squares, critical points and passes, since every $a$ sends $d(b)$ to $d(a*b)$. We may assume
$$
h(0)=1,\qquad h(1)=2.
$$

For completeness, before restriction put $p=h(0), q=h(p)$. Every generated mask $a$ sends $0,p$ into $\{0,p\}\cup[q,s]$. Indeed for a new answer $c$ to $a,b$, if $a(0)\ge q$ the required inputs are fixed. If $a(0)=p$, zero is fixed and $c(p)=a(b(0))$. If $a(0)=0$, then $c(0)=a(b(0))$. When $a(p)=p$ also $c(p)=a(b(p))$. Otherwise $a(p)\ge q$, and either $b$ fixes zero so $c$ fixes $p$, or $c(0)\ge q$. The critical-point recursion now excludes every other first move below $q$. This is the earlier [normalization argument](../laver-reversal-attempts/dd-successor.md) in the form used here.

Close under cuts and products when needed. This does not change the two numerical values of $h$. Composition is written by juxtaposition below. The notation $a*b$ means one chosen answer, projected to a mask.

## 2. Scalar formulas

For a mask $a$ let $f_i(a)$ be the first move after $i$ successor steps $a\mapsto a*h$. At least through $i=5$ this depends only on $a$. Write $a_j=a(j)$ and include the marker as an ordinary value in the formulas.

| $i$ | $f_i(a)$ |
|---|---|
| 0 | $d(a)$ |
| 1 | $a_0$ |
| 2 | $a_1$ if $a_0=0$, otherwise 0 |
| 3 | 0 if $a_0=0$, $a_1$ if $a_0=1$, otherwise 1 |
| 4 | 0 if $a_0>0$, otherwise $a_2$ if $a_1=1$, and 1 if $a_1>1$ |
| 5 | 0 if $a_0=0$, 1 if $a_0=1$, $a_1$ if $a_0=2$, and 2 if $a_0>2$ |

To check each line apply the preceding one to $b=a*h$. We have $d(b)=a_0$, $b(a_0)=a_1$ and $b(a_1)=a_2$. Thus, for example, when $a_0=1$, $b_0=0$ and $b_1=a_1>1$. When $a_0>1$ it fixes 0 and 1 and $b_2$ is $a_1$ or 2 according as $a_0=2$ or $a_0>2$. These identities also explain why disagreements inside a gap remain invisible for several steps.

## 3. Application to a rewrite

Let $L=x*(y*z)$, $D=(x*y)*(x*z)$ and $p=xy$ (composition). Both results satisfy
$$
Lp=Dp=pz,\qquad d(L)=d(D)=p(d(z)).
$$
For $D$ use $(x*y)x=xy$ twice. In particular $L,D$ agree on the whole range of $p$. They also agree below their common first move.

**Lemma.** For $0\le i\le4$, $f_i(L)=f_i(D)$.

Write $a=L$ or $D$. The value $a_0$ is common: if zero is moved it is in the range of $p$ by the first-move law. For $f_2$ one needs $a_1$ only if $a_0=0$ and $a_1$ is then either fixed or the input 1 is the first move. For $f_3$ the only new case is $a_0=1$. Then $p(0)=0$, $z(0)>0$ and $p(z(0))=1$, so 1 is again in the range. For $f_4$ one needs $a_2$ only if 0 and 1 are fixed. Then 2 is fixed or is the first move.

**Exact fifth test.** For failure of $P_5(D)\Rightarrow P_5(L)$ it is necessary and sufficient that
$$
L(0)=D(0)=2,\quad L(1)<s,\quad D(1)=s.
\tag{5}
$$
In this case $p(0)=0,\ p(1)=2,\ z(0)=1$. Indeed $p(z(0))=2$, and if $p(1)=1$ the two outputs at 1 have to agree. Thus 1 is a gap in the range of $p$. Also $L(2)=D(2)=p(z(1))=s$.

For a single triple one can always avoid (5). If $x(1)=2$, $y(1)=1$, then $L$ may be shortened to $(2)$ since its anchor at 2 is already invisible. If $x(1)=1$, then $x(2)=2,\ y(1)=2$. Put $X=x*y$, $Y=x*z$. We have $X(0)=0,X(1)=2,Y(0)=1$. The answer $D$ uses no anchor at 1, so $L$ itself can replace $D$ since it agrees at 0 and is already saturated at 2. These are local repairs. One occurrence may participate in many different comparisons.

## 4. A simultaneous repair covering the generator

**Limitation.** This repairs a local test only. [The split theorem](Split.md) shows that no such choice by masks alone can also give a return.

Suppose at least three passes survive. Choose the following selector on the board closed under cuts and products. If
$$
a(0)=0,\quad a(1)=2,\quad b(0)=1,\quad a(b(1))=s,
$$
choose $a*b$ to be the two-entry list $(2,t)$ with $2<t<s$. Use a fixed such list in the board. In the other cases take arbitrary answers, using the right operand for identity on the left. Existence of this list follows by taking $r=h*h$ and $c=r*h$. Then $r(0)=0,r(1)=2,r(2)=h(2)$ and $c(0)=2,c(2)=h(2)<s$, so the first two entries of $c$ work. Truncating is available using a cut. The special answer is legal since it gives the prescribed output at 0 and is saturated at the next anchor 2.

With this rule every answer to $a,b$ with $a(0)=0,a(1)=2,b(0)=1$ has a visible second entry. In the nonspecial case even its output at 2 is visible.

**Claim.** This one selector satisfies the fifth implication simultaneously for all $x,y$ when $z=g$, and more generally for $z(0)=1,z(1)=2$. It also works whenever $z(0)\ne1$.

In (5) we have $p(1)=2$. If $x(1)=1$ then $X(1)=2$ and $Y(0)=1$ as above. Hence $D(1)$ is visible by the selector. In the other case $x(1)=2,y(1)=1$. Here $Y(1)$ is visible and $X$ fixes 1. Thus $D(1)=X(Y(1))$. As $d(X)=x(d(y))\ge x(2)$, it suffices that $Y(1)<x(2)$. For the specified $z$ this follows from $Y(2)=x(z(1))=x(2)$, strictness and visibility of $Y(1)$.

For general $z$ the same proof works under the extra choice condition
$$
a(0)=0,\ a(1)=2,\ b(0)=1\quad\Longrightarrow\quad (a*b)(1)<a(2).
\tag{G}
$$
For $a(2)<s$ there is room for a point strictly between 2 and $a(2)$, by answering $a,h$. This does not show that an answer to $a,b$ on the board can use such a point while respecting its other prescriptions. I did not prove (G) for arbitrary boards. A direct check on the classical mask families through level 10 is reported in [Checks.md](Checks.md).

## 5. A further simultaneous repair by factoring a prefix

We can force (G) on more pairs. Close under composition and cuts as in [the trimming note](../laver-reversal-attempts/dd-trimming.md). Keep the requirement of a visible second entry from Section 4. Among legal answers to each eligible pair enforce (G) whenever possible. This does not change the claims of Section 4.

Suppose $a(0)=0,a(1)=2,b(0)=1$. If $a(2)=s$, mere visibility suffices. Otherwise take $T=a*h$, so $T(0)=2$ and $T(1)<T(2)=a(2)$. In case $a(b(1))=s$, just use the prefix $(2,T(1))$.

For the remaining cases, suppose $b=Fh$ with $F$ fixing 0 and 1. Take a DD answer $U$ to $a,F$. The composition $UT$ is an answer to $a,b$ since
$
UTa=Uah=aFh=ab,\qquad d(U)\ge a(2),\qquad d(T)=0.
$
It also gives $(UT)(1)=T(1)<a(2)$. This uses an answer to $a,F$ as an auxiliary construction only.

In fact for **every generated** $b$ with $b(0)=1$, some such $F$ satisfies $b(1)=F(2)$. For $h$ take the identity. If $b=x*y$, then $d(b)=0$ forces $x(0)=0$ and $d(y)=0$. Now $1=b(0)=x(y(0))$ gives $x(1)=y(0)=1$, and $b(1)=x(y(1))$, giving the assertion by composition. Generated here means obtained by any finite sequence of chosen DD answers from $h$.

So if $a(b(2))=s$ we can enforce (G) even without a factorization of the whole mask. In the case still outstanding, $a(b(1))<s$. Use the preceding $F$ and keep just the first three entries of $UT$. The resulting mask answers $a,b$ because the forced outputs at inputs 0 and 2 match $a(b(0))$ and $a(b(1))$, and all later anchors must be invisible. Its entry at 1 is still $T(1)$.

Consequently any remaining failed contraction for the improved selector on generated triples must have $x(1)=2$, $y(1)=1$, $z(0)=1$, $z(1)>2$, and $x(z(2))<s$. Also $z$ cannot be $Fh$ for any $F$ in the enlarged board fixing 0 and 1. Indeed all the other cases have already been settled, or have (G) for $x,z$, the unique place where the proof requires it. There is no proof here for longer unfactored prefixes.

## 6. Sharpness for arbitrary choices

Use the 26 classical masks at level 5 with starter $01101$. Answer by the legal mask of least binary integer, taking the leftmost bit to have weight one. All 26 masks are generated. For
$$
x=g*(g*(g*g)),\qquad y=g*g,\qquad z=g
$$
the two initial colors agree, and the first four successor comparisons agree, yet the fifth color of $L$ is 3 and that of $D$ is 5, the marker. This is the polarity needed to refute automatic contraction. The repaired selector removes this failure for all generator triples. The same classical board with classical names supports all offsets. This example rules out a universal inference for arbitrary selected answers. It does not show that a complete board with different choices fails the unbounded statement.
