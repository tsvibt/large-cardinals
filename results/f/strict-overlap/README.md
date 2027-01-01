> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-strict-overlap/README.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Thinning out the overlap from the block construction

28 December 2026 · Paper proof over PA · [Walk criterion](../compatible-rows/README.md) · [Block construction](../stretched-probes/README.md) · [Local checks](overlaps.py)

## Result

The obstruction in the block construction can be removed after thinning, even if the input table contains many copies of it. This concerns the **pattern of rows** used there. Other failures of the two-step test may survive.

For every requested size $n$, from a sufficiently large $W_1$ array we can choose $n$ of its marks, use other old marks as the new probes and choose new rows in the **same table**, with the following properties.

* The new array passes $W_1$.
* In a two-step failure at $c$ write the two letters as
$$
              G:a\to b\to f,\qquad H:u\to v\to w .
$$
  Then necessarily
$$
               \boxed{v<b<w,\quad b<c\le f,\quad f=c\text{ or }w=c.}       \tag{1}
$$
  In particular $w=b$ is excluded. This equality was essential to the two-step obstruction in the previous note.
* When $f=c$ and $w=b$, **all legal continuations** of these two steps pass at $c$, with no depth limit. This includes the three-step obstruction in the previous note. More generally the same conclusion holds under the inequality in §4.

For families that resist thinning there is a further reduction in §§5–6. Either an old two-step reading strictly exceeds every old first image and probe below its endpoint, or a fixed multiplication and evaluation can distinguish arbitrarily many different restrictions of rows, all at a single lower cut. I do not prove $W_1\Rightarrow W_2$.

## 1. Definitions and a correction

Take a nonempty finite algebra with
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$
Require $x\preceq y$ iff $L_x^3(y)=e$ to be a total preorder, where $L_x(y)=x*y$. Write $\delta$ for quotient level, $\infty=\delta e$, and $x(\delta y)=\delta(x*y)$. Ordinary means below infinity. A row $G:a\to b\to f$ has start $\delta G=a$, middle $G(a)=b$ and endpoint $G(b)=f$. Actions fix below their start, are extensive, and are strictly increasing until saturation. They satisfy
$$
                    (x*y)(x(i))=x(y(i)).
$$

A root $P_j$ starts at $j$ and has $P_j*P_j=e$. It acts on levels by keeping inputs below $j$ and killing the rest. Write $R_j=L_{P_j}$. This is an idempotent endomorphism. When $\delta y<j$, the action of $R_j y$ is that of $y$ with outputs at or above $j$ killed. When $\delta y\ge j$ the label becomes $e$. We use the root identities proved in [the walk note §3](../compatible-rows/README.md) for any root $r$:
$$
     r*y=y\ne e\quad\Longrightarrow\quad
     y*r=e,\qquad r*(y*z)=y*z,\qquad y*(r*z)=y*z .                 \tag{2}
$$
Roots at every level exist. No uniqueness on labels is used.

In $W_l$ take arbitrarily many pairs $m_i<s_i<m_{i+1}$, with $s_i$ also present after the last mark. All points are ordinary. The $m_i$ are the marks. Both members of each pair are probes. Write $s(f)$ for the probe after $f$. Choose one row $G$ for each increasing marked triple, fixed by the cut at $s(f)$ where $f$ is its endpoint. At each marked endpoint $c$ start at $P_c$ and allow the step
$$
        U\longmapsto U*G\quad\text{if }U(b)<\infty,\quad U(s(f))=\infty .
$$
Read $U(p)$ for every probe $p$ whenever $U(p)<c$. Each row $X$ ending at $c$ must send every reading through depth $l$ below $s(c)$. In $W_*$ allow all finite lengths in the chosen table. The walk note proves $W_*\leftrightarrow F$ for the universal closures. In $W_1$ it is equivalent to test all probes and all first images of probes by selected rows whenever they are below $c$.

**Correction to the earlier shortcut.** The exact tests for two steps are
$$
            b<c\le f,\qquad G(v)<c\le G(s(w)).                    \tag{3}
$$
When $f=c$ the second test is equivalent to $v<b\le w$. If $f>c$ the cut of $G$ can saturate before $b$. For example row 3 in the classical table of size 128 has trajectory $0\to2\to4$ yet sends 1 to 3. For arbitrary $f\ge c$, (3) always gives $v<b$. The disjunction $f=c$ or $w=c$ must be established by thinning before deducing $w\ge b$ in general. I corrected the shortcut in the walk note. In the block construction the required earlier input is known explicitly to map below the cut, which suffices for its second step.

## 2. Testing on marks alone

Here is a way to remove auxiliary probes from the existence question at **every** depth. On a list of marks choose one row per triple, with no clipping requirement. Form values $V(p)$ for each mark $p$, where $V$ ranges over the left-associated products of at most $l$ chosen labels, with repetitions. The empty product acts as the identity. Require that for each row $X$ ending at $c$,
$$
                   V(p)<c\quad\Longrightarrow\quad X(V(p))<d
                 \qquad\text{for all later marks }d.              \tag{4}
$$
Call this $A_l$, allowing also $l=*$. Then
$$
                 A_l(2n)\Rightarrow W_l(n)\Rightarrow A_l(n).
$$
In particular one may use a pure word formulation, with no walk conditions, to study what happens on subsequences.

**Proof.** For the left arrow keep alternate marks and use the following marks as probes. Clip each row $g$ at the new probe assigned to its endpoint. In a legal step the current state $U$ kills that probe, so $U*(R_s g)=U*g$ by distributivity. Each noninitial state is ordinary and fixed by $P_c$. Thus by (2) the state is the cut at $c$ of the product of the original letters. Its ordinary readings below $c$ agree with the original readings. The required test survives clipping by (4).

For the right arrow one may even use all original probes as inputs. Among all raw words of at most $l$ letters and all probes giving the largest reading below $c$, choose a shortest word. At $l=*$ use finiteness of the levels and least length. Evaluate successive prefixes in the image of $R_c$, using the cut generators. A prefix equal to $e$ can be erased. A proper nonempty root prefix can be erased without changing the final level by (2), as in the walk note. A final root gives only a probe itself or infinity. Thus for a nonempty shortest word all nonempty prefixes are ordinary nonroots. Starting at $P_c$, one can use the original letters because of (2).

For any next letter $G$, nonrootness gives $U(b)<\infty$. If $U(s(f))<\infty$ then $U*P_{s(f)}$ is a root fixing $U*G$ by distributivity. It fixes the rest of the ordinary run by (2). In particular the final reading, obtained by applying the last state to a probe root, lies strictly below $U(s(f))$, a reading already available at a shorter prefix. This contradicts maximality. The word was legal, proving the right arrow by monotonicity. The empty word causes no difficulty.

## 3. Moving every endpoint

Take a large input $W_1$ array. Use fixed-arity finite Ramsey on the old **marks** to make the following comparison uniform for old selected rows $y$:
$$
              \alpha<i<\beta<j<\gamma,\qquad
              y:\alpha\to\beta\to\gamma,\qquad y(i)\ \text{versus}\ j .
$$
Equality is excluded on a large homogeneous set by varying $j$. In the low case $y(i)$ is below all homogeneous marks between $\beta$ and $\gamma$. In the high case it is above all of them.

Group homogeneous marks into successive blocks of four, using the following order within each:
$$
                         r_c<t_c<c<s_c .
$$
Use $c$ as a new mark, $s_c$ as its new following probe, and use $r_c,t_c$ only in the proof and construction. Use capitals for new rows and lower case for the old ones from which they are made. For every marked $a<b<f$ take
$$
 g:a\to b\to t_f,\qquad T_f:t_f\to f\to s_f,\qquad
                  G=R_{s_f}(T_f*g).                              \tag{5}
$$
Use the same $T_f$ throughout the block. The old probes following individual old marks still exist in the input array. In particular the old bound at $t_f$ is strictly below $f$.

Transport gives $G:a\to b\to f$. On all levels $p<b$, $G(p)=g(p)$ because $p$ and $g(p)$ are strictly below $t_f$. For $X$ constructed from $x$ at $c$, we have
$$
               i<t_c,\ x(i)<c\quad\Longrightarrow\quad X(i)<s_c.  \tag{6}
$$
Indeed $(T_c*x)(i)=T_c(x(i))<T_c(c)=s_c$.

**Preservation of one step.** A new probe below $c$ is an old mark below $t_c$, so (6) applies. Suppose $G(p)<c$ for a new probe $p$. When $f<c$ the output is below $s_f<t_c$, a sufficient bound by monotonicity. Otherwise $p<b$, and $G(p)=g(p)$. If $f=c$ this is below $t_c$. If $f>c$ and the output is moved, necessarily $b<c$. For $p=a$ the output is $b$. For $a<p<b$ the low case gives $g(p)<r_c$ while the high case would give $g(p)>c$. A fixed output is a probe. Consequently each input still needing a test is an old first image below $t_c$. Apply the old one-step bound at $t_c$ and (6). This proves $W_1$ for the new array.

**Avoiding an unnamed endpoint.** Thin whole blocks once more. Color each order and equality pattern of the six letter indices and the input probe index by comparison of $(G*H)(p)$ with a further mark whose index is distinct from all of them. Include the choice of either member of the probe pair. Homogenize and keep alternate blocks starting with the second. In a legal two-step failure at $c$, starts and middles are below $c$ by (3), and the input must be below $c$ by extensivity. If neither letter ends at $c$, then $c$ is the unnamed mark in this coloring. Replace it by the spare homogeneous mark immediately before it. The comparison remains strictly below that mark. The zero-step test at $c$ in the larger array bounds the result, a contradiction. Thus $f=c$ or $w=c$.

All subsequent thinnings retain the assigned probes and row labels. In particular they preserve the one-step tests and the exclusion just proved.

## 4. A cut after the second multiplication

Let $U=R_c G$ after the first step and let $H=R_{s_w}(T_w*h)$ be a legal second letter. Distributivity and the second condition of the step give
$$
                        U*H=(U*T_w)*(U*h).                         \tag{7}
$$
This identity is the reason for using (5).

**Matched middle and endpoint.** Suppose $w=b$ and $K=G(t_b)<c$. Then $U*T_b$ is a root at $K$. Its square is $e$ since $U(b)=\infty$. The resulting state $U*H$ is fixed by this root by idempotence. By (2) the root fixes every further state on a legal continuation. Each ordinary reading therefore lies below $K$.

Every test row $X$ ending at $c$ accepts $K$. In fact $K=g(t_b)$, since $t_b<b$. When $f=c$ this is below $t_c$. When $f>c$, the comparison from §3 applied at $t_b$ gives $K<r_c$ if the value is moved and the low case applies, while the high case cannot give a value below $c$. Here $a<t_b<b$ since they are in distinct blocks. In either event this is an old first image below $t_c$ so (6) applies. Thus no failure is possible, at any subsequent depth, on this prefix.

For $f=c$ the inequality $K<c$ is automatic. At depth two the unnamed-endpoint argument rules out the remaining matched case $f>c$ because $w=b<c$. Combining this with (3) and §3 proves (1). The matched pattern in the block construction cannot force a two-step failure on this new array. The unbounded continuation claim uses $K<c$.

**Strict overlap.** In the remaining case $v<b<w$ we have $t_w>b$, so $U(t_w)=\infty$ and (7) simplifies to $U*H=U*h$. There is an exact test in terms of the old rows. Put
$$
                 Y=(g*h)(p),\qquad
                 L=\begin{cases}t_c& f=c,\\ c& f>c.\end{cases}
$$
For legal steps,
$$
                    (U*H)(p)=
          \begin{cases}Y&Y<L,\\ \infty&Y\ge L.\end{cases}          \tag{8}
$$
For $f>c$, $R_c T_f=e$ and $U=R_c g$. By (2), $U*h=R_c(g*h)$. For $f=c$, $P_c*T_c$ is a root $r$ at $t_c$. Hence $U=r*(R_c g)=r*g$, since $r*P_c=e$. Again (2) gives $U*h=r*(g*h)$. The start $g(u)$ is below $L$ in both cases by legality, $u<v<b$ and $G(v)=g(v)<c$. This last check matters. Clipping a label whose start is killed gives the identity label.

## 5. What a remaining failure must supply

Keep (1), and suppose the test fails for $X$ ending at $c$. Equation (8) and the zero-step bound give $Y<c$ and
$$
                            r_c<Y .                               \tag{9}
$$
Indeed $X(r_c)<s_c$ by (6). The following cases give different information.

**I. The first letter ends at the tested mark, $f=c$.** Here $Y<t_c$. Since $X(Y)$ fails, (6) implies $x(Y)\ge c$. Thus $Y$ is strictly larger than **every** old probe and first image of an old probe below $t_c$. Otherwise the bound at $t_c$ for $x$ would apply. The old rows themselves give a legal strict two-step failure at $t_c$. The middle and last marks of $g$ are $b,t_c$, the second middle $v$ is below $b$, and the endpoint $t_w$ of $h$ is strictly above $b$. The input $p$ is an old mark.

**II. Only the second letter ends at the tested mark, $f>c=w$.** We have
$$
                         r_c<(g*h)(p)<c,\qquad h:u\to v\to t_c .
                                                                    \tag{10}
$$
There is a structural restriction on long repetitions of (10). Fix $g,p,u,v,b$ and vary the block $c$ between the earlier data and $f$. Write $h_c$ for the corresponding old row. For distinct blocks the output intervals in (10) are disjoint. Fix any root $P_b$ at $b$. Although $g$ need not kill $b$, it sends $b$ to $t_f$. The **single** label $D=R_{t_f}g$ kills $b$ and
$$
             \bigl(D*(P_b*h_c)\bigr)(p)
                     =(D*h_c)(p)=(g*h_c)(p).
$$
The first equality uses $D*P_b=e$. The second uses (2) and (10), since $c<t_f$ and the start survives. Thus all the labels $P_b*h_c$ are different. Even after cutting at the same earlier $b$, one fixed multiplication followed by one fixed evaluation recovers the order of the later blocks. Distinctness here is on labels, with no presumption that their level maps alone determine them.

**Uniform version.** For any $n,m$, sufficiently many input pairs yield one of the following.

1. A $W_2(n)$ witness on a subset of the marks with new probes in the same table.
2. A repetition of case I on $m$ ordered blocks, for one fixed relative order and equality pattern of the indices of the test.
3. At least $m$ distinguishable restrictions as in case II, with the same $D,p,u,v,b$.

To see this, color each possible pattern of the two letters, the probe, the test row and the tested endpoint by whether it is a failure, and homogenize successively. The choice of mark or auxiliary probe and the equalities of indices are part of each pattern. At most ten block indices are involved. If there is a failure the same pattern works on every tuple with that order type. In II all named indices besides $c,f$ are below $c$ and $f>c$. Thus one can hold the other indices fixed while varying $c$ on $m$ blocks. Leave enough points for that choice and for $n$ and $m$. With no failure take $n$ blocks. All uses of Ramsey here have fixed arity and are available in PA.

In particular, to obtain $W_2$ it suffices to have arbitrarily large $W_1$ arrays **without the old strict two-step failures of I** and with a uniform finite bound on the number of different restrictions $P_b*h$ as the endpoint of $h:u\to v\to t$ varies above a fixed $b>v$. Even a bound on the number of the distinguishable outputs in (10) suffices. These additional hypotheses have not been derived from $W_1$.

## 6. The relative positions of the starts

The uniform low/high comparison narrows the remaining patterns further. For a two-step failure in (1), the possibilities are

| Comparison in §3 | Necessary order |
|---|---|
| Low | $u<v=a\le p<b$ |
| High | $u<a\le v$ and $a\le p<b$, or $u=a<v$ and $b<p<c$ with $f=c$ |

**Proof.** Write $R=g*h$. A failure requires
$$
                       g(u)<p<g(v).                               \tag{11}
$$
Indeed $R$ fixes lower inputs, sends the first endpoint to $g(v)$, and sends $g(v)$ to $g(t_w)\ge c$. At $p=g(u)$ the output is a controlled first image. For $f=c$, $g(v)<t_c$ and (6) applies. For $f>c$, legality gives $g(v)<c$ and the low/high comparison or fixation places $g(v)$ below $t_c$ as well.

In the low case, $v<a$ gives $p<v$ and $R(p)=g(h(p))$. The same formula works for $v=a$ and $p<a$. In both cases $h(p)$ lies below an old spare mark $j$ between $v$ and $b$, which can be taken after $v$ in its block. Then $g(j)$ is a controlled first image below $t_c$. If $v>a$ then $g(v)<s_b$, so $p\le b$ because $s_b$ is the first probe after $b$. But
$$
                     R(b)=g(h(a))
$$
and $h(a)$ is again below such a $j$ by fixation or the low comparison. This proves the first line.

In the high case $u>a$ would put $g(u)$ above every available probe below $c$, violating (11). If $u=a$ then $p>b$, and $f>c$ would give $g(v)>c$, contrary to legality. Suppose $u<a$. If $p<a$ then $p>u$ and $R(p)=g(h(p))$. Here $h(p)>b$, either by the high comparison for $p<v$ or by $h(v)=t_w>b$ for $p\ge v$. This is impossible. Thus $p\ge a$, which rules out $v<a$ by (11). Finally $a>u$ gives $h(a)>b$ by the same comparison, so $R(b)=g(h(a))\ge c$ and $p<b$. This proves the second line. In particular in the high case of II one must have $v=a$, since $v>a$ would violate $g(v)<c$.

## 7. Checks and next target

[overlaps.py](overlaps.py) checks the algebraic identities locally on classical tables of sizes 128 through 1,024. It checks the root bound in the matched case, the removal of the second transfer for strict overlap, and the first transfer followed by sampled right multiplications.

| Size | Matched | Strict | First transfer |
|---:|---:|---:|---:|
| 128 | 709 | 276 | 1,520 |
| 256 | 7,014 | 3,840 | 7,152 |
| 512 | 62,522 | 43,380 | 33,312 |
| 1,024 | 534,660 | 406,704 | 142,560 |

Run with Python 3, assertions enabled. These are local computations. The general thinning results are paper proofs. The computation does not construct complete arbitrarily large arrays or prove the universal implication.

**Next target.** Study the low case $u<v=a\le p<b<w$ first. Here the input is in the gap from the critical point $a$ to its first image $b$, and the second row has middle exactly $a$. Case I would require a product reading there that lies strictly beyond all first images below the old endpoint. Case II requires the same short observation to distinguish many restricted labels. Repeating the matched pair from the previous counterexample alone cannot produce either obstruction.
