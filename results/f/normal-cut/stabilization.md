> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normal-cut/stabilization.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Does the fixed measure extend an almost huge tower?

Use [Measures §1](measures.md) and write $j=j_\pi:V\to N$, $d=j(b)$, $L=\mathcal P_a(b)$. In $N$ we have a covering subclass of lifts with open parts
$$
       h:V_a\to (V_d)^N,\qquad h(r)=a,\quad h(\gamma)=b,
                 \qquad h(U_\gamma)=M .
$$
The fixed normal fine $a$-complete measure $M$ on $L$ is a full measure in $V$ as well. Its existence and this note do not require failure of reflection. The shorter tower associated to one such $h$ is
$$
       U_\rho=\{A\subseteq\mathcal P_r(\rho):h\,''\rho\in h(A)\}
                    \qquad(r\le\rho<a).
$$
All of these lower measures lie in $V_a$. The critical point $r$, the marker $\gamma$ and the lower tower can vary with $h$.

There is an exact test for whether the bounded projections of this **particular** $M$ witness almost hugeness of $a$ to $b$. Each lower tower already satisfies the test at $a$. The question is whether one can make the required part of the calculation finish before $\gamma$. The separate hypothesis $\Phi(a,b)$ supplies an almost huge embedding with that target by [factorization][O]. The issue here is compatibility with a specified normal measure on small subsets. Even a positive answer here would not give closure under $b$-sequences for the almost huge embedding.

## 1. The bounded projections and the test

For a normal fine $\kappa$-complete measure $U$ on $\mathcal P_\kappa(\lambda)$, a support $\kappa\le\rho\le\lambda$ and $f:\mathcal P_\kappa(\rho)\to\kappa$, use the ordinal
$$
                 v(U,\rho,f)=[x\mapsto f(x\cap\rho)]_U .
$$
For $\rho<\lambda$ say the block at $\rho$ is bounded at $\lambda$ if
$$
          \forall f:\mathcal P_\kappa(\rho)\to\kappa\qquad
                        v(U,\rho,f)<\lambda .
$$
This is an elementary test on sets. It means
$$
             \{x:f(x\cap\rho)<\operatorname{otp}(x)\}\in U
                                  \qquad\text{for every such }f,     \tag{1}
$$
since $[x\mapsto\operatorname{otp}(x)]_U=\lambda$ by normality and fineness. In applying it to $M$, $N$ and $V$ agree, by $b$-sequence closure.

Let $m:V\to P=\operatorname{Ult}(V,M)$ and form the hull
$$
           \mathcal H=\{m(f)(m\,''\theta):a\le\theta<b,\
                                       f:\mathcal P_a(\theta)\to V\}.
$$
Collapse it with inverse $k:Q\to P$, writing $J:V\to Q$ with $kJ=m$. This is the limit embedding of the bounded projections of $M$. Indeed the embeddings of the component ultrapowers into $P$ are given by the displayed evaluations. Their images increase by taking intersections with $m(\theta)$, so the union is elementary and the limit is well-founded. These statements can also be made using the direct system of component ultrapowers.

**Proposition.** $J(a)=b$ if and only if every block at $\theta<b$ is bounded at $b$ in $M$. In that case $J$ witnesses almost hugeness. If this holds, it also holds for every full normal fine measure with the same bounded projections.

**Proof.** $\mathcal H$ contains every ordinal $\xi<b$, computed as $\operatorname{otp}(m\,''\theta\cap m(\xi))$ for $\theta>\xi$. It is closed under sequences of length $\xi<b$. Given such a list of representatives, take a common support $\theta<b$ larger than $\xi$ by regularity of $b$, moving all representatives to this support. Apply $m$ to the sequence of representing functions, read the indices along $m\,''\xi$ in order and evaluate at $m\,''\theta$. This constructs the desired sequence inside the hull. The closure transfers to $Q$ since the collapse fixes all ordinals below $b$. In particular $J$ has critical point $a$. Now $J(a)$ is the order type of $\mathcal H\cap m(a)$. The members of this intersection are exactly the $v(M,\theta,f)$ for the indicated $a$-valued functions, by changing a representative on a null set. The order type equals $b$ precisely if there are no members at or above $b$. The final assertion follows since the direct system uses only the bounded projections. $\square$

## 2. The lower computation always finishes

For any one $h$ as above and each fixed $\rho<a$ with $\rho\ge r$, there is $\beta$ with $\rho<\beta<a$ such that the block at $\rho$ is bounded in $U_\beta$ at $\beta$. In fact the same holds at every later $\beta<a$.

For each $f:\mathcal P_r(\rho)\to r$, put
$$
                          \epsilon_f=h(f)(h\,''\rho)<a .
$$
We have the exact identity
$$
       v(U_\beta,\rho,f)<\beta \quad\Longleftrightarrow\quad
                                  \epsilon_f<\beta                 \tag{2}
$$
for every $\rho<\beta<a$. Test (1) at $h\,''\beta$, using $h\,''\beta\cap h(\rho)=h\,''\rho$ and $\operatorname{otp}(h\,''\beta)=\beta$. There are fewer than $a$ functions in the block, so a single $\beta<a$ works by inaccessibility of $a$. Thus the lower tower gives an almost huge embedding to $a$ by the same direct limit argument with support factors into the cofinal factor of $h$ in $N$. Alternatively apply the argument in $N$ throughout, which is enough for the transfers below.

By elementarity, the block at $h(\rho)$ in $h(U_\beta)$ is bounded at $h(\beta)$ for all the indicated sufficiently late $\beta$. In particular in $N$, throughout the moved tower up to $\chi=\sup h\,''a$ **every** support $\theta<\chi$ eventually has its entire block bounded, since $\theta$ is below some $h(\rho)$ and smaller supports can be pulled up. Once a value is below the length of a normal projection it stays fixed by all further normal projections, as the order-type representatives below that length are unchanged. This assertion does not identify a regular closure height below $\chi$. The ordinal $\chi$ itself has cofinality $a$ in $N$.

## 3. The marker criterion

For each lift in the fixed-output subclass put
$$
        B_h(\rho)=\sup\{h(f)(h\,''\rho)+1:f:\mathcal P_r(\rho)\to r\}
               \qquad(r\le\rho<a).
$$
This function takes values below $a$ by §2. We have the following equivalent conditions.

1. The tower of bounded projections of $M$ witnesses almost hugeness from $a$ to $b$.
2. For some lift in the subclass, $B_h(\rho)<\gamma$ for cofinally many $\rho<\gamma$.
3. For every lift in the subclass, $B_h(\rho)<\gamma$ for every $r\le\rho<\gamma$.
4. For cofinally many $\theta<b$ there is a lift in the subclass with $h(\rho)=\theta$ and $B_h(\rho)<\gamma$.

Indeed $B_h(\rho)<\gamma$ means exactly that the block at $\rho$ is bounded at $\gamma$ in $U_\gamma$, by (2) and the fact that the block has cardinality less than the inaccessible $\gamma$. The assertion that all blocks are bounded transfers in both directions by $h$, since $h(U_\gamma)=M$ and (1) is a set test. The checks in $V_a$ and $(V_d)^N$ are correct by the rank bounds. It suffices to check cofinally many supports at either end, by pulling functions up to larger supports. Finally any $\theta<b$ can be hit by a lift in this subclass by [Measures §1](measures.md). This proves the equivalences.

**If the criterion fails**, one fixed $a\le\theta<b$ and $f:\mathcal P_a(\theta)\to a$ work against **every** lift of the subclass hitting $(\theta,f)$. Namely
$$
            f(h\,''\rho)\ge\gamma,\qquad h(\rho)=\theta .
$$
To see this, choose $f$ failing (1) for $M$. Pull (1) back along $h$ with the preimage of $f$ and use (2). Equivalently, the least ordinal above the initial segment $b$ or equal to $b$ in the hull intersection of §1 has a bounded representative giving such an $f$. The same failure inequality holds for $M$-almost every seed $s=h\,''\gamma$, with $s\cap\theta=h\,''\rho$ and $\operatorname{otp}(s)=\gamma$.

## 4. Why hitting the function is insufficient

There is a precise reason to be cautious about treating $B_h$ as an old closure operation. For every $\rho<\gamma$ the values used in $B_h(\rho)$ are **exactly**
$$
 \{F(s\cap h(\rho)): F=h(f),\ f:\mathcal P_r(\rho)\to r\},
                    \qquad s=h\,''\gamma .
$$
The argument $s\cap h(\rho)$ is the pointwise image $h\,''\rho$. Already at $\rho=r$ it equals $r$, which is omitted by the range of $h$. Closure of the range under functions it contains does not apply to this argument. Also, $B_h$ depends on the map even though $M$ has been fixed. Taking closure points of one function on $a$ does not by itself put the marker of any lift among those points.

For an arbitrary fixed output from the diagonal argument the marker criterion is unresolved. The particular choice from [Coherence §4](coherence.md) **does** satisfy it. There the tower comes from a measure on points of order type $a$ that handles every selector in the lifted upper model. This extra property supplies the missing bound.


## 5. Unconditional extensions at higher regular targets

The preceding caveat concerns the prescribed marker. Above it we have a positive result.

**Theorem.** In $N$ there are cofinally many inaccessible $\lambda<d$ for which a normal fine $a$-complete ultrafilter $D$ on $\mathcal P_a(\lambda)$ satisfies both conditions below.

* Its projection to $b$ is the fixed $M$.
* The projections of $D$ strictly below $\lambda$ give an almost huge embedding with critical point $a$ and first image $\lambda$.

For the proof, in $N$ take any $\tau\in[b,d)$ and use the fixed-output subclass to choose $h$ hitting $\tau$ as well as $b$. The closure points $\beta<a$ of $B_h$ contain a club in $a$. Choose an inaccessible such $\beta$ above $\gamma$ and the preimage of $\tau$, using measurability of $a$. Equations (1) and (2) show that $U_\beta$ has every block bounded at $\beta$. Projecting to $\gamma$ gives $U_\gamma$. Apply $h$ to these two set assertions, with $\lambda=h(\beta)>\tau$ and $D=h(U_\beta)$. Correctness below $d$ and §1 prove the theorem. For any one $h$ the successful $\lambda$ obtained in this way are already cofinal below $\chi$.

In particular the *same* $M$ is compatible with almost huge towers passing through $b$ and ending higher. For each of those towers the direct limit below $b$ is the one in §1. For the choice in [Coherence §4](coherence.md) this limit already takes $a$ to $b$. For a general fixed output this remains open.

These assertions about targets above $b$ were internal to $N$. By Łoś, for $\pi$-almost every $i$ the individual measures $M_i$ representing $M$ on $\mathcal P_a(i)$ have such extensions cofinally below $b$ in $V$. There is also an ambient variant at a prescribed inaccessible $\lambda_0>a$ assuming $P_*(a,c)$ for unboundedly many $c$. For each such $c>\lambda_0$, perform the fixed-output argument of [Measures §1](measures.md) directly at $c$ in place of $d$, with marker $\lambda_0$ in place of $b$. That argument uses only the covering hypotheses, inaccessibility and the size bound on possible outputs. It gives a full normal fine measure $M^0$ on $\mathcal P_a(\lambda_0)$ with a covering subclass. The proof above yields simultaneous extensions at cofinally many inaccessible targets below $c$. There are only set many possible $M^0$, so one and the same $M^0$ works for unboundedly many $c$ and has extensions at arbitrarily high targets in $V$. This last argument does not identify $M^0$ with the particular measure supplied by a prescribed $\pi$.

[O]: ../rank-and-extensions/factor.md
