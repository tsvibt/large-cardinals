> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-upper-seeds/comparison.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Comparing two upper measures

Use [Profiles](profiles.md). For a pair $a<b$ as there let $H_i:B_a\to B_b$ be coverings, $r_i=\operatorname{crit}(h_i)$, $\sigma_i=\sup h_i\,''a$ and $W_i$ any full fine $a$-complete ultrafilter on $J=[b]^{\operatorname{otp}=a}$ satisfying Profiles (1) for $H_i$. We use the same original families $B_a,B_b$. Each $W_i$ handles all upper selectors definable from the corresponding images and parameters in $V_{\sigma_i}$.

## 1. A comparison only requiring positive decisions on a weakly stationary set

For each first covering fix $\vec C^{\,i}$ at $r_i$ as in Profiles §4. Write $D^i=h_i(\vec C^{\,i})$, $P_i=D^i_{r_i}$, $Z_i=\mathcal P_{r_i}(a)$. For $y\in Z_i$ set
$$
 A^i_y=\{x\in I_i:x\cap r_i\text{ is an ordinal below }r_i,\ 
       \{\operatorname{otp}(x\cap\xi):\xi\in y\}\in C^i_{x\cap r_i}\},
       \qquad I_i=[a]^{\operatorname{otp}=r_i}.
$$
These are one old list. For any two indices put
$$
                 R_{ij}=\{y\in Z_i:H_i(A^i_y)\in W_j\}.
$$

**Theorem.** $R_{ii}=P_i$, a weakly stationary set. If $\sigma_i<\sigma_j$, then
$$
\begin{array}{ll}
 W(a,b)      &\Longrightarrow R_{ij}=Z_i,\\
 \neg W(a,b) &\Longrightarrow R_{ij}\text{ is weakly nonstationary on } Z_i.
\end{array}                                                          \tag{1}
$$
In particular, just one pair in this order with weakly stationary common positives proves $W(r_i,a)$ by higher truth. The base distributions need not be the same.

**Proof.** The diagonal identity is (2) of Profiles applied to the defining family and evaluated at $h_i\,''a$. For the off-diagonal argument put $\delta=t\cap a$ on its ordinal domain. Under $W_j$ the distribution of $\delta$ is $h_j(\nu_{h_j})$. For almost every $\delta$ in this distribution,
$$
                        W(\delta,a)\iff W(r_j,a)\iff W(a,b).
$$
The first equivalence follows by applying $h_j$ to the lower set of $q$ for which $W(q,r_j)$ holds, and testing the resulting set at $r_j$. The second is higher truth. Thus in the positive case $D^i_\delta$ is full almost everywhere, and every fixed $y$ passes the test since $|t\cap\sigma_i|<a$ almost everywhere by fineness at $\sigma_i$.

Assume failure. Since $\sigma_i<\sigma_j$, the image $L$ of $W_j$ by $t\mapsto t\cap\sigma_i$ is a **normal** fine $a$-complete measure on $\mathcal P_a(\sigma_i)$. Indeed take $\alpha<a$ with $h_j(\alpha)>\sigma_i$ and use the normal projection $h_j(U^j_\alpha)$ of Profiles §3, further projected by intersection. All the tests for $R_{ij}$ can be made on $z=t\cap\sigma_i$.

For almost every $z$ in $L$ we have $\delta=z\cap a$ inaccessible, $r_i<\delta<a$, $D^i_\delta$ a counterexample, and $h_i\,''\delta\subseteq z$. For the last assertion, if it failed on a large set, choose a missing index $\xi<\delta$. Then $\xi\in z$, so normality fixes it and fineness gives a contradiction. Therefore
$$
                  e_z(\xi)=\operatorname{otp}(z\cap h_i(\xi))
                              \quad(\xi<\delta)
$$
is strictly increasing with values below $a$. Pull back an excluding test on $e_z\,''\delta$ for $D^i_\delta$ to a test $d_z:[\delta]^{<\omega}\to\delta$. For each finite $u\subseteq a$, $d_z(u)$ is defined and belongs to $z$ almost everywhere. Normality gives a fixed value $d(u)$ modulo $L$.

No $y\in R_{ij}$ is closed under $d$. Otherwise intersect the large set witnessing $H_i(A^i_y)\in W_j$ on the projection with the sets requiring $y\subseteq\delta$ and $d_z(u)=d(u)$ for every finite $u\subseteq y$. This uses fewer than $a$ sets. The moved family test says exactly $e_z\,''y\in D^i_\delta$, since $h_i(y)=h_i\,''y$. This contradicts the exclusion. $\square$

In particular under failure $R_{ij}$ is null for **every** normal fine $r_i$-complete measure on $Z_i$. One may choose the $C^i_q$ so that $P_i$ belongs to all such measures. For this use [the selector criterion][S] at the lower indices with a choice of that kind whenever possible. At $r_i$ after applying $h_i$ such a witness exists by supercompactness of $r_i$ and all tests are correct. The two measures in (1) then differ on almost every coordinate of the old list, in this sense.

## 2. Many comparisons with the lower data held fixed

Assume $\neg W(a,b)$. There is an increasing sequence of heights $\sigma_i$ for $i<b$ whose coverings have the **same** $r$, the same seed ultrafilter $U$ on old subsets of $I$, the same lower tower $\langle U_\alpha:r\le\alpha<a\rangle$, and the same $D=h_i(\vec C)$ for a single choice of $\vec C$ at $r$. In addition the set $R_{ij}$ can be made the very same weakly nonstationary family $R$ for every $i<j$.

**Proof.** Heights are unbounded in $b$ by covering individual ordinals. Choose a strictly increasing sequence of length $b$. Fix the lower choices in advance for each possible critical point. The listed data have fewer than $b$ possibilities by inaccessibility of $b$. In detail, the old algebra has size at most $a$, the lower tower is a sequence of length $a$ of elements of $V_a$, and $D$ can be coded on $V_a$. Thin to length $b$ with constant data by regularity. Choose the measures of Profiles for these coverings.

There are at most $2^a<b$ colors $R_{ij}$ for $i<j$. Measurability of $b$ follows by higher truth from measurability of $a$. For a normal measure on $b$, at each $i$ fix the almost constant color on larger $j$, then fix the chosen color almost everywhere in $i$. Diagonally intersect the sets of good later indices, and intersect with the latter large set. This gives a homogeneous subsequence of length $b$. Apply (1). $\square$

Choose any $y\in P\setminus R$, where $P=D_r$. There is now **one fixed old lower test** $A_y$ with
$$
                H_i(A_y)\in W_i,\qquad
                H_i(A_y)\notin W_j\qquad(i<j<b).                    \tag{2}
$$
In particular the $b$ upper images of that one predicate are distinct. With the optional choice above this holds for every $y$ in a family large for every normal fine measure. All the lower seeds give the same answer, and the lower towers agree even on external bounded subsets. The movement of the test by a particular covering matters.

## 3. A smaller compatibility target

For $\sigma_i<\sigma_j$ it would suffice that the normal projection of $W_j$ to $\mathcal P_a(\sigma_i)$ agree with the projections of $W_i$ on the particular positive tests in §1 for a weakly stationary set of $y$. This needs only bounded pieces. For a fixed $y$, choose $\alpha<a$ above $r_i$ and $\sup y$. Its test uses only the intersection with $h_i(\alpha)$, since every order type in that test is computed below $h_i(\alpha)$. Agreement of the full projected towers would be stronger. The existence of such agreement has not been shown. The result of §2 concerns lower towers before applying the covering maps.

[S]: ../selector-lists/reflection.md


## 4. First failure of normality and an average over the heights

For $\theta<b$ let $W_i|\theta$ denote the projection by $t\mapsto t\cap\theta$, with a default if the intersection has size $a$. Fineness at $\theta$ makes the default irrelevant. Under failure of $W(a,b)$,
$$
          W_i|\theta\text{ is normal}\quad\Longleftrightarrow\quad
                       \theta<\sigma_i\qquad (a\le\theta<b).          \tag{3}
$$
Below $\sigma_i$ use the further projection in §1. At $\sigma_i$ the single selector of Profiles §4 is a function of the intersection almost everywhere. It chooses from that intersection without a constant fiber. At any larger height normality would project back down. Thus there are $b$ distinct first failures even with the fixed lower data of §2.

There is also a full fine $a$-complete ultrafilter $W_\infty$ on $J$ satisfying all of the following under the same failure assumption.

* Every $W_\infty|\theta$ for $a\le\theta<b$ is normal.
* Every **old** selector on $J$ which is bounded modulo $W_\infty$ has a constant fiber in $W_\infty$.
* For the family in §2 the tests $H_i(A^i_y)$ have answers $R$ in $W_\infty$ for every $i$. Also the base distribution at $a$ is the same as for all the $W_i$ in that family.

For the proof take care at the initial choice in §2. Externally enumerate all old upper selectors in length $b$. At the $i$th step hit an ordinal above all previous heights and the code of the first $i$ selectors with one covering. The code is old by short sequence closure at $b$. The remark at the end of Profiles §2 gives constancy for every one of these selectors in $W_i$. Thinning to a subsequence of length $b$ retains eventual constancy **within each individual measure** for every fixed old selector. Do not assume equality of those constants as $i$ varies.

Average the thinned sequence over a normal measure on $b$. Explicitly $A\in W_\infty$ iff $\{i:A\in W_i\}$ is large for this measure. Completeness and fineness follow by intersections. For every fixed $\theta<b$, the projected measures are eventually normal. Any given selector on their small subsets therefore has constants in $\theta$, and $b$-completeness fixes one value on a large set of indices. The identical argument applies to an old selector bounded modulo the average, by restricting to the large set of indices respecting the bound. The assertion about $R$ follows from the tail decisions of §2. For the base distribution, $\nu_{h_i}$ is determined by the common lower tower and its image on $a$ can be held fixed in the initial thinning. Include this one additional parameter there, which has at most $2^{2^a}<b$ possibilities.

## 5. What can be normalized at the limit

The second conclusion of §4 can be obtained for all selectors in the fixed transitive ZFC model $Y=X_b$ of [the lift theorem][L], simultaneously. Use its covering maps $j_i:X_a\to Y$ extending the original $H_i$. At the choice step hit the first $i$ selectors in an enumeration of the selectors in $Y$ by hitting their tuple, available by closure of $Y$. With each $j_i$ use the argument of Profiles §§1–2 for bounded functions whose graphs belong to $X_a$. All the ingredients for this version are present. The open ranks are correct, the models are closed under short sequences, and the projection and cone tests transfer by elementarity of $j_i$. The distributions use the lifted seed on $X_a$. The original old graphs remain among the graphs tested. For the tuple of selectors hit at stage $i$, apply the proof of Profiles §2 to the preimage list directly. There is no need for higher definability of the new selectors. Then thin and average as before.

Let $W_\infty$ be this choice. Either it handles every selector in $Y$, or there is a full fine $a$-complete ultrafilter $D$ on $\mathcal P_a(b)$ agreeing with every bounded projection of $W_\infty$ and normal for every selector on $\mathcal P_a(b)$ belonging to $Y$.

To see this in the second case take a selector $f$ in $Y$ with no constant fiber, least modulo $W_\infty$ among such selectors in $Y$. Countable completeness gives well-foundedness of the ordering on equivalence classes. By §4, $f$ is unbounded modulo $W_\infty$. Take the image $D$ by $t\mapsto t\cap f(t)$. This set has size less than $a$ by order type. Fineness and agreement on every bounded projection follow since $f(t)$ exceeds any given bound almost everywhere. For a selector $g$ on small subsets in $Y$, the composite $g(t\cap f(t))$ is almost everywhere a selector below $f$. It can be made a selector everywhere by an internal default, so has a constant fiber by minimality. This gives the claimed relative normality.

The distinction in the last step is substantive. For any fine $a$-complete measure $W$ on $J$, full constancy for **all** bounded selectors modulo $W$ is equivalent to
$$
                Z\cap\sup m\,''b=m\,''b,\qquad
                m:V\to N=\operatorname{Ult}(V,W),\quad Z=[t\mapsto t]_W .
$$
Indeed the elements of $Z$ below some $m(\theta)$ are precisely represented by selectors bounded modulo $W$, and fineness supplies all $m(\beta)$ for $\beta<b$. If this equality holds and $m(a)>b$, the displayed intersection is an internal set of size $b<m(a)$ in $N$, and gives a full normal fine measure on $\mathcal P_a(b)$ by testing membership at $m\,''b$. It has the same bounded projections as $W$. If $m(a)=b$, then $Z=m\,''b$ by order type, so $W$ is already normal. Normality of each bounded projection alone tests only functions of that projected input. It does not justify applying this argument to arbitrary selectors of the whole input.

[L]: ../normality/lifting.md

