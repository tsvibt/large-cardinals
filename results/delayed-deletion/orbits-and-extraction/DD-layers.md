> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-layers.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# DD and LT — the exact cost of extending four chosen answers

26 December 2026 · Follow-up to [the cut calculation](DD-cut-criterion.md) and [the restriction argument](DD-restriction.md).

**DD $\Rightarrow$ LT over PA remains open in this investigation.** I can extend the four chosen answers for any number of passes *conditional on* classical survival. The construction works on the original positions and uses only masks of the board after adjoining cuts and products. It also accommodates two further answers that impose a genuine constraint absent from the first four.

The relevant weakening is to allow several masks per classical tag and require exact closure under composition. Only the specified application squares must be retained. A sharp criterion for extension then reduces to one number per new mask. Even the six chosen squares by themselves admit arbitrarily many passes at linear width (§5). At the next orbit point the criterion for all five masks is exactly the one already forced by the starter. Thus the extra masks cost nothing in this comparison. Producing a classical level that pays the starter's cost is still the central problem.

## 1. Conventions and comparison

A mask at width $s$ is the increasing enumeration of a subset of $[0,s)$ starting at input 0. At and beyond its list length $|a|$ its value is $s$, the marker. Write $\delta a$ for its first move with default $s$, $P_t$ for the list $(0,\dots,t-1)$, $e=P_s$, $O=P_0$. Products apply the right factor first. A DD answer $D=a\triangleright b$ satisfies

$$
Da=ab,\qquad \delta D=a(\delta b).
$$

A complete board has an answer for every pair. DD asserts existence of such finite boards with $h(0)>0$ and $h^k(0)<s$ for arbitrarily large $k$. LT asserts unbounded first-row periods in the classical Laver tables.

Clipping outputs to a smaller width commutes with composition and takes DD squares to DD squares. The same list carried to a larger width sends every formerly invisible input to the new marker. Call this its **unchanged list**. It is available by a cut on the original board. One may close a complete board under cuts and products. A cut $P_j$ on the right transports to $P_{a(j)}$, and an answer to $P_j,b$ is $P_j b$ if $\delta b<j$, otherwise the identity. Transport by a product in two steps, and transport a product on the right by multiplying answers. These rules also follow directly from the squares.

At classical level $n$, use $N=2^n$, tags $0,\dots,N-1$ with zero last in application, application $\star$ and composition $i\cdot j=i\star(j+1)-1$ cyclically. Write $\nu_n$ for two-adic valuation capped at $n$, with $\nu_n(0)=n$. Use

$$
J_i(q)=\nu_n(i\star 2^q),\qquad d_n(i)=|J_i|=\log_2(\text{row period of }i).
$$

We use the standard finite identities $J_{i\cdot j}=J_iJ_j$, $\delta J_i=\nu_n(i)$, $\nu_n(i\star j)=J_i(\nu_n(j))$, $(i\star j)\cdot i=i\cdot j$, and projection by reduction of tags and clipping of $J$. Composition is associative with unit zero. For $i>0$, $i\cdot j\ge i$. These facts need no unboundedness assumption. See [Dougherty and Jech, §§3–4](https://arxiv.org/pdf/math/9209202) and [Hu, §3](https://hexagonmath.org/pdf/2612.03816v1). In particular

$$
J_i(0)=\nu_n(i+1),\qquad
i\cdot j=N-1\ \Longleftrightarrow\ \nu_n(j+1)\ge d_n(i).
\tag{1}
$$

For the second rule use $i\cdot j+1=i\star(j+1)$. Only tag $N-1$ acts as $O$.

A **comparison** at level $n$ and width $s$ is a nonempty set $S_i$ of masks for every tag with

$$
S_0=\{e\},\qquad S_{N-1}=\{O\},\qquad S_i S_j\subseteq S_{i\cdot j}.
\tag{2}
$$

Here the product uses every combination of factors. If $h\in S_1$ and $h^k(0)<s$, the tag of the $k$th composition power of 1 cannot be $N-1$. Hence $J_1^k(0)<n$ and the classical first-row period is at least $2^k$ by strict increase along the orbit. This is the direction needed for a reversal.

Taking pointwise minima gives individual masks $F_i$ with

$$
F_{i\cdot j}\le F_i F_j.
$$

Indeed the minimum of $a(b(x))$ is attained by first minimizing $b(x)$ and then minimizing $a$ at that value. A finite minimum of masks is a mask. The sets in (2) avoid having to assume the board contains those minima.

## 2. Exact extension criterion

Let (2) be given. Enlarge the width to $w\ge s$ and the level to $m\ge n$. Write $M=2^m$, $\bar x=x\bmod N$. Require that the new set $T_x$, clipped to width $s$, be exactly $S_{\bar x}$, including surjectivity. For any number of positive new tags $i$ prescribe masks $b$ to be included at $i$, subject to

$$
|b|\le s,\qquad b\text{ clipped to }s\in S_{\bar i}.
\tag{3}
$$

The length condition means that a new output can never be a visible input to another prescribed mask. The outputs themselves may extend through an arbitrary interval.

Define

$$
Q(L)=\max\{\nu_n(r+1): a\in S_r,\ a(0)<L\},\qquad \max\varnothing=-1.
$$

**Theorem.** Such an extension exists if and only if, for every prescription $(i,b)$,

$$
\boxed{d_m(i)>Q(|b|).}
\tag{4}
$$

A single formula constructs the extension. Start $T_0$ with the new identity, and each positive $T_x$ with the unchanged lists of $S_{\bar x}$. For each prescription add

$$
b a\ \text{to}\ T_{i\cdot j}\qquad(0\le j<M,\ a\in S_{\bar j})
\tag{5}
$$

using unchanged lists. No iteration is required.

**Necessity.** If (4) fails, choose $r,a$ in its test. Since $a(0)<|b|\le s$, $r\ne N-1$. Take $j=r$ at level $m$. Its successor has unchanged valuation. By (1), $i\cdot j=M-1$. Surjectivity supplies a lift of $a$ at $j$. The product with $b$ is visible at zero, contradicting (2).

**Sufficiency.** Each new mask clips into the required old class by (2), and the initial lists give surjectivity. The $j=0$ case of (5) includes $b$ itself by (3). A product in (5) reaching $M-1$ must vanish. Otherwise $a(0)<|b|$, whence $\bar j\ne N-1$ and $\nu_n(\bar j+1)=\nu_m(j+1)\ge d_m(i)$, contradicting (4).

For closure consider a product of two positive classes. If its left mask is an unchanged list, it sees only the clipped right mask and the result is an unchanged list from the correct old class. If the left mask is $b a$ from (5), multiply $a$ by the clipped right mask. This product is again in the correct old class, so the answer is already in (5), by associativity of tags. All positive products stay positive. Unit cases are immediate. This proves the theorem.

The formula uses at most $(1+u)D+1$ distinct masks if the old comparison uses $D$ distinct masks and there are $u$ prescriptions. In particular it does not require an independent choice for each pair of new tags.

## 3. The starting calculation

Write $c_j=h^j(0)$, $a=c_1,b=c_2,c=c_3$. Suppose $c$ is visible. Choose on the full board

$$
r=h\triangleright h,\quad g=r\triangleright h,\quad
q=g\triangleright h,\quad u=q\triangleright q,\quad v=g(a).
$$

Then $b<v<c$. At width $c+1$ the five maps have these arrows, each fixing positions below its first displayed input.

| Mask | Arrows |
|---|---|
| $h$ | $0\to a\to b\to c$ |
| $r$ | $a\to b\to c$ |
| $g$ | $0\to b\to c$, also $a\to v$ |
| $q$ | $b\to v\to c$ |
| $u$ | $v\to c$ |

The [four-answer calculation, §5](DD-cut-criterion.md) gives a level-five family $L_i$ with exact products. Use the factors $P_c,u,q$ for the bits $16,8,4$ in descending order, and append $h,r,g$ for remainders $1,2,3$ respectively. The zero word is the identity. The first images are

$$
L_i(0)=\phi_{\nu_5(i+1)},\qquad
(\phi_0,\ldots,\phi_5)=(0,a,b,v,c,c+1).
\tag{6}
$$

For a quick check of the finite multiplication argument, the rows and columns $h,r,g,q,u,P_c$ give the following tags.

| | $h$ | $r$ | $g$ | $q$ | $u$ | $P_c$ |
|---|---:|---:|---:|---:|---:|---:|
| $h$ | 11 | 13 | 15 | 17 | 1 | 1 |
| $r$ | 11 | 14 | 15 | 18 | 2 | 2 |
| $g$ | 7 | 11 | 15 | 19 | 3 | 3 |
| $q$ | 5 | 6 | 7 | 12 | 20 | 4 |
| $u$ | 9 | 10 | 11 | 12 | 24 | 8 |
| $P_c$ | 17 | 18 | 19 | 20 | 24 | 16 |

The squares give $hh=rh=gr$, $gh=qg$ and $qq=uq$. For $gr=ug$, below $a$ both give $g(x)<v$, at $a$ both give $c$, and above it both saturate. For $hr=uqh$ and $rr=uqr$ use fixation below $a$, the value $c$ at $a$, then saturation. Products $hg,rg,gg,uqg$ send only 0 visibly, to $c$. For $x=h,r,g$, $xq=P_c x$ by the last visible input $b$, and $xu=xP_c=x$. The remaining products follow from the displayed arrows and cuts. The checker reduces all 1,024 concatenations by the table. The marks in (6) follow by evaluating the displayed words.

**The common tail.** For every $t\ge3$ all five maps send $c_t$ to $c_{t+1}$, including the marker convention. In fact $r h=h h$ gives this for $r$ starting at $t=1$. Next $gr=rh$ gives it for $g$ from $t=2$, and $qg=gh$ gives it for $q$ from $t=3$. Finally $q(v)=c$, so $uq=qq$ gives it for $u$ from $t=3$. The classical masks have exactly the same argument with tags

$$
1,\quad 2,\quad 3,\quad 4,\quad 4\star4.
\tag{7}
$$

The last tag is evaluated at the current level and projects to 8 at level five. No assumption about the unboundedness of classical periods enters this calculation.

## 4. Arbitrarily many passes, with the classical cost explicit

**Theorem.** Fix $k\ge3$ with $c_k$ visible on the DD board. For each $n\ge5$ these conditions are equivalent.

1. $J_1^k(0)<n$ at level $n$.
2. There is a comparison (2) at width $c_k+1$ containing the actual five masks $h,r,g,q,u$, clipped at that width, at (7). Clipping the entire comparison back to $c+1$ gives precisely $L_{i\bmod32}$ at each tag.

One may also require that the five masks be the pointwise minima in their respective classes. The masks in the sets can all be taken from the given board after adjoining cuts and products.

**Proof.** The implication from 2 to 1 was proved in §1. For the other direction let $\rho_t=J_1^t(0)$ at the chosen final level $n$. Every earlier visible $\rho_t$ has the same value at every level where it is visible, by projection. Start from (6), and if necessary replicate the classes at level $n$ by projection to level five. Induct with comparisons at width $c_t+1$ satisfying

$$
x\in S_j,\quad x(0)\le c_t\quad\Longrightarrow\quad
\nu_n(j+1)\le\rho_t.
\tag{8}
$$

At $t=3$ this follows from (6), with $\rho_3=4$. For the step, the threshold in §2 is exactly

$$
Q(c_t+1)=\rho_t.
\tag{9}
$$

The upper bound is (8). For the lower bound use the class of the $t$th composition power of tag 1. It contains the actual $h^t$ by closure, and its tag has successor valuation $\rho_t$.

All five prescriptions clipped at width $c_{t+1}+1$ have length $c_t+1$ by the common tail. The classical common tail gives $J_i(\rho_t)=\rho_{t+1}$ for all five tags. Thus all five tests in (4) pass exactly when the next classical iterate is visible.

For (8) at the new stage, unchanged lists are covered by the old bound. A new visible product $b'a'$ from (5), with $b'$ prescribed at $i$ and the unchanged list $a'$ at $j$, requires $a'(0)\le c_t$. Therefore

$$
\nu_n((i\cdot j)+1)=J_i(\nu_n(j+1))\le J_i(\rho_t)=\rho_{t+1}.
$$

This proves the induction. One can also increase levels between stages by first replicating the old classes by projection. Since a visible old mask cannot belong to the old last class, its successor valuation is unchanged.

To see the minima assertion, an unchanged list at a prescribed tag is at least its prescribed mask by the same assertion one stage earlier. For a product in (5) reaching a prescribed tag, the prescribed left factor must already have that tag. Indeed the level-five product table, or a check over its 32 columns, shows that none of the five distinct generator tags can be obtained from another of them by right multiplication. Apply projection. Right multiplication by an inflationary mask can only increase the left mask pointwise. This proves the assertion. The formulas use only clipping, cuts and composition. $\square$

**What is automatic before the fourth pass.** If $E=h(c)$ is visible, work first at width $E$, excluding $E$. If $h(c)$ is already the marker, take $E$ to be that marker. Every one of the five maps has length at most $c$ there. At level nine the five row lengths are all 4, and $Q(c)=3$ by (6). Hence one extension retains all their outputs below $E$, with the original coordinates and original answers. If $E=c+1$ there is nothing to enlarge.

For the next step to $E+1$ each prescription has length $c+1$, and $Q(c+1)=4$ by clipping back to (6). With any new level $m\ge9$, the tests for all five are equivalent to the single condition

$$
d_m(1)>4\quad\Longleftrightarrow\quad p_m>16.
$$

The reason is that all five classical maps agree at input 4. This is the *first* period jump this calculation has to supply for itself. The arbitrary-pass version requires $d_m(1)>\rho_t$ at each successive stage. The lower bound in (9) holds even if every other class is redesigned.

## 5. Keeping the two additional DD answers

The next two answers use more of DD. They can also be retained for all $k\ge4$ in the theorem above. Put

$$
f=h\triangleright g,\quad z=f\triangleright h,\quad H=h(v).
$$

The squares give

$$
f(a)=c,\quad f(b)=H,\quad f(c)=E,\qquad
z(0)=c,\quad z(c)=H,\quad z(H)=E.
$$

Here $f$ fixes below $a$. In particular $H\ge 2c$ by strict increase of $z$. Also $f$ sends $c_t$ to $c_{t+1}$ from $t=3$ by $fh=hg$, and $z$ does so from $t=4$ by $zf=fh$. At width $c+1$ these are $L_{14}$ and $L_{15}$, directly from the words $u q r$ and $u q g$.

Give $f,z$ the tags $1\star3$ and $(1\star3)\star1$. They project to 14 and 15 at level nine. For classical survival through pass four, $n\ge9$ is necessary by projection. At level nine the relevant data are

| Tag | 1 | 2 | 3 | 4 | 8 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $d_9$ | 4 | 4 | 4 | 4 | 4 | 3 | 5 |
| Input $x$ | 3 | 3 | 3 | 3 | 3 | 2 | 4 |
| $J_i(x)$ | 8 | 6 | 5 | 4 | 4 | 8 | 8 |

Insert a step at width $H+1$. The first five lengths are at most $c$, the sixth length is $b+1$, and the seventh is $c+1$. By (6) their threshold bounds are exactly the input row of the small table, or smaller. Thus all seven prescriptions pass (4). As in (8), applying the last row to every newly visible product bounds the successor valuation of any visible class by 8. These bounds persist at higher classical levels since the displayed outputs are visible already at level nine.

For the next step to $E+1$ the first six lengths are $c+1$ and the last is $H+1$. The corresponding bounds are 4 by clipping and 8 by the preceding paragraph. The classical first six maps send 4 to $\rho_4$, and the seventh sends 8 to $\rho_4$, by the same squares that gave $f(c)=E$ and $z(H)=E$. Consequently classical fourth-pass survival suffices. The argument for (8) gives the new bound $\rho_4$. After this step all seven maps have the common tail, so §4 applies without further intermediate positions.

The generator separation used for the minima assertion holds for all seven by checking their rows at level nine against all 512 columns. At the first lift from level five the two extra masks also have the required old minima, as just verified. Thus even when one takes pointwise minima, these six specified squares hold as actual equalities on the designated masks.

**Why these answers matter.** On the natural numbers take

$$
h=(1,2,4,6,8,\ldots),\quad r=(0,2,4,6,8,\ldots),\quad
g=(2,3,4,6,8,\ldots),
$$

$$
q=(0,1,3,4,8,10,12,\ldots),\quad
u=(0,1,2,4,8,10,12,\ldots).
$$

The tails use $2x$ starting at input 1 for $h,r$, 2 for $g$, and 4 for $q,u$. Direct substitution at the initial inputs and on the tails gives all four original squares. Clipping makes finite examples with arbitrarily many passes, since $h^k(0)=2^{k-1}$ before saturation. Yet at width at least 9 these cannot be part of a complete board. Here $c=4$, $v=3$, $H=6$, whereas $z(0)=4$ and $z(4)=6$ are inconsistent with strict increase. Even if the answers are reselected, $2<v<4$ forces $v=3$.

Thus the existence of arbitrarily long orbits accompanied by the first four squares alone is elementary. Any proof using just their existence would already prove LT in its base theory. The extra two squares exclude this first family. Once the classical pass exists, the comparison can absorb that extra information at no further period cost.

### Even all six squares admit linear growth

There is a stronger separation. The additional answers force $E-H\ge H-c$ whenever $E$ is visible, by applying strict increase of $z$ between $c$ and $H$. Hence $E\ge3c\ge12$. This bound is attained by a family satisfying all six squares with arbitrarily many further passes.

Give $h,r,g,q,u,f$ the following values on inputs 0 through 3, then put **every** one of them equal to $x+8$ on $x\ge4$.

| Mask | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $h$ | 1 | 2 | 4 | 8 |
| $r$ | 0 | 2 | 4 | 8 |
| $g$ | 2 | 3 | 4 | 8 |
| $q$ | 0 | 1 | 3 | 4 |
| $u$ | 0 | 1 | 2 | 4 |
| $f$ | 0 | 4 | 8 | 10 |

Take

$$
z(x)=
\begin{cases}
x+4 & 0\le x\le8,\\
2x-4 & 8\le x\le12,\\
x+8 & x\ge12.
\end{cases}
$$

The first five square equations agree on inputs 0 through 3 by substitution, and each side is $x+16$ thereafter. For the sixth, $zf$ and $fh$ both start $(4,8,12,16)$ and agree at $x+16$ thereafter. The first moves of $r,g,q,u,f,z$ are respectively $1,0,2,3,1,0$ as required. Clipping preserves all six squares, and

$$
h^k(0)=4+8(k-3)\qquad(k\ge3)
$$

until saturation. Width $8k-19$ suffices for $k\ge3$.

At width at least 26 even a single further pair is impossible. An answer $D=z\triangleright h$ must obey

$$
D(12)=D(z(8))=z(16)=24,\qquad
D(14)=D(z(9))=z(17)=25.
$$

There is no strictly intermediate value for $D(13)$. This rules out any complete board containing these chosen masks. It does not assert uniqueness of the choices for this starter.

The proof of the comparison used only the six chosen squares, cuts and compositions. Thus even this stronger finite collection of squares can be realized with linear width independently of LT. A reversal has to extract further information from DD or prove the classical growth statement by other means. In particular, $z\triangleright h$ tests the gaps in $z$ that the comparison never needed to test.

## 6. Verification and the remaining question

Run `python3 check-dd-layers.py` with assertions enabled. The code constructs classical tables by the application recursion. It verifies the finite base multiplication, the projection checks for the seven tags, every ordered product of classes for several examples including all $512^2$ tag pairs at level nine, and the pointwise inequalities and prescribed minima. It also checks 149 generated three-pass examples at level nine and 360 individual extensions of small classical systems, including cases where the terminal class necessarily fails. Both sparse families are checked at every width from 9 to 119.

On the width-nine board generated by the least-fill rule from $(1,2,4,8)$, 25 of the 141 distinct classical level-nine masks are absent. The seven-mask comparison nevertheless works with 57 distinct masks, at most two in any class, all available after taking prefixes. This separates the comparison from a full nine-mark representation on that board. It does not test fourth-pass survival. The unbounded-stage arguments above are proofs conditional on the indicated classical levels.

**Open step.** A table level at which the starter survives the next application is precisely what needs to be produced from the *other* DD squares. Conditions (8)–(9) rule out gaining a pass just by optimizing the comparison or omitting auxiliary prescriptions. At the same time, the five- and seven-mask results remove any separate need to reconstruct the unprescribed parts of a full Laver representation for this approach. No proof of the missing period increase or counterexample to the arithmetic implication is claimed.
