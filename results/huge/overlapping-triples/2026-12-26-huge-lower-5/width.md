> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-5/width.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# The width question in terms of words

[Growth argument](README.md) · [Definition of P][P] · [Verification script](width.py)

For $k\ge 3$ let $w(k)$ be the least number of ordinary levels of a witness to $P(k)$. We can replace width by the length of a longest path in a finite tree over just $k-2$ letters. Take the minimum of this length over witnesses with the indicated generators, calling it $h(k)$. Then

$$
\boxed{w(k)\le h(k)\le 2^{w(k)}-1.}
$$

So the two functions give **the same answer to the eventual domination question**. There is also a reason to pursue the opposite inequality aggressively. *Any* true upper bound on $w$ by a function whose totality PA proves, even if the bound itself remains unproved in PA, would rule out a PA proof of $P\Rightarrow\mathrm{RFN}_{\Sigma_1}(\mathrm{PA})$. See §5.

The word method builds on [Van Name, especially Proposition 2.58 and §§3, 8][VN]. Below are direct proofs for this particular problem, a restriction on the letters allowed between successive marks, and a finite reconstruction test. None of these proves the sought asymptotic bound.

## 1. Setup

A witness is finite, with $e*x=x$, $x*e=e$, and $x*(y*z)=(x*y)*(x*z)$. The relation $x\le y$ defined by $L_x^3(y)=e$, where $L_x(y)=x*y$, must be a total preorder. Write $d(x)$ for the level, numbering the ordinary levels from 0 to $N-1$ and putting $d(e)=\infty$. For each triple $p<q<r$ among $k$ marked ordinary levels there must be a label $x$ with $d(x)=p$, $x(p)=q$, $x(q)=r$. Here $x(i)$ denotes the action of $L_x$ on levels.

We use the [action rules][rules]. Left translations are endomorphisms, fixing levels below their own, strictly raising ordinary levels from there on, and acting strictly increasingly up to saturation. A cut $U_t=L_v^3$ at $d(v)=t$ fixes levels below $t$ and kills the rest. Use $U_N=1$ for the identity map. We may work in the [quotient by agreement on all term tests][cuts] in which cuts are canonical. It preserves all levels and all tests for equality to $e$. Cuts compose by minimum. A multiplier at or above $t$ fixes the image of $U_t$ pointwise. If $z=U_t z\ne e$, then $z$ kills everything at or above $t$, and $z*y=U_t(z*y)$ for every $y$. Indeed $z*v=e$ gives $L_zL_v=L_z$, hence $z*y=z*U_t y$.

Use one generator $g_i$ for each consecutive triple $m_i,m_{i+1},m_{i+2}$, $0\le i\le k-3$, with $m_i$ the marks. Clip it by the cut immediately above $m_{i+2}$, keeping all three levels. Restrict to the generated algebra with $e$ and renumber. This retains **every** triple by [the adjacency argument][rules]. In brief, given $c:p\to q\to r$ and $b:q\to r\to s$, the products $b*c$ and $(b*b)*c$ realize $p\to r\to s$ and $p\to q\to s$. Induct on span. Every proper descendant of $g_i$ under successive right multiplications stays at or below $m_{i+2}$ until the first $e$. This property persists upon restriction and reduction. The last mark is the greatest ordinary level.

## 2. Decompose a word at its first highest prefix

Evaluate words by association to the left. The empty word has value $e$. For $0\le t\le N$, let $S_t$ consist of words all of whose **nonempty** prefixes have level $<t$. In particular $S_0$ contains just the empty word. For $0\le t<N$ let $M_t$ consist of nonempty words whose final level is $t$ and whose nonempty strict prefixes have level $<t$.

Then, with unique factorization in the second summand,

$$
S_{t+1}=S_t\ \dot\cup\ M_t S_t.
$$

Indeed, project by $U_{t+1}$. A word outside the first summand first hits $t$ at a unique prefix in $M_t$. In this projection a label $z$ at $t$ has $z*z=e$, so $L_z^2=L_z$ by distributivity, and $L_z=U_t$. For a suffix $v$ the resulting product is precisely $U_t$ applied to the value of $v$, by the endomorphism law. Thus all prefixes of the continuation survive exactly when $v\in S_t$. For nonempty such $v$ the final level is the level of $v$. Projection reflects these levels, proving the assertions in the original table.

Writing $H_t$ for the maximum length in $S_t$, we get

$$
|S_{t+1}|=(1+|M_t|)|S_t|,\qquad
H_{t+1}=H_t+\max_{u\in M_t}|u|\le 2H_t+1
$$

with maximum zero for an empty set of hits. The argument holds even with the whole algebra as alphabet. Thus any path with arbitrary arguments before the first $e$ has length at most $2^N-1$. This last bound also follows from [Van Name, Proposition 2.58][VN].

**All proper generated labels have representatives in $S_N$ on the generators alone.** To see closure under taking products $x*y$, take a represented $x$ and a nonempty surviving generator word for $y$. Induct first on the maximum number of further proper steps from $x$ using arbitrary right arguments, then on the length of the word for $y$. A letter can just be appended. For $y=y'*g$, use $(x*y')*(x*g)$. If either factor is $e$ the answer is immediate. Otherwise the first factor has strictly fewer remaining steps than $x$, so induction applies.

Consequently every $M_t$ is nonempty. Choose a shortest surviving word ending at level $t$. An earlier visit to $t$ contradicts minimality. A prefix at a higher level projects to $e$ under $U_{t+1}$, so the suffix after it ends at $t$ in that projection and hence in the original table. To ensure survival of the suffix, take the **last** prefix at a higher level. In the projection all subsequent prefixes are proper, so this is a shorter surviving representative of level $t$.

It follows that $N\le H_N\le 2^N-1$. Take $h(k)$ to be the minimum $H_N$ under the normalization in §1. Applying the upper bound to a witness of minimum width proves the displayed comparison in the introduction. If one function eventually exceeds every primitive recursive function, so does the other, by closure under exponentiation. The same equivalence holds separately for existence of a primitive recursive majorant. These properties are not logical complements.

## 3. Which letters can start a new level?

At an unmarked level $m_j<t<m_{j+1}$ **every word in $M_t$ starts with $g_{j-1}$**. At $t=m_j$ the only possible first letters are $g_{j-2},g_{j-1},g_j$, omitting indices outside the alphabet.

In fact $g_i$ can start a word of $M_t$ only if

$$
t=m_i\qquad\text{or}\qquad m_{i+1}\le t\le m_{i+2}.
$$

The upper bound follows from clipping. If $m_i<t<m_{i+1}$, projection by $U_{t+1}$ sends $g_i$ to an element at $m_i$ with square $e$, so it acts by $U_{m_i}$. No proper continuation can then reach $t$ before an identity. The same argument handles the apparent extra option at a gap's left edge. At each mark the listed possibilities actually occur. The words $g_i,g_i^2,g_i^4$ (repetition, associated to the left) belong respectively to $M_{m_i},M_{m_{i+1}},M_{m_{i+2}}$. For the fourth power, $g_i*g_i$ fixes $m_i$ and takes $m_{i+1}$ to $m_{i+2}$, so $(g_i*g_i)*g_i$ takes $m_i$ to $m_{i+2}$ by transport.

**The restriction recurs inside words.** Suppose a prefix of a word in $M_s$ has value $z$ with $m_j<d(z)<s\le m_{j+1}$. Then its next letter must also be $g_{j-1}$. Any generator completed at or below $m_j$ is fixed by $z$ and stays below $s$ until it hits $e$. For the fixed-label assertion one can compute in the original reduced table before restriction, using its cut immediately above the generator's endpoint. A generator starting at or above $m_{j+1}$ is killed after projection by $U_{s+1}$. The remaining alternative $g_j$, if present, gives $z*g_j$ at $m_j$ sending $m_j$ to $z(m_{j+1})>s$, again just a cut in the projection. This exhausts the alternatives.

For example, in the [five-mark witness][five] the marks are $0,1,2,4,16$. Only the second letter can start a first hit of 3. Only the third can start first hits of 5 through 15. There are 30 first hits of 5, and 293,083,877,888 first hits of 15. The maximum surviving length is 2,931. The table has 2,932 labels, so a longest path visits every proper label once. Any repeat before $e$ would allow indefinite repetition of the intervening suffix.

## 4. An exact test using only the trees

This gives an alternative specification of the bounded search. Let $G$ be the $k-2$ letters. Starting at $S_0=\{\varepsilon\}$ choose a nonempty subset

$$
M_t\subseteq (S_t G)\setminus S_t,\qquad S_{t+1}=S_t\cup M_t S_t
$$

at each of $N$ stages. A hit $u\in M_t$ has assigned level $t$. Give $uv$, for nonempty $v\in S_t$, the assigned level of $v$ and keep all previous levels. The outside boundary is prefix free, so the rules are unambiguous. Require marks $m_i$ with the single, double and quadruple repetitions entering $M_t$ on the schedule of §3. One may impose the letter restrictions there too.

On $S_N$, with $\varepsilon=e$, use the identity rules. For proper $u$ and a letter $a$, let $u*a$ be $ua$ if available and $e$ otherwise. For a nonempty word $v$ and letter $a$ with $va\in S_N$, define

$$
u*(va)=(u*v)*(u*a).
$$

Every letter is available by its schedule. This recursion terminates. Induct on remaining tree height at $u$, then length of the right argument. Every proper product with proper $u$ strictly extends $u$. If $u*v$ is proper this decreases the first induction parameter in the last multiplication. If $u*v=e$, the answer is just $u*a$.

Only two tests remain, with $d(e)=\infty$.

1. For $u,v\in S_N$ and $a\in G$ with $va\notin S_N$, require $(u*v)*(u*a)=e$.
2. For all $u,v\in S_N$, require $L_u^3(v)=e$ exactly when $d(u)\le d(v)$.

**Why sufficient.** Test 1 completes the distributive law $u*(v*a)=(u*v)*(u*a)$ on letters. For a general third input $z$ induct lexicographically on remaining height at $u$, remaining height at $v$, and length of $z$, with any identity case immediate. Write $z=z'a$ with $z'$ nonempty. Then

$$
\begin{aligned}
u*(v*z)
&=u*((v*z')*(v*a))\\
&=(u*(v*z'))*(u*(v*a))\\
&=((u*v)*(u*z'))*((u*v)*(u*a))\\
&=(u*v)*((u*z')*(u*a))=(u*v)*(u*z).
\end{aligned}
$$

In the second line $v*z'$ is either $e$ or extends $v$. In the fourth line $u*v$ is either $e$ or extends $u$. Test 2 supplies the exact preorder. The schedule gives the desired triples since $d(g^4)=d(g*(g*g))$ by the same transport calculation as in §3. Therefore we have $P(k)$ at width $N$.

**Why necessary at minimum width.** Starting from §1, use §2 to form the trees. Evaluating reconstructed words in the original table is a homomorphism by the recursion, with $e$ the only word evaluating to $e$. Indeed at a missing child the actual product is $e$, and at an available child evaluation is concatenation. For longer right arguments use distributivity in the original table, inducting as in the recursion. The map is onto by §2. This proves both tests and preserves the assigned levels. If the starting width was minimal the normalization could not have decreased it. Thus $w(k)$ is exactly the minimum possible number of stages passing the tests.

Run **python3 width.py PATH** with PATH the [five-mark directory][five] containing the original check.py and probes.py. It counts words by dynamic programming over the 2,932 labels, checks the restrictions on first and subsequent letters, and reconstructs the 252-element word table for the first two letters cut at 4. The latter is a test at four ordinary levels, before the fourth mark. A full expansion of the five-mark tree would have a 72-digit number of vertices.

## 5. Why a weak upper bound would matter

For $k\ge3$, §2 gives the elementary bound

$$
B(k,N)=1+\sum_{j=1}^{2^N-1}(k-2)^j
$$

on the **size of some witness** whenever there is one of width at most $N$. Thus checking whether $w(k)\le N$ is elementary by bounded enumeration. This says nothing about how to find a sufficient $N$ given $k$. All the finite counting here can be formalized in PA.

Suppose $P$ is true and $w(k)\le f(k)$ for a computable function whose totality PA proves. An eventual bound suffices by patching finitely many values. Let $Q$ be the true $\Pi^0_1$ sentence saying that whenever a computation of $f$ on $k\ge3$ halts with value $N$, bounded enumeration through size $B(k,N)$ finds a witness of width at most $N$. PA plus $Q$ proves $P$ by totality. If PA proved that $P$ implies uniform $\Sigma^0_1$ reflection for PA, then PA plus $Q$ would prove its own consistency. Indeed a contradiction from PA plus $Q$ yields a PA proof of the $\Sigma^0_1$ sentence $\neg Q$, and reflection contradicts $Q$. This violates Gödel's second incompleteness theorem.

Consequently even a **true but unverified-in-PA** primitive recursive upper bound would defeat that particular reflection goal. The argument alone does not exclude an implication to mere consistency of a stronger theory. Conversely, exceeding all primitive recursive functions would be a useful milestone, still compatible with PA-provable totality.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
[rules]: ../2026-12-26-huge-lower/README.md
[cuts]: ../2026-12-26-huge-lower-3/copies.md
[five]: ../2026-12-26-huge-elementary-2/README.md
[VN]: https://arxiv.org/pdf/1812.02761#page=36
