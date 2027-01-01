> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-generated-order.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# The order of generated first moves in DD

26 December 2026

I have not obtained DD from 2-hugeness. I obtain a quantitative sufficient condition for that argument, and an upper bound on how many choices can occur at a particular orbit split.

* With one spare pass, the number of infinite intervals we can allow grows as a tower of twos. The earlier sufficient bound was one infinite interval for the whole requested orbit.
* With exactly the requested passes, below that tower bound the only remaining obstruction is concentrated in the very last gap.
* In a gap of type $\omega+n$ followed by a gap shorter than $\omega^2$, there are only finitely many possible middle points of the split described below. This holds for the entire family, even when every pair is tried repeatedly. A cofinal family of other first moves must obey a specific restriction on all words generating them.

The new arguments use the ranked family with answers on every finite list from [DD-selection.md, §§5–6](DD-selection.md). The copying step develops the split and link reuse from the project's orbit-cuts note. I include the proof since a lower bound on the number of distinct points alone would be insufficient.

## 1. What is being counted

A mask enumerates an increasing list of visible positions in a well-order, with the marker as every value from the end of the list onward. It fixes the marker. Its first move is $d(A)$, with the marker as default. A proper mask crosses if some finite iterate sends its first move to the marker. It then has no fixed visible point at or above its first move. Products act right factor first.

Write $D=A\triangleright B$ for an answer. Its two duties are
$$
 d(D)=A(d(B)),\qquad D(A(x))=A(B(x)).
$$
In $\mathrm{DD}(k)$ one finite board answers all pairs at all inputs and has a starter with $h(0)>0$ and $h^k(0)$ visible. We seek this for every finite $k$.

For the intermediate problem use a family of labelled crossing masks, allowing the identity. For every pair and every finite input list there is one answer on that list, with the exact first move. If the left label is proper, the answer has lower ordinal rank. A new answer is itself usable on either side. All the arguments that follow can use a fresh answer for each request. When a label is used twice, its already observed values are retained.

Let $C$ be the set of all visible first moves. The first-move law makes $C$ invariant up to the marker. Restrict to it. Count intervals in **this restricted order**, writing
$$
 |x,y|=\operatorname{otp}(C\cap[x,y)).
$$
Under the previous selection argument, $H(2)$ supplies such a countable family for every finite number of starter passes. Include earlier first moves and replay each pair at later stages. No inference from countability to a bound below $\omega^2$ is made here.

Take any visible critical orbit
$$
 u_0=d(h)\longmapsto u_1\longmapsto\cdots\longmapsto u_N,
 \qquad \alpha_i=|u_{i-1},u_i|.
$$
One can start at any later $u_j$ by requesting the square for $h\triangleright h$ on the orbit and iterating the procedure. A finite path of a label $B$ starting at $d(B)$ transports through $A$ whenever its images are visible. Request a single answer on all the path inputs. Its path consists of their images with first move $A(d(B))$.

### Local finite extraction

If $|u_0,u_k|<\omega\cdot2$, then $\mathrm{DD}(k)$ holds. Discard the labels starting before $u_0$ and clip just beyond $u_k$. The remaining labels still supply answers since $A(d(B))\ge d(B)$. The identity can be given rank zero and each proper rank increased by one. There are finitely many points or a first block of type $\omega$ followed by a finite block. Each proper label has only finitely many moved inputs with visible outputs. Indeed if it starts in the first block, crossing forces some finite input to reach the last block or saturate. From there only finitely many outputs remain.

For completeness, at a proper left generator $A$ consider just right labels $B$ starting in its block. Test all inputs in or after the block on which $A$ is visible. The set is finite, including the fixed part in the block before $d(A)$. Earlier inputs are fixed and later inputs saturate. Only finitely many demands occur, since $A(d(B))$ and all the prescribed outputs $AB(x)$ range over a fixed finite set. Choose one lower-rank child per demand. The tree from the starter is finite by finite branching and rank descent.

For different blocks, if $A$ starts earlier use the identity since $AB=A$ and $A(d(B))$ is the marker. If $B$ starts earlier use $AB$ since $BA=B$ and $A(d(B))=d(B)$. Close the finite generators under products. Transport successively through a left word and multiply answers for a right word, using $d(AB)=\min(d(A),d(B))$. Retain only the generator first moves, their moved visible outputs and the marker. This finite set is invariant, preserves first moves of products and contains the starter orbit. Thus the resulting board is finite and complete.

## 2. How much order one split copies

Put
$$
 L_2=L_3=1,\qquad L_i=2^{L_{i-2}}\quad(i\ge4).
$$
The values at $i=4,6,8,10,12$ are $2,4,16,65536,2^{65536}$. All multiplications of an ordinal by an integer below are on the **right**.

**Copying theorem.** For $4\le i\le N$ there exists an ordinal $V_i$ satisfying
$$
 \boxed{\alpha_{i-1}\le V_i\cdot 2,\qquad
        \alpha_i\ge V_i\cdot L_i.} \tag{1}
$$
More precisely a final subinterval of the penultimate gap of type $V_i$ embeds by label words into each of $L_i$ ordered, disjoint half-open subintervals of the next gap.

Call $[x,y)$ a link based at $p$ if one label has critical path $p\to x\to y$. We prove simultaneously that $[u_{i-1},u_i)$ has $L_i$ ordered links based at $u_{i-2}$. The initial cases follow from shifted critical orbits.

Write $a,b,c,d,e=u_{i-4},\ldots,u_i$ and let $j$ be a shifted starter with this path. Use the following answers, taking the squares on the indicated paths. Write $r=j\triangleright j$ and $g=r\triangleright j$. They have paths $b\to c\to d\to e$ and $a\to c\to d\to e$. Put $v=g(b)$, so $c<v<d$. Obtain
$$
 q=g\triangleright j:\quad c\to v\to d\to e.
$$
Hence $|c,v|\le |v,d|=V_i$ by applying $q$. This gives the first inequality of (1).

Choose $R=q\triangleright g$ on $a,b,c$, so
$$
 R(a)=v,\quad R(b)=d,\quad R(v)=e,\quad w=R(c)\in(d,e).
$$
Take $M=R\triangleright g$ on $a,b$. Then $d(M)=v$, $M(v)=w$ and $M(d)=e$.

By induction there are $m=L_{i-2}$ ordered $a$-links in $[b,c)$. Transport their paths by $R$ to give $m$ ordered $v$-links in $[d,w)$. Start with the single $c$-link $[v,d)$. Process these $v$-links from left to right. For a link $[x,y)$ its witnessing mask $P$ fixes $c$, sends $v$ to $x$, and sends $x$ to $y$. Every previously accumulated link lies in $[v,x)$. Applying $P$ to all those paths gives as many new $c$-links in $[x,y)$. Retain the old ones too. **Each old interval embeds in its new copy**, by strict increase on the entire interval up to the visible right endpoint. The answer used to witness the new link need only be correct on the path.

After the doublings discard the original $[v,d)$. There are $2^m-1$ copies in $[d,w)$. Transport the original by $M$ to obtain the last copy in $[w,e)$. This completes both inductions. Gaps between links are harmless.

## 3. Consequences for selecting first moves

Assume $k\ge4$. If $\mathrm{DD}(k)$ fails, then for **every** such orbit of length at least $k$,
$$
                    \alpha_k\ge\omega\cdot2.                     \tag{2}
$$
Indeed local extraction gives $|u_0,u_k|\ge\omega\cdot2$. If the first $k-1$ gaps are finite, (2) follows since a finite initial segment cannot supply an infinite block. Otherwise $\alpha_{k-1}$ is infinite, since $h$ embeds each earlier gap into the next. Now (1) has $V_k\ge\omega$ and $L_k\ge2$.

It therefore suffices to inspect the last gap. **Type below $\omega\cdot2$ gives finite extraction.** If the last gap is shorter than $\omega\cdot L_k$ and extraction still fails, all previous gaps must be finite. In particular on the clipped order the starter then has finite visible domain above its first move. It sends $u_{k-1}$ to the maximum and saturates immediately afterwards. Any proper mask with infinitely many moved visible inputs must have infinitely many of them inside that last gap. The old argument does not show all answers are as short as the starter.

### One extra pass

From (1) and (2), if $N\ge k+1$, then failure would require
$$
 \alpha_{k+1}\ge\omega\cdot L_{k+1},\qquad
 |u_0,u_{k+1}|\ge\omega\cdot(2+L_{k+1}).                        \tag{3}
$$
For example, for nine requested passes it suffices to get ten passes with fewer than $65536$ successive $\omega$-blocks in the tenth gap. For eleven requested passes it suffices to get twelve with fewer than $2^{65536}$ such blocks in the twelfth gap. These are sufficient conditions, with no claim of optimality.

Even a global estimate on the last gap is unnecessary. Use the specific $L_{k+1}$ intervals constructed in §2. **If any one of those intervals is finite in the final generated order, $\mathrm{DD}(k)$ follows.** Its source $[v,d)$ embeds into it. Then $[c,d)$ is finite by $q$, every previous gap is finite by $h$, and the orbit through $d=u_k$ lies on a finite initial interval. Clipping there, the finite-list property itself gives full answers, without using ranks.

The intervals can all be named at a finite stage of the selection. Choose the path answers successively and record the finitely many path values. No later request changes the endpoints. For this criterion we have to keep only one such interval finite through the rest of the run. It would not suffice that it is finite at every finite stage.

For more spare passes define integers
$$
 b_k=2,\qquad b_{i+1}=L_{i+1}\left\lceil b_i/2\right\rceil.
$$
Then failure implies $\alpha_i\ge\omega\cdot b_i$ for $k\le i\le N$. Indeed $V\cdot 2\ge\omega\cdot b$ forces $V\ge\omega\cdot\lceil b/2\rceil$. For $V<\omega^2$ write $V=\omega t+n$ and compare coefficients, and larger $V$ satisfy the bound automatically.

## 4. Controlling the set of split points

Here is an upper bound in a different direction. Fix any one path
$$
                  Q:\quad c\to v\to d\to e.
$$
The split in §2 always gives such a path. Call $z$ a split point if some label $B$ has $B(c)=z$ and $B(z)=d$, where $c<z<d$. We do not require that $B$ move first at $c$ or that $B(d)=e$.

**Theorem.** Let $\mu=\omega^\rho$ with $\rho>0$. Suppose
$$
              |c,d|=\mu+\eta,\quad \eta<\mu,
              \qquad |d,e|<\mu\cdot\omega.                       \tag{4}
$$
Then all split points are bounded strictly inside the first $\mu$ positions of $[c,d)$. In particular for $\mu=\omega$ there are only finitely many. The bound applies to all words in the labels too.

**Proof.** Work in ordinal coordinates of the restricted order. Put $\tau=c+\mu$. Every split $z$ satisfies $|c,z|\le|z,d|$ by applying its witness. Thus $z<\tau$, and $v<\tau$ as well. The gap $[v,d)$ has type at least $\mu$ by additive indecomposability.

For any label or word $B$ with $z=B(c)\ge v$ and $y=B(v)<d$, take an answer to $Q,B$ at $c,v$. It sends
$$
                     v\mapsto Q(z),\qquad d\mapsto Q(y).
$$
For a word use the product of answers to the successive factors with $Q$ on the left, testing just the two intermediate inputs at each step. Explicitly, for $B=XY$ first transport $Y$ at $c,v$, then $X$ at $Y(c),Y(v)$. Compose the second answer after the first. Iterate for longer words. The resulting map need not be a label. Strict increase yields
$$
                   |Q(z),Q(y)|\ge |v,d|\ge\mu.                    \tag{5}
$$
Both endpoints lie in $[d,e)$. Thus at least one boundary $d+\mu j$, for a positive finite integer $j$, belongs to $(Q(z),Q(y)]$. Otherwise both endpoints are in the same block of length at most $\mu$ and their distance is less than $\mu$. There are only finitely many such boundaries below $e$.

For each such boundary take the least $t_j\in[v,d]$ with $Q(t_j)\ge d+\mu j$. The finite set of those $t_j$ strictly below $\tau$, together with $v$, has a maximum $p<\tau$. For **every** word $B$,
$$
              B(c)>p \quad\Longrightarrow\quad B(v)\ge\tau.      \tag{6}
$$
Otherwise (5) gives $B(c)<t_j\le B(v)<\tau$, contradicting maximality.

If now $B(c)=z>p$ and $B(z)=d$, then $|v,z|\le |B(v),d|\le\eta$. Consequently
$$
                   z\le\max(p,v+\eta)<\tau.                       \tag{7}
$$
The final strict inequality uses $\eta<\mu$ and the additive indecomposability of $\mu$. This proves the theorem.

Given the path $Q$, the proof of (6) needs only $v<\tau\le d$, $|v,d|\ge\mu$ and the short target interval in (4). More generally if the intervals $[B(c),B(v))$ inside $[v,d)$ include an ordered disjoint sequence of length $\xi$, then (5) gives $|d,e|\ge |v,d|\cdot\xi$ by applying $Q$. In particular unbounded split points inside the first block in (4) would force at least $\mu\cdot\omega$ in the next gap.

### What the upper bound says about actual generated points

Start from $h$ and identity alone. By induction on the construction of answers, every first move in $C$ is $F(u_0)$ for some word $F$ in the labels. The induction uses $d(D)=A(d(B))$. If $F(u_0)>p$, then $F(c)>p$ by monotonicity, and (6) gives $F(v)\ge\tau$. Thus any cofinal sequence of generated positions below $\tau$ must eventually be represented **only** by words that take $v$ across the boundary. In particular, for $|c,d|=\omega+n$ and $|d,e|<\omega^2$ the positions in $[c,c+\omega)$ represented by words with $F(v)<c+\omega$ form a finite set. This is stronger than counting choices for $g(b)$ in §2.

The possibility $F(v)\ge\tau$ includes saturation. A first move may be obtained from a word without a path returning to $d$. The first-move law gives no such return. It is precisely this distinction that prevents deducing finiteness of the generated gap from finiteness of the split points.

## 5. Status of the 2-huge argument

The previous selection produces a common countable order and permits the finite preparations for §3. The copying estimates and the bound (6) apply to that very order. They use no identification between different choices of answers and no left distributivity.

There is still no upper estimate on the order type of a whole generated gap from this proof of selection. Even $\omega^2$ is countable and exceeds $\omega\cdot L_i$ for every finite $i$. The rank decreases from the left operand, while a word representing a first move is built by following the right operands. The argument gives no bound on all such words.

The concrete remaining selection problem is to reserve one of the final copied intervals in §3 and keep it finite. Under (4) at the preceding split with $\mu=\omega$, (6) rules out accumulation by every word whose value at $v$ stays below the first limit. A further argument has to control the words that cross that limit, or obtain thinness by another method. I do not have that argument, so the fixed-order upper bound and the proposed separation from LT remain unproved.
