> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/orbit-split.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A forced split in a four-step orbit

*Research note, 23 December 2026. The argument below is a proposed combinatorial proof. It does not settle the unbounded implication.*

Let $N=2^{2^{2059}}$. I get the following result from just the two square conditions.

**Theorem.** Every four-step critical orbit $a<b<c<d<e$ below saturation satisfies $e-a\ge N$. In fact the same bound holds when two different maps witness the overlapping paths $(a,b,c,d)$ and $(b,c,d,e)$. Consequently the maximum-orbit conjecture is true at every ceiling $s\le N$.

The main step is a split of the interval from $d$ to $e$ using two maps with the **same** critical point $c$. It uses an off-orbit value of a square completion twice. It requires no equation relating different choices of completion. The subsequent count is an adaptation of Randall Dougherty's column argument [1, §2]. Dougherty's later sections obtain much larger bounds for the classical embedding setting. The issue here is which conclusions persist under only the square conditions.

## 1. Definitions and comparison

At level $s\ge1$ a map $f:[0,s]\to[0,s]$ fixes $s$ and is strictly increasing until it reaches $s$, where it stays. Its critical point $\operatorname{cr}(f)$ is the first moved point, with default $s$. An admissible family consists of such maps, with a witness $h$ in the family for every ordered pair $f,g$ in the family satisfying

$$
h\circ f=f\circ g,\qquad
\operatorname{cr}(h)= f(\operatorname{cr}(g)).
\tag{1}
$$

Write $f\triangleright g$ for any one such witness. Once named, a witness is kept fixed. A path $(x_0,\ldots,x_n)$ is a strictly increasing list below $s$ witnessed by a family member $g$ of critical point $x_0$ that maps each $x_i$ to $x_{i+1}$ for $i<n$. It has $n$ steps. A tail is a path, by taking $g\triangleright g$ and repeating. More generally, applying $f$ pointwise to any path yields a path whenever its final image is below $s$, by (1).

$P$ asserts that arbitrarily long paths starting at zero exist as $s$ and the family vary. Write $J_s(t)=v_s(1*_s 2^t)$, where $*_s$ is the classical Laver table on residues modulo $2^s$ and $v_s$ denotes the two-adic valuation capped at $s$, with $v_s(0)=s$. Write $\ell_s$ for the number of steps of $J_s$ from zero before saturation. The sharp comparison under investigation is

$$
\text{Every admissible path at level }s\text{ has length at most }\ell_s.
\tag{2}
$$

Classical rows acting on valuations satisfy (1) [2, §3.1]. Thus (2) would be sharp. It would imply $P\Rightarrow\mathrm{LT}$ since an $n$-step classical first-row orbit implies $J_s(n-1)<s$, so the period of that row is at least $2^n$. LT is unboundedness of those periods.

## 2. The split

Assume that $j$ witnesses $(a,b,c,d)$ and $r$ witnesses $(b,c,d,e)$. In the single-orbit case take $r=j\triangleright j$. Define

$$
g=r\triangleright j,\qquad q=g\triangleright j,\qquad R=q\triangleright g.
$$

Since $r$ fixes $a$, the square for $g$ gives

$$
g(a)=c,\qquad g(c)=d,\qquad g(d)=e.
$$

Set $v=g(b)$. Strict increase gives $c<v<d$. The square for $q$ now says

$$
\operatorname{cr}(q)=c,\qquad q(c)=v,\qquad q(v)=d,\qquad q(d)=e.
$$

Since $q$ fixes $a,b$, the square for $R$ gives

$$
R(a)=v,\qquad R(b)=d,\qquad R(v)=e.
$$

**Set $w=R(c)$.** The inequality $b<c<v$ forces $d<w<e$.

To use this particular point in two different squares put $K=R\triangleright j$ and $M=R\triangleright g$. Both have critical point $v$ and therefore fix $c$. Their values on the same two inputs are

| Map | at $v=R(a)$ | at $d=R(b)$ |
|---|---:|---:|
| $K$ | $R(b)=d$ | $R(c)=w$ |
| $M$ | $R(c)=w$ | $R(v)=e$ |

The last entry is $M(d)=e$. No value of $M(w)$ is needed. Transport the path $(c,v,d)$ witnessed by $q$ through these two maps. It gives

$$
\boxed{ H=K\triangleright q:\ c\mapsto d\mapsto w,\qquad
 I=M\triangleright q:\ c\mapsto w\mapsto e. }
\tag{3}
$$

Both triples start at the critical point. This is the extra link compared with directly using the tail $(c,d,e)$.

The result also identifies a limitation of simply repeating this construction. The first map satisfies $H(w)=K(e)>e$, since $K$ moves every point from $v$ through $e$ and $e<s$. It does not supply a path $(c,d,w,e)$.

## 3. The count

Say that a chain of length $m$ with prefix $p$ runs from $x_0$ to $x_m$ if $x_0<\cdots<x_m$ are above the nonempty increasing list $p$ and $(p,x_i,x_{i+1})$ is a path for each $i<m$. The witnesses can differ. A chain of length zero at one point needs no witnesses.

**Copying.** Suppose $(p,b,x_0)$ is a path, and a chain of length $m$ with prefix $(b)$ runs from $x_0$ to $x_m$. Then a chain of length $2^m$ with prefix $p$ runs from $b$ to $x_m$. Start with the given single link. Each witness for $(b,x_i,x_{i+1})$ fixes all of $p$ and copies the chain constructed so far onto the interval from $x_i$ to $x_{i+1}$. Append that copy. All images used are at most $x_{i+1}<s$.

Apply copying to (3) with $p=(a,b)$ and initial path $(a,b,c,d)$. It gives four links with prefix $(a,b)$ from $c$ to $e$. Explicitly the endpoints are $c,d,w,I(d),e$.

**Changing the prefix.** If $m$ links with prefix $(a,b)$ run from $c$ to $t$, and $(a,b,c)$ is a path, then $B(m)$ links with prefix $(b)$ run from $c$ to $t$, where

$$
B(0)=0,\qquad B(i+1)=B(i)+2^{B(i)}.
$$

Indeed, after processing $i$ links suppose the current endpoint is $x_i$ and the output length is $B(i)$. By copying with the initial path $(a,b,c)$ we have $2^{B(i)}$ links with prefix $(a)$ from $b$ to $x_i$. Apply the witness for $(a,b,x_i,x_{i+1})$ to those links. Their images have prefix $(b)$ and endpoints $x_i,x_{i+1}$. Appending gives the recurrence.

The four input links therefore give

$$
0\ \longrightarrow\ 1\ \longrightarrow\ 3\ \longrightarrow\ 11\
\longrightarrow\ 2059
$$

links in the successive counts with prefix $(b)$. Another application of copying gives $2^{2059}$ links with prefix $(a)$ from $b$ to $e$. Each link $(a,x,y)$ has $y-x\ge x-a$ by strict increase of its witness on $[a,x]$. The distance from $a$ at least doubles at every link. Consequently

$$
e-a\ \ge\ 2^{2^{2059}}(b-a)\ \ge\ 2^{2^{2059}}.
$$

With only the unsplit path $(c,d,e)$ the same calculation would start with two links, giving $B(2)=3$ and $2^{2^3}=256$.

**Comparison at bounded levels.** For one and two steps the least ceilings are 2 and 3 by strict increase. For three steps the point $v$ in §2 already follows from $j$ and $r=j\triangleright j$ using just $g(a)=c,g(c)=d$. Thus $d-a\ge4$, and the least ceiling is 5. Classical row 1 attains these minima. Its initial unsaturated lists at levels 2, 3 and 5 are $(1)$, $(1,2)$ and $(1,2,4)$, and those entries persist at higher levels by projection. For $s\le N$ the four-step bound rules out all longer paths as well. This proves (2) throughout that range.

## 4. Extension to all longer orbits

Here is the propagated bound. This is a convenient reindexing of [1, §2, Lemmas 2–6] with the stronger starting configuration from §2 above. Put $E(t)=2^t$, $B_0(t)=t$ and

$$
B_{r+1}(0)=0,\qquad
B_{r+1}(t+1)=B_{r+1}(t)+B_r(E(B_{r+1}(t))).
$$

In particular $B_1=B$ from §3. Define $G_0=E\circ E\circ B_1$ and $G_{r+1}=G_r\circ E\circ B_{r+2}$. For any $n\ge4$ and any $u_0<\cdots<u_n<s$ in which every consecutive quadruple is a path,

$$
\boxed{\quad u_n-u_0\ \ge\ (u_1-u_0)\,G_{n-4}(4).\quad}
\tag{4}
$$

The same proof without the split gives $G_{n-4}(2)$ in place of $G_{n-4}(4)$.

To verify this, suppose $z_0<\cdots<z_{r+2}=x_0$ have all consecutive quadruples witnessed. A chain of length $t$ with prefix $(z_r,z_{r+1})$ from $x_0$ to $x_t$ gives a chain of length $B_{r+1}(t)$ with prefix $(z_{r+1})$ and the same endpoints. At $r=0$ this is the change of prefix in §3, with the initial triple given by the first input link if $t>0$.

Induct on $r$. At $r>0$ process the links successively. Suppose $m=B_{r+1}(i)$ links with prefix $(z_{r+1})$ have reached $x_i$. By copying with $(z_{r-1},z_r,z_{r+1},x_0)$ we get $2^m$ links with prefix $(z_{r-1},z_r)$ from $z_{r+1}$ to $x_i$. Apply the induction hypothesis at $r-1$ to get $B_r(2^m)$ links with prefix $(z_r)$ on that interval. The witness for $(z_r,z_{r+1},x_i,x_{i+1})$ transports them to links with prefix $(z_{r+1})$ from $x_i$ to $x_{i+1}$. This proves the recurrence.

Now use the last five points of the original list in §2 and copy as in §3. This starts with four links with prefix $(u_{n-4},u_{n-3})$ from $u_{n-2}$ to $u_n$. Change the prefix as just proved. If the index $r=n-4$ is positive, copying gives the required input chain with prefix $(u_{r-1},u_r)$ for the next lower index. Continue down to zero and finish with the last two doublings of §3. This proves (4).

## 5. Why the comparison is still open in this argument

One tempting strengthening of (2) would give $f(i)\ge J_s(i)$ at every point whenever $f(0)=1$. Even a map agreeing with $J_s$ on its first two values can violate this.

At ceiling 8 take the family of masks

$$
\begin{gathered}
0,1,2,3,4,5,6,7,15,16,17,18,19,20,31,51,\\
63,64,65,66,67,68,69,70,79,80,84,115,127,198,255 .
\end{gathered}
$$

A mask lists its set-bit positions in increasing order, starting at position zero, and then repeats 8. The accompanying checker verifies all 961 pairs in (1). Mask 198 lists $(1,2,6,7)$, whereas the classical generator lists $(1,2,4)$ before saturation. Thus $f(3)=7<8=J_8(3)$. Input 3 lies on neither orbit from zero. Both orbits have three steps.

For the full implication, an estimate in terms of the actual classical tables is needed. For example it would suffice to find a provably total bound $A(n,s)$ and a provably unbounded nondecreasing $b(n)$ such that any $n$-step witness at ceiling $s$ gives $\ell_{A(n,s)}\ge b(n)$. In (2) these would be $A(n,s)=s$ and $b(n)=n$. Formula (4) only bounds $s$ from below, without making such a comparison. In particular the recurrences used there are themselves provably total in PA by induction on their index and argument. Their rapid growth alone cannot supply the desired reflection principle.

## Verification and sources

Run `python orbit_split.py` with Python 3.10 or later and assertions enabled. The symbolic check starts from just the two overlapping paths, tracks known values by (1), and introduces an intermediate point only between known ordered images. It also checks the finite counterexample and the exponent calculation. It does not formalize the induction or the global conjecture.

1. Randall Dougherty, [Critical points in an algebra of elementary embeddings](https://arxiv.org/abs/math/9205202), especially §2 and the beginning of §4. The transfer of the split to square families is my argument here. I have not established priority.
2. Boyang Hu, [Classical Laver tables and the Wholeness Axiom](https://hexagonmath.org/pdf/2612.03816v1), §3.1, especially (3.2)–(3.5).
