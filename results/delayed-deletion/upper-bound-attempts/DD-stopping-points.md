> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-stopping-points.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Delayed deletion via stopping points

Research note · 25 December 2026

**Main result.** It suffices to bound where masks stop, even if we only count masks with the same first entry as the starter. For a starter with one spare pass, it is enough to count stops before the last required orbit point, including that point. The argument works on an arbitrary well-order with answers to finite tests. It uses finite crossing of the individual masks and needs no rank, coherence of answers, or control over the other masks' lengths.

A related argument dispenses with finite crossing by counting how many ways a mask can first disagree with the starter on finite samples. I also give a direct projection preserving the last pass for equally spaced infinite blocks.

**Status.** I have not proved DD from a weaker large-cardinal hypothesis. The original virtual family has infinitely many of the relevant stopping points even after any fixed finite part of the early orbit is prescribed. Section 6 describes the remaining construction problem.

## 1. Setup

Use a well-order with least element $o$ and last element $s$, the invisible marker. A mask $a$ fixes $s$, is strictly increasing while visible, and is constant at $s$ once it reaches $s$. Such maps are extensive. Put
$$
d(a)=\min\{x:a(x)\ne x\},\qquad
\ell(a)=\min\{x:a(x)=s\},
$$
with $d(1)=s$ for the identity. The cut $P_t$ fixes positions below $t$ and sends everything else to $s$. The noncuts are exactly those with $d(a)<\ell(a)$. Write $ab=a\circ b$.

A family passes **finite tests** if for any two labels $a,b$ and finite input set $E$ some label $c$ satisfies
$$
d(c)=a(d(b)),\qquad c(a(x))=a(b(x))\quad(x\in E). \tag{1}
$$
A label can carry more information than its action. Different tests can have different answers. Adjoin the identity if necessary. We say a nonidentity label **crosses** if $a^n(d(a))=s$ for some finite $n$. This implies $a(x)>x$ at every visible $x\ge d(a)$, since a fixed point there would bound the critical orbit. Also $a^n=P_{d(a)}$.

Write $u_i=h^i(o)$ for the orbit of a starter $h$ with $d(h)=o$. The desired $\mathrm{DD}(k)$ asks for $u_k<s$ on a finite order with a finite family answering every pair everywhere.

Let $C$ consist of the visible first moves of all labels. By the first part of (1), $a(C)\subseteq C\cup\{s\}$ for every label, and every visible $u_i$ belongs to $C$. If $C\cap[o,u_k]$ is finite, then $\mathrm{DD}(k)$ follows. Retain exactly those positions and a new marker, clipping everything larger to the marker. First moves clip correctly because the original first moves are among the retained positions or above the clip. Extensivity preserves products under clipping. Test on the entire finite set, renumber, and forget duplicate actions.

## 2. Products on finite tests

**Lemma 1.** If each nonidentity label crosses, each finite word of labels can be matched on any finite input list by a single label with the same first move. The resulting label can depend on the list.

For two factors let $F=ab$, $p=\min(d(a),d(b))=d(F)$. If $F$ is the identity the assertion is immediate. Otherwise one factor with first move $p$ crosses and $F$ dominates it pointwise. Thus the list
$$
p=p_0<p_1<\cdots<p_N=s,\qquad p_{i+1}=F(p_i)
$$
is finite. Add it to the requested tests.

Rotate the current pair $(A,B)$ to $(D,A)$ using (1), always on this same enlarged list. Its product continues to agree with $F$ there. The minimum of the first moves stays $p$ since
$$
\min(A(d(B)),d(A))=\min(d(B),d(A)).
$$
If both first moves equal $p$, one rotation makes one of them bigger or yields the identity. Once the larger one is $z>p$, a rotation with the smaller one on the left replaces $z$ by $A(z)>z$. A rotation with the larger one on the left swaps the roles and keeps $z$. We need a reason the increases cannot accumulate below the marker.

Consider a pair with the larger first move $z$ on the left and $z>p_i$. In its rotation the new low factor $D$ satisfies
$$
D(p_i)=D(A(p_i))=F(p_i)=p_{i+1}.
$$
The following rotation gives high first move $D(z)$, which exceeds $p_{i+1}$ if visible, and otherwise is the marker. If $p_{i+1}=s$, it must be the marker. Starting with $i=0$, finitely many rotations therefore give an identity factor. Its neighbor is the required label.

For a longer word first match the right subword on the requested inputs. Combine its representative with the remaining left factor by the two-factor result. The formula for the minimum preserves the first move. $\square$

This is a pointwise approximation statement. It does not identify a single label for all inputs on an infinite order. On a finite order it proves product closure.

**Alternative assumption.** If answers to nonidentity pairs can be chosen with strictly decreasing ordinal rank from a nonidentity left operand to a nonidentity answer, the rotations terminate directly by rank descent. In that case product approximation needs no crossing. Using powers to obtain $P_y$ below still needs crossing at $y$, or a separate supply of approximations to that cut.

## 3. A single first entry suffices

**Theorem 2.** Let $k\ge1$ and $u_{k+1}<s$. Assume finite tests and finite crossing. Define
$$
L_h(k)=\{\ell(f):f(o)=u_1,\quad o<\ell(f)\le u_k\}.
$$
If this set has $n<\infty$ elements, there is a witness to $\mathrm{DD}(k)$ of width at most $n+1$.

**Proof.** Given a positive $y\in C$, choose a label $b$ with $d(b)=y$. A power of $b$ equals $P_y$. Lemma 1 therefore supplies labels matching $hP_y$ on any requested finite list.

Take any $o=x_0<x_1<\cdots<x_r\le u_k$ from $C$. For each $i=1,\ldots,r$ match $hP_{x_i}$ on $\{o,x_{i-1},x_i\}$. The resulting label $f_i$ has first entry $u_1$ and
$$
f_i(x_{i-1})=h(x_{i-1})\le u_{k+1}<s,\qquad f_i(x_i)=s.
$$
Its stopping point lies in $(x_{i-1},x_i]$. These intervals are disjoint, so $r\le n$. Now apply the finite restriction from §1. $\square$

In fact the proof only uses $h(x)<s$ for $x\in C$ strictly below $u_k$. The spare pass is a convenient sufficient hypothesis. In particular it is unnecessary when $u_k$ is the first invisible input of $h$.

**A local version.** For $0\le j<k$, fix any finite $E\subseteq[o,u_j]$ including $o$. In the interval $(u_j,u_k]$ count only the stopping points of labels agreeing with $h$ on $E$. The same bound holds for the number of first moves in that interval, by adding $E$ to every test. If these counts are finite with $k-j$ arbitrarily large, this suffices for DD. To see this, form $R_0=h$ and choose $R_{i+1}$ answering $(h,R_i)$ on the finite orbit list through the last needed pass. Induction gives $d(R_j)=u_j$ and $R_j(u_r)=u_{r+1}$ for $j\le r<k$. The labels fixing everything below $u_j$ pass finite tests among themselves. Restrict them to $C\cap[u_j,u_k]$ and the marker.

There is an even more local formulation. For any fixed finite list $E$ below the interval of interest, let $A$ consist of the stopping points of labels agreeing with $h$ on $E$. Every critical point $y$ in that interval, up to and including $u_k$, satisfies
$$
\forall x<y\quad A\cap(x,y]\ne\varnothing.
$$
Simply test at $x,y$ and on $E$. Consequently **if $A$ is finite locally, each such $y$ is itself in $A$**. At limit points an approximation from below is all the argument gives without the finiteness hypothesis.

### A sharper count of active positions

Call $x\in C$ active if some label $a$ has $x<a(x)<s$. Set
$$
L=\{\ell(a):d(a)<\ell(a)\}.
$$
For any active $x$ and any later $y\in C$, matching $aP_y$ at $x,y$ gives a noncut with length in $(x,y]$. Moreover $\ell(a)>x$. Thus if $L$ is finite, the map
$$
x\longmapsto\min\{t\in L:t>x\}
$$
is a strictly increasing injection from the active positions into $L$. In particular each half-open interval between consecutive stopping points, starting with $o$ as a left boundary, contains at most one active first move. The last interval contains none.

The same argument covers any selected set of first moves in a restricted family that still passes the tests. It improves a count by pairs consisting of a block and a mask length. The improvement comes from using powers of the label whose first move is the later point. Its length is irrelevant.

## 4. Two tests for disagreement and a rank criterion

There is a different way to separate the positions. It works **without crossing**. Let $y=d(b)$ and suppose $y<a(y)<s$. Take $c$ answering $(a,b)$ at $y$. Then
$$
d(c)=a(y)>y,\qquad c(a(y))=a(b(y))>a(y).
$$
For any finite list $F$ below $y$ take $e$ answering $(c,a)$ on $F\cup\{y\}$. Since $c$ fixes the inputs through $y$ and all $a(x)$ for $x<y$,
$$
e(x)=a(x)\quad(x\in F),\qquad e(y)>a(y). \tag{2}
$$
Only the two indicated transports are used.

In particular take $a=h$. On $[o,u_k]$ it moves every point and is visible if $u_{k+1}<s$. Given any finite increasing sample $o=x_0<x_1<\cdots<x_r\le u_k$ of first moves, each $x_i$ for $i>0$ can be the first disagreement with $h$ on the sample, in the upward direction, while keeping the first entry. A uniform finite bound on the number of such possible first disagreements over all finite samples is therefore enough. It suffices to bound this quantity for the answers obtained by (2).

**Rank version.** Suppose answers can be chosen with descending ordinal ranks from each nonidentity left label to the nonidentity answer. For a nonempty finite set $F$ containing $o$ in the displayed interval, let $r(F)$ be the minimum rank of a label matching $h$ on $F$. For any first move $y>\max F$ with $y\le u_k$,
$$
r(F)<r(F\cup\{y\}). \tag{3}
$$
Indeed take $a$ minimizing the right side and use (2). The two successive answers are nonidentity, the second because it still sends $o$ to $u_1$. Thus $r(F\cup\{y\})\ge r(F)+2$. If these minimum ranks take only $N$ different values then the width is at most $N$. If $\rho(h)$ itself is an integer $m$, the width is at most $1+\lfloor m/2\rfloor$.

The useful quantifier here is over the **least ranks of realizations of restrictions of one map**. The ranks of other labels can be unbounded. A single bound by an infinite ordinal does not suffice for this argument.

## 5. Keeping the last pass with equal blocks

Here we use all the noncut lengths. Suppose $L$ is finite and the blocks cut out by $L$ on $[o,s)$ all have the same order type $\theta$, where $\theta=1$ or $\theta$ is an infinite initial ordinal. Write these blocks as $I_0,\ldots,I_{m-1}$, with $m=|L|+1$, and give the marker index $m$. Assume finite tests and crossing as in Lemma 1.

**Theorem 3.** The family yields a finite complete board of width $m$ preserving every visible starter pass, with no spare pass needed.

**No splitting after the first move.** For any mask $a$, points $x<y$ of a single block with $x\ge d(a)$ have images in a single block, or both images are the marker. A split involving the marker violates the definition of $L$ unless $a$ is a cut, when the assertion is immediate. Otherwise a split would have
$$
a(x)<\ell(f)\le a(y)
$$
for a noncut $f$. Match $fa$ at $x,y$ by Lemma 1. Its representative sends $x$ to a visible value at least $a(x)>x$ and $y$ to the marker. This puts a noncut stopping point strictly inside the block, a contradiction.

For a noncut, every point at or above the first move that is still mapped visibly goes to a strictly later block. Indeed if the image stayed in the same block then all further iterates would stay there by the preceding paragraph. Every orbit starting at or above $d(a)$ must cross, by monotonicity.

**Projection.** For a noncut $a$, let $A(i)$ be the eventual block index of the images of points of $I_i$. Earlier blocks are fixed. In the block of $d(a)$ use the final segment starting at $d(a)$. Later blocks need no exception. This gives a genuine finite mask with first move the block of $d(a)$. To see strictness, each final segment in a visible input block has cardinality $\theta$ and embeds cofinally in its output block, since every bounded subset there has cardinality less than $\theta$. Thus later visible blocks must have strictly larger indices. The singleton case is immediate.

Keep these finite masks and add all finite cuts. To check two noncuts $a,b$, write $A,B$ for their projections and let $j$ be the block of $d(b)$. Then
$$
\operatorname{block}(a(d(b)))=A(j).
$$
The sole possible exception would be $d(b)<d(a)$ in the same block. Both are active first moves, excluded by §3.

If $A(j)=m$, $AB=A$ and the identity works. Otherwise, choose one sufficiently late $x_i\in I_i$ for each $i\ge j$. We can have $x_i\ge d(b)$ and both
$$
\operatorname{block}(a(x_i))=A(i),\qquad
\operatorname{block}(a(b(x_i)))=A(B(i)).
$$
For the second assertion, when $B(i)$ is visible the $b$-images are cofinal there. Test $(a,b)$ on those finitely many inputs. For the resulting $c$, all the $a(x_i)$ are at or above $d(c)=a(d(b))$. Hence the projection $D$ of $c$, or the cut at $A(j)$ if $c$ is a cut, satisfies $DA(i)=AB(i)$ for every $i\ge j$. Below $j$ the first-move rule already gives the identity needed for this equation. Consequently $DA=AB$ and $d(D)=A(j)$.

For completeness with the added cuts take the monoid generated by the projections and the cuts. Any right cut $P_i$ is answered by $P_{A(i)}$. A left cut $P_i$ uses $P_i B$ if $d(B)<i$, and the identity otherwise. For a generator on the left and a word on the right, multiply answers in order. For a word on the left, transport first by the rightmost factor and proceed leftwards. The first moves agree by the minimum formula. Thus every pair in the finite monoid has an answer. Finally $d(h)=o$ eliminates the exceptional initial segment in its first block, so the projected starter sends each actual orbit point's block to the next orbit point's block. $\square$

**Why the equal-size step matters.** On $[0,\omega\cdot4)$ take the identity, $P_0$, $P_{\omega\cdot2}$, the shift $a(x)=\omega\cdot2+x$ up to saturation, and its prefix $f=aP_\omega$. These five masks form a complete family. Products of two noncuts vanish, with answer $P_{\omega\cdot2}$. A noncut on the left and $P_0$ on the right also uses $P_{\omega\cdot2}$, while $P_{\omega\cdot2}$ on the right uses the identity. On the left $P_{\omega\cdot2}$ kills both noncuts. The remaining cut and identity cases are immediate. The two noncut stopping points are $\omega,\omega\cdot2$. The last block has room for the first two blocks together and the projection of $a$ would send them both to it. The counterexample is to this projection, not to finite extraction by other means.

### The condition can be realized at every finite witness width

For a converse, start with a genuine width-$m$ board. We can ensure every internal boundary is the length of some noncut. Adjoin all cuts and the masks $Q_{ij}$ fixing inputs below $i$, sending $i$ to $j>i$ visible, and stopping immediately afterwards. Take the monoid they generate together with the original board.

For $Q_{ij}$ on the right of $a$, use the atom sending $a(i)$ to $a(j)$ if both are visible, the cut at $a(i)$ if only the first is visible, and the identity otherwise. For $Q=Q_{ij}$ on the left of $b$, use the identity if $d(b)>i$, the cut at $j$ if $d(b)=i$, and $Qb$ if $d(b)<i$. In the last case $Qb$ saturates by $i$, so $(Qb)Q=Qb$. These checks include pairs of the new masks. The word argument above finishes the extension. Each length $1,\ldots,m-1$ now occurs.

Replace each position by a copy of $\omega$, sending $(i,n)$ to $(A(i),n)$ if $A(i)$ is visible, and saturating otherwise. This preserves all the equations and crossing. Its noncut lengths are exactly the internal block boundaries. Thus the least number of equal blocks in Theorem 3 at a specified pass count agrees with the least witness width, whenever either exists. This converse uses an already available finite witness. It does not produce new pass counts.

## 6. Application to the virtual construction

Consider the system of [DD-fixed-hugeness.md, §6](DD-fixed-hugeness.md). Under $0^\#$ write $I_\xi$ for the Silver indiscernibles of $L$. Use the starter induced by the index map $\xi\mapsto\omega+\xi$ on $[I_0,\gamma)$, with $u_i=I_{\omega\cdot i}$, $\gamma=u_{k+1}$ and $\eta=u_{k+2}$. The unrestricted labels come from elementary maps on $V_\gamma^L$ to limit ranks at most $\eta$, whose critical orbits cross $\gamma$ in finitely many steps. We take the finite-test property as in the earlier construction. For the indiscernible background see [Martin, §3.4](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=169).

Fix $j<k$ and **any** finite list $E\subseteq[I_0,u_j]$ containing $I_0$. Each
$$
y_n=I_{\omega\cdot j+n}\qquad(1\le n<\omega)
$$
is a first move. Indeed, on the indices fix those below $\omega\cdot j+n$ and use $\xi\mapsto\omega+\xi$ on the rest. The induced map fixes all ordinals below $y_n$, sends $\gamma$ to $\eta$, and crosses in finitely many steps from $y_n$. Thus its restriction belongs to the family.

For $n\ge2$, $h(y_{n-1})<\gamma$. Use the product lemma to match $hP_{y_n}$ on $E\cup\{y_{n-1},y_n\}$. The resulting labels agree with the full prescribed trace and have stopping points in the pairwise disjoint intervals
$$
(y_{n-1},y_n]\subset (u_j,u_{j+1}).
$$
Hence there are infinitely many stopping points **in every such interval**, even conditional on all earlier orbit values. Equation (3) also gives infinitely many different minimum ranks as the $y_n$ are added to the probes. The argument only needs the presence of those delayed index shifts and the two finite-test laws with crossing. It persists in any thinning retaining those shifts.

**What remains.** It would suffice to construct, from one fixed order of hugeness or another provably weaker source, arbitrarily long finite-test orbits for which a long stretch has only finitely many stopping points conditional on a fixed finite earlier trace. The unrestricted virtual system cannot provide that stretch. A thinning must actually remove first moves from the interior, or change the order of positions or the starter. Merely requiring an answer to agree with more initial values of the starter cannot fix this system.

The benchmark is [Hu, Theorem 18.1](https://hexagonmath.org/pdf/2612.03816v1), on LT and arithmetic reflection for ZFC with separate finite-order hugeness axioms. A proof of DD in that theory would use a fixed finite fragment and, assuming the theory consistent, would rule out a PA proof of DD implying LT by the second incompleteness theorem. The results above do not supply such a proof.

## Appendix. Finite checks

For each small starter the program chooses a shortest answer, breaking ties lexicographically, and closes under these choices. It checks every answer in (2), the separation of active positions by stopping points, product closure, extension by the one-entry moves and cuts, and the same counts after replacing each position by a triple. The last line uses the five-mask unequal-block example with finite blocks of lengths $3,3,6$.

| Starter | Width | Masks | Visible first moves | Active first moves | Noncut lengths |
|---|---:|---:|---:|---:|---:|
| $(1,2)$ | 3 | 8 | 3 | 2 | 2 |
| $(1,2,4)$ | 5 | 26 | 5 | 4 | 4 |
| $(1,2,4,8)$ | 9 | 116 | 9 | 8 | 8 |
| Unequal blocks | 12 | 5 | 2 | 1 | 2 |

The computations are illustrative. All general statements above use proofs independent of the code.

```python
from itertools import product
from functools import lru_cache
from collections import defaultdict

@lru_cache(None)
def d(a):
    return next((i for i,j in enumerate(a) if i!=j),len(a))

def val(a,i):
    return a[i] if i<len(a) else s

def mul(a,b):
    return tuple(a[i] for i in b if i<len(a))

def generated(h):
    U={tuple(i for i in range(s) if m>>i&1) for m in range(2**s)}
    B={h}
    cache={}
    while True:
        new=set()
        for a,b in product(B,repeat=2):
            key=(a,val(a,d(b)),mul(a,b))
            if key not in cache:
                cache[key]=min((c for c in U if (a,d(c),mul(c,a))==key),key=lambda c:(len(c),c))
            new.add(cache[key])
        if new<=B:return B
        B.update(new)

def answers(B):
    A={}
    for a in B:
        by=defaultdict(set)
        for c in B:
            by[d(c),mul(c,a)].add(c)
        for b in B:
            C=by[val(a,d(b)),mul(a,b)]
            assert C
            A[a,b]=C
    return A

def atoms():
    return {tuple(range(i))+(j,) for i in range(s) for j in range(i+1,s)}

def closure(B):
    C=B | atoms() | {tuple(range(i)) for i in range(s+1)}
    while True:
        new={mul(a,b) for a,b in product(C,repeat=2)}
        if new<=C: return C
        C.update(new)

def check(B):
    A=answers(B)
    D={d(b) for b in B if d(b)<s}
    L={len(a) for a in B if d(a)<len(a)}
    M={x for x in D if any(x<val(a,x)<s for a in B)}
    assert len(M)<=len(L)
    assert all(any(x<t<=y for t in L) for x in M for y in D if y>x)
    for a,b in product(B,repeat=2):
        y=d(b)
        if y>=len(a) or a[y]==y:continue
        for c in A[a,b]:
            for e in A[c,a]:
                assert e[:y]==a[:y] and val(e,y)>a[y]
    assert all(mul(a,b) in B for a,b in product(B,repeat=2))
    return len(B),len(D),len(M),len(L)

def lift(B,t):
    return {tuple(t*j+r for j in a for r in range(t)) for a in B}

for s,h in [(3,(1,2)),(5,(1,2,4)),(9,(1,2,4,8))]:
    G=generated(h)
    B=closure(G)
    totals=check(B)
    print(s,check(G),totals)
    assert len({len(a) for a in B if d(a)<len(a)})==s-1
    t=3
    s*=t
    assert check(lift(B,t))==totals
    print('tripled',s,check(lift(B,t)))
    s//=t
# Unequal blocks, finite analogue of the ordinal counterexample
s=12
U={tuple(range(s)),(),tuple(range(6)),tuple(range(6,12)),tuple(range(6,9))}
print('unequal',check(U))
```
