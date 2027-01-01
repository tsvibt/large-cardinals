> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/dd-enlargement-counterexample.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A counterexample to the delayed-deletion enlargement conjecture

December 25, 2026 · Research note

**The conjecture is false at width 16.** There is a complete board generated from a single starter $h$. No complete board containing it has a Laver-labeled subboard with starter $h$, at any table level. The obstruction uses only two masks in the original board. The verification that they can coexist is a finite computer-assisted part of the proof. The argument excluding every labeling is mathematical.

This answers the enlargement question from *Can delayed deletion be separated from the Laver period principle?* It leaves the arithmetic implication $\mathrm{DD}\Rightarrow\mathrm{LT}$ open.

## 1. The two masks

Number positions starting at zero. A mask acts on a list by keeping certain positions, then closing up the list. Write a mask $a$ as the increasing list of the positions it keeps, and write $a(i)$ for entry $i$. At width $s$ every missing entry is $s$, including $a(s)=s$. Write $d(a)$ for the first deleted position, or $s$ if nothing is deleted.

A DD answer $c$ to an ordered pair $(a,b)$ must satisfy

$$
c\circ a=a\circ b,\qquad d(c)=a(d(b)).
$$

A complete board contains an answer to each of its ordered pairs. Our width-16 board contains

$$
\begin{aligned}
h&=(1,2,4,8),\\
x&=(8,9,10,12,14,15).
\end{aligned}
$$

The starter $h$ survives three passes, since its orbit from 0 is $0,1,2,8,16$.

**Gap obstruction.** No complete board containing $x$ can contain any mask $b$ for which

$$
b(2)=4,\qquad b(3)=5.
$$

Indeed, an answer $c$ to $(x,b)$ would have to satisfy

$$
\begin{aligned}
c(10)&=c(x(2))=x(b(2))=x(4)=14,\\
c(12)&=c(x(3))=x(b(3))=x(5)=15.
\end{aligned}
$$

There is no possible integer $c(11)$ strictly between 14 and 15. Even the composition equation alone is impossible.

The construction was motivated by this general constraint. If $a(b(j))$ is visible, then for $i<j$ the existence of a response requires

$$
a(b(j))-a(b(i))\ \ge\ a(j)-a(i).
$$

I looked for two neighboring inputs at which a required Laver row would violate this inequality on an auxiliary mask, while the board could still supply all its ordinary DD answers.

## 2. Why any labeling forces the forbidden mask

For completeness, the labeling convention allows both multiple tags per mask and multiple masks per tag. At level $m$, put $N=2^m$, and use row numbers $1,\ldots,N$ with $N$ representing zero. Let $*$ be the classical Laver operation. A labeling is a relation $R$ on tags and masks such that

1. $(1,h)\in R$.
2. Given $(i,a),(j,b)\in R$, some DD answer $c$ to $(a,b)$ satisfies $(i*j,c)\in R$.
3. Only the identity mask can have tag $N$.

The relation may ignore any masks it wishes apart from the starter. In particular it need not tag $x$.

We use the following facts about the classical tables. Let $v$ be the two-adic valuation with $v(N)=m$, and set $J_i(q)=v(i*2^q)$ for $0\le q\le m$. Then

$$
v(i*j)=J_i(v(j)).
$$

The action $J_i$ fixes every $q<v(i)$ and strictly raises $v(i)\le q<m$. The tables project by reduction modulo powers of two. These facts follow from the period and projection laws. See [Boyang Hu, *Classical Laver tables and the Wholeness Axiom*, §3, especially §3.1](https://hexagonmath.org/pdf/2612.03816v1#page=7). They hold at individual finite levels, with no assumption that the periods are unbounded.

### First-deletion positions are rigid

All tags occur because $i*1=i+1$ cyclically. If $v(i)\le v(j)$ and $(i,a),(j,b)\in R$, then $d(a)\le d(b)$. Otherwise $a$ fixes $d(b)<s$. Repeatedly use $(i,a)$ on the left, starting with $(j,b)$ on the right and using each tagged answer as the next right operand. The first deletion remains $d(b)$ by the DD rule. The valuation increases until it reaches $m$, contradicting condition 3.

In particular equal valuations give equal first deletions. There is a nondecreasing $\phi$ with

$$
\phi(0)=0,\qquad \phi(m)=s,\qquad
d(a)=\phi(v(i))\quad\text{for }(i,a)\in R.
$$

Pairing $(i,a)$ with any tag of valuation $q$ gives

$$
a(\phi(q))=\phi(J_i(q)).\qquad (1)
$$

If $q<q'$ and $\phi(q)=\phi(q')<s$, a mask tagged by a row of valuation $q'$ fixes the common position by (1) at $q$ and moves it by its first deletion at $q'$. Hence $\phi$ is strictly increasing until it reaches $s$.

### The first nine positions cannot be changed

The only numerical table data needed are the following level-nine entries. The accompanying Python verifier calculates them by the defining recurrence.

| Row $i$ | $i*1$ | $i*2$ | $i*4$ | $i*8$ | Valuations |
|---|---:|---:|---:|---:|---|
| 1 | 2 | 12 | 240 | 256 | $1,2,4,8$ |
| 12 | 13 | 14 | 464 | 480 | $0,1,4,5$ |

At any higher level those valuations are unchanged. At a lower level they are truncated to $m$, for available inputs and with the row projected.

Let $r$ be the first index with $\phi(r)=s$. By (1) for $h$, each successive visible output in the following argument forces the corresponding index to be strictly below $r$ and thus below or within the available table range.

- $h(0)=1$ forces $\phi(1)=1$ and $r>1$.
- $h(1)=2$ forces $\phi(2)=2$ and $r>2$.
- $h(2)=4$ forces $r>4$ and $\phi(4)=4$. Strict increase gives $\phi(3)=3$.
- $h(3)=8$ forces $r>8$ and $\phi(8)=8$.

For example, if $m\le8$ at the last step, the valuation there would be $m$, giving the end marker instead of 8. Thus $m\ge9$, and strict increase between 0 and 8 forces $\phi(q)=q$ for $0\le q\le8$.

Now take **any mask $b$ with tag 12**. The second row of the displayed calculation, together with (1), implies

$$
b(2)=\phi(4)=4,\qquad b(3)=\phi(5)=5.
$$

Section 1 rules this out in any complete board containing $x$. This proves the obstruction simultaneously at all levels.

Even an enlargement that appends new positions on the right while preserving the two old masks as prefixes faces the same contradiction. Every value used above is already visible on the original sixteen positions.

## 3. A finite certificate that the two masks coexist

Here is a short generator for the board. Start with $h$. For every ordered pair of masks already present, add the legal answer with the smallest integer code, with one exception:

$$
\text{for }a=(0,8),\ b=(1),\quad\text{use }c=x.
$$

The code of a mask $a$ is $\sum_{p\in a}2^p$. The exception is legal. The two passes keep just item 8, and $x$ starts deleting at 0, keeps item 8 first and has no ninth kept item. In integer notation this is the answer $55040$ to $(257,2)$. The starter has code $278$.

The simultaneous rounds give the successive sizes

$$
1,\ 2,\ 4,\ 11,\ 30,\ 64,\ 117,\ 155,\ 365,\ 413,\ 459,\ 469.
$$

The next round adds nothing. Both implementations verify closure, including the required first deletions, for all $469^2=219{,}961$ ordered pairs. They produce identical sets of masks.

One can also reach $x$ before completing the board by the following short sequence of valid challenges. Entries are integer codes.

| Left | Right | Answer |
|---:|---:|---:|
| 278 | 278 | 21 |
| 21 | 278 | 28 |
| 28 | 278 | 27 |
| 278 | 27 | 271 |
| 21 | 21 | 19 |
| 19 | 21 | 17 |
| 271 | 17 | 257 |
| 19 | 19 | 15 |
| 19 | 278 | 18 |
| 15 | 18 | 2 |
| 257 | 2 | 55040 |

The certificate below can be checked directly, without using this generation history. A mask integer is $256u+v$. For each of the five pairs of lists take all combinations of its $u$ and $v$ values. The five pieces contain $80+288+80+14+7=469$ masks.


```python
rectangles = [
    ([0],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 47, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 79, 80, 95, 96, 111, 112, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 139, 140, 143, 144, 159, 160, 175, 176, 191, 192, 207, 240, 255]),
    ([1, 2, 4, 8, 16, 32, 64, 128],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 16, 17, 22, 31, 32, 47, 48, 63, 64, 79, 80, 95, 96, 111, 112, 127, 128, 143, 176, 191, 192, 207, 240, 255]),
    ([3, 5, 6, 7, 9, 10, 11, 12, 17, 18, 19, 20, 33, 34, 35, 36, 48, 65, 66, 67, 68, 69, 70, 71, 72, 76, 80, 84, 129, 130, 131, 132, 133, 134, 135, 136, 140, 144, 148, 192],
     [0, 255]),
    ([15, 31, 47, 51, 63, 75, 79, 115, 127, 139, 143, 179, 191, 255],
     [255]),
    ([23, 39, 83, 87, 147, 151, 215],
     [0]),
]
B = {256*u + v for U,V in rectangles for u in U for v in V}
assert len(B) == 469 and {278,55040} <= B

def kept(a):
    return [j for j in range(16) if (a >> j) & 1]

def run(a,b):
    return tuple(x for j,x in enumerate(kept(a)) if (b >> j) & 1)

def first_loss(a):
    return min(set(range(16)) - set(kept(a)), default=16)

for a in B:
    offers = {(run(c,a),first_loss(c)) for c in B}
    for b in B:
        y = run(a,b)
        p = min(set(kept(a)) - set(y), default=16)
        assert (y,p) in offers
```

Thus a complete board containing $h$ and $x$ exists. It has a maximal complete extension because there are only finitely many masks. Every such maximal extension fails the stated labeling property for the starter $h$. This disproves the enlargement conjecture.

## 4. Scope and verification

The obstruction uses an extra mask $x$ which the proposed enlargement had to tolerate, even if the labeled subboard left it out. A different board with the very same starter can avoid $x$. For example, take the level-nine classical masks, extend them with zeros to width 16 and include the width-16 identity. One can tag the zero-extended nonidentity rows by their classical indices and use the full identity for tag 512. The classical answer equations remain valid because the old end marker becomes the new one, and the full identity handles the zero tag. Consequently the example leaves open the **replacement** question, where one is allowed to discard masks before trying to complete the board.

In particular, this does not show that the least width for any survival time differs from the classical minimum, or that DD is strictly weaker than LT. It does show why a proof based on retaining arbitrary existing masks faces a problem. The obstruction is the spacing between four specified entries of one additional mask.

The Python file constructs the board by filling free ranks in increasing order and rechecks each pair by literal list filtering. The C++ file independently scans all $65{,}536$ choices of answer for each possible left operand on the board and selects the smallest code satisfying the two tests, with the stated exception. It prints the sorted mask codes. Both implementations check the final gap obstruction. The printed-data check in §3 is sufficient by itself for the board's existence. The mathematical proof in §2 handles all table levels.


These commands run the two standalone verifiers in the same folder.

```sh
python3 verify-dd16.py
g++ -O3 -std=c++17 dd16-independent.cpp -o dd16-check
./dd16-check
```
