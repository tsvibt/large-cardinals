> **Provenance.** Imported 2026-12-31. Source: branch cardinals/busy-beaver-pi01, commit 548f066538cc, path jobs/2026-12-27-busy-beaver-pi01/laver_pair.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A 66-state binary machine for the Laver period inequality

**Result.** The machine below starts on a blank, two-way infinite tape. It halts exactly if some classical Laver table has a longer period in row 1 than in row 2. This is an implementation and a paper argument with bounded tests. **Independence is open here.** I have no lower bound on the strength of the inequality.

The [period question](https://mathoverflow.net/q/519793) is due to Dmitriy Volynkin. The calculation uses the reverse recurrence, moving mark and stack copying from [hzyhhzy’s 27-state period-32 machine](https://github.com/hzyhhzy/laver-table-results/blob/e293216d0d51591e1c216c9f0b91136f2c52d212/busy-beaver/q5-27/proof.md). The search below compares two rows, keeping a copy of the arguments on the tape and using the parity of the first argument to distinguish the two calls.

## The finite statement and the reduction

Write $W=2^n$, and use $1,\ldots,W$ with $W$ representing zero. Write $a*b$ for a product at width $W$. The last row is the identity, $a*0=W$, and for $a<W$ the recursion is

$$
a*(b+1)=(a*b)*(a+1).
$$

In row $a<W$ a period increases strictly from $a+1$ to $W$, has length at most $W-a$, and repeats. Each row period is a power of two. See [Dougherty and Jech, §3](https://arxiv.org/pdf/math/9209202#page=9). Write $p_n(a)$ for that length.

For example, at width 8 the first row repeats $(2,4,6,8)$ and the second repeats $(3,4,7,8)$. Both periods are 4.

Consider the existing question

$$
P:\qquad \forall n\ge1,\quad p_n(1)\le p_n(2).
$$

Because the two periods are powers of two, this says precisely that every zero in row 2 is a zero in row 1. At width 2 it holds by inspection. At width $W\ge4$ it suffices to check $1\le b<W/2$. Indeed, if $p_n(1)>p_n(2)$, then $p_n(1)\le W/2$ and column $b=p_n(2)$ witnesses failure.

For $q\ge2$ let $C(q)$ be the least power of two at least $q-1$ and $b(q)=C(q)+1-q$. Running $q$ from $W$ down to 2 visits every required column, since $q=W+1-b$ works for $1\le b<W/2$. Repetitions and visits to column zero do no harm.

The high-level algorithm is therefore

~~~text
for W = 4, 8, 16, ...:
    for Q = W, W-1, ..., 2:
        if Z(W-2, Q) == 0:
            if Z(W-1, Q) != 0:
                halt
~~~

### What would suffice for Busy Beaver

All the loops for a given width terminate by finite induction, as detailed below. The argument is intended to be formalizable in PA. I have not mechanized it. Suppose $P$ is true and ZFC cannot prove $P$. Then ZFC cannot prove any numerical upper bound $BB(66)\le B$ with a standard numeral $B$. Such a bound, together with a finite simulation through step $B$, would prove that this machine runs forever, hence $P$. Padding gives the same conclusion at every larger size.

A sufficient lower bound would be a proof over PA of $P\to\operatorname{Con}(\mathrm{ZFC})$, assuming consistency of ZFC and truth of $P$. It is **not** necessary to recover the whole unbounded-period theorem LT. In fact, no true $\Pi^0_1$ sentence $D$ can imply LT over PA given [Hu’s reflection theorem](https://github.com/Rogerhu12/laver-reflection). If it did, $\mathrm{PA}+D$ would prove $\Sigma^0_1$ reflection for PA. A contradiction from $\mathrm{PA}+D$ would yield a PA proof of $\neg D$, a $\Sigma^0_1$ sentence, so reflection together with $D$ proves $\operatorname{Con}(\mathrm{PA}+D)$, contrary to Gödel’s second theorem.

## Why one evaluator handles both rows

Use $Z(0,q)=q-1$ for $q\ge1$. For $p>0$, $q\ge2$, define

$$
Z(p,q)=
\begin{cases}
0 & b(q)=0,\\
Z(Z(p,q+1),p)&b(q)>0.
\end{cases}
$$

For $1\le p<W$ and $2\le q\le W+1$,

$$
Z(p,q)=W-((W-p)*b(q)),\qquad 0\le Z(p,q)<p.
$$

Induct lexicographically on $(p,b(q))$. The zero case is immediate. Otherwise $C(q+1)=C(q)$. The inner call gives $z=W-((W-p)*(b(q)-1))<p$. If $z=0$, the outer call gives $p-1$, exactly the complement of the identity row at column $W-p+1$. If $z>0$, then $p\ge2$ and the period of row $W-z$ is a power of two at most $z\le p-1$, hence divides both $C(p)$ and $W$. The outer call therefore uses the same column modulo that period as $W-p+1$. The successor recursion proves the formula, and the row bound gives the strict inequality. This also proves termination, including the case of a saved operand of length 1, which can meet only a zero active value.

## From tape to algorithm

State names here are the names before merging in the companion program. A block of length $r$ is $1^r$. Unshown tape is blank. There are two configurations to keep track of.

| Entry | Nonblank region including internal zeros | Head |
|---|---|---|
| `copy3` | $1^P0 1^Q$ | First bit of $Q$ |
| `run` at entry to a trial | $1^P0 1^Q00 1^P0 1^Q$ | First bit of the left copy |

In the first call $P=W-2$ is even. The second call, if needed, has $P=W-1$ odd. The right copy persists through the calculation.

**Preparing the frame.** At `copy1` or `copy3` the head is on the first bit of a source run. For each bit the machine leaves a temporary zero, crosses $k$ zeros leftward, prepends a bit to the destination run, crosses $k$ zeros rightward, restores the temporary zero to 1 and advances. The destination initially has length zero. An induction on the bits copied proves that the intervening cells and the original source are preserved. With $k=3$ the first pass copies $Q$ across the separator and $P$ and the two blank cells before $P$. The second copies $P$ across those two blank cells, the copied $Q$ and a further blank. State `which` distinguishes the passes by the bit after the source separator. It is blank after $Q$ and 1 after $P$. The scans then return to the leftmost block.

**Stack.** On the left of the double zero the active block is followed by pending nonempty blocks with single zero separators. The interpretation is a left fold of $Z$. An active zero has the head directly on its separator. State `pop` consumes the first bit of the next block to implement $Z(0,u)=u-1$. For a positive active block, `active` scans to its separator. In either case a second zero signals a root result. Otherwise the next block is a right operand $q$, and if the active value is positive then $q\ge2$.

**Testing the right operand.** The separator and first bit of $q$ become two guards set to 1. After $t$ of the other $q-1$ bits have been counted, exactly one of those $t$ bits is 1, at position $2^{1+\lfloor\log_2 t\rfloor}-t$. The head in `count` is on the next cell. Initially $t=1$. On reading a new 1, `seek` erases the old mark and `shift` looks left. If the mark was not first, the machine marks its predecessor and `back` clears the new bit. If it was first, the guard makes `reset` retain the new bit as the mark. These two cases give the formula for $t+1$. At the separator the last bit is marked exactly when $q-1$ is a power of two.

**Returning zero.** On a final mark, `test` keeps that bit. `eraseZeros` crosses the zeros to its left and erases the first guard it encounters. `eraseOnes` erases the remaining guard and the active block. State `return` scans right to the retained bit, erases it and enters `run` on the separator following $q$. This is the active zero with the old tail intact.

**Recursive call.** If the mark is earlier, `restore` and `leftward` restore all counted positions except the last, which stays blank. State `cut` clears the left guard. The local layout is now $1^p0 1^{q-1}0$ followed by the original separator and tail. The machine seeds a left copy with one bit. After $i$ transfers and before the next `move` scan, the layout is

$$
1^{i+1}0 1^{p-i}0 1^{q-1}0 1^i
$$

followed by the original separator and tail. Indeed `move` fills the separator after the remaining source and `take` erases its last bit. Then `send` fills the separator behind the middle block and `split` erases the preceding bit. Both separators have moved one place left. The return through `middle`, `seed`, `append` and `cross` grows the left copy by one. At $i=p$, `move` fills the separator of the empty source, `take` now fills the preceding zero, and `recede` erases the last bit of the seeded copy. This leaves $1^p0 1^{q+1}0 1^p$ before the tail, as required for $Z(Z(p,q+1),p)$. State `overp` restarts evaluation at the left. All transfers are finite, so the arithmetic induction also proves termination of each physical trial.

**Result and next trial.** A positive result is cleared before `locate` seeks the saved $P$. A zero result enters `zeroEven` at its first bit. The two parity scans have the following effects.

| Stored $P$ | Zero result | Positive result |
|---|---|---|
| Even | Prepend one bit to $P$ and repeat with the same $Q$ | Decrement $Q$ |
| Odd | Remove the first bit of $P$ and decrement $Q$ | Halt |

After decrement, `many` detects whether only one bit of $Q$ remains. If so, the layout is $1^P0 1$ with $P=W-2$. State `copy1` makes $1^P0 1^P0 1$. The marked branch of `wide` erases the singleton and fills both gaps, making $2P+2=2W-2$ ones. Another `copy1`, this time without a trailing singleton, makes two copies and extends the right one by two. This gives the new pair $(2W-2,2W)$. From blank, the two initial writes start the unmarked copy with $P=2$, giving $(2,4)$.

**State count.** The program has 75 names before merging. The identical scans `backP3` and `backQ` share a state. In each pair below the first name reads only 0 and the second reads only 1, so their transitions can share one state. Induction on time gives the same tape and head with the state renamed.

| Reads 0 | Reads 1 | Reason |
|---|---|---|
| start | last | Blank start and retained penultimate bit of $Q$ |
| s2 | drop | Second blank and final bit of $Q$ |
| addQ | remove | Empty separator and first bit of odd $P$ |
| fuse | recede | Gap before singleton and final bit of seeded copy |
| turnQ | split | Source separator and last bit of middle block |
| turnP | cut | Source separator and left guard |
| gap | first | Double zero and first right-operand bit |
| guard | count1 | Stack separator and second right-operand bit |

Thus $75-1-8=66$ working states remain. The only halt edge is state 57 reading 0.

## Reproduction

Run `python3 laver_pair.py --test` with Python 3.10 or later. The bounded tests compare 86,868 arithmetic cases with directly constructed tables through width 256, run 480 physical evaluations with both possible parities, and check 476 cases of the outer control flow with supplied results. The merged table reaches the first trial at widths 8, 16 and 32 after 1,568, 12,788 and 848,696 steps respectively. A separate simulation of the printed table reproduced these checkpoints. All 66 states were visited by step 1,568. The halt branch is exercised with synthetic inputs. These checks provide no evidence of independence.

## Binary transition table

The initial state is 1. State 0 is the external halt. Each instruction gives the write bit, direction and destination. The last column gives the name of one representative of each merged state.

~~~text
# state  read0  read1  name   (start 1, halt 0)
  1    1R2   1L66  start
  2    1L3    0L1  s2
  3   0R17    0L4  copy1
  4    0L5    1L4  copy1L1
  5    1R6    1L5  copy1L0
  6    0R7    1R6  copy1R1
  7    1R3    1R7  copy1R0
  8   0R23    0L9  copy3
  9   0L10    1L9  copy3L3
 10   0L11   1L10  copy3L2
 11   0L12   1L11  copy3L1
 12   1R13   1L12  copy3L0
 13   0R14   1R13  copy3R3
 14   0R15   1R14  copy3R2
 15   0R16   1R15  copy3R1
 16    1R8   1R16  copy3R0
 17   1L18   0L19  wide
 18   1L22   0R64  addQ
 19   1L20   0L30  fuse
 20   1L21   1L20  join
 21    0R3   1L21  backP1
 22    0R8   1L22  backQ
 23   0L24   1L26  which
 24   0L25   0L53  turnQ
 25   0L22   1L25  overQ
 26   0L27   0L47  turnP
 27   0L28   1L27  overP
 28   0L29   1R35  gap
 29   0L30   1L29  overq
 30   0R31   1L30  overp
 31   0R33   1R32  run
 32   0R34   1R32  active
 33   0R59   0R31  pop
 34   0L54   1L35  operand
 35   1R28   1R36  guard
 36   0L41   1L37  count
 37   0L37   0L38  seek
 38   1R39   1R40  shift
 39   0R39   0R36  back
 40   0R40   1R36  reset
 41   0L45   1L42  test
 42   0L42   0L43  eraseZeros
 43   0R44   0L43  eraseOnes
 44   0R44   0R31  return
 45   1L45   1L46  restore
 46   1L46   1L26  leftward
 47   0L48   1L47  seed
 48   1R49   1L48  append
 49   0R50   1R49  cross
 50   1L51   1R50  move
 51   1L19   0R52  take
 52   1L24   1R52  send
 53   0L47   1L53  middle
 54   0L55   0L55  positive
 55   0R56   0L55  clear
 56   0R56   1R57  locate
 57    0R0   1R58  posOdd
 58   0R65   1R57  posEven
 59   0L61   1R60  zeroEven
 60   0L62   1R59  zeroOdd
 61   1R63   1L61  grow
 62   0R18   1L62  shrink
 63    0R8   1R63  toQ
 64   0R65   1R64  toDec
 65    0L2   1R65  dec
 66   0L21   1L22  many
~~~
