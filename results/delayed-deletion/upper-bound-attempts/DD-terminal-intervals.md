> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-terminal-intervals.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Delayed deletion with infinitely many possible last outputs

Research note · 25 December 2026

**Main result.** In a ranked finite-test construction it suffices to bound the number of possible first images of $h(0)$ that can themselves be moved visibly. All the other first images can be discarded or replaced by finite intervals. With one final interval of such points, there is a second argument dispensing with ranks under a condition on insertions between prescribed outputs. In particular this works when each action has at most two moved outputs in the final interval.

These criteria permit infinitely many first images even **after** clipping just above the last required pass. Section 4 gives an example. Section 5 rules out meeting the ranked criterion by a class of uniform restrictions on the Silver-indiscernible construction. Section 6 improves the independent finite-tower estimate.

**The strength question remains open here.** I have no proof from a fixed order of hugeness and no separation from the Laver period principle LT. The results below concern the extraction step and the precise obstruction for one source of actions.

## 1. Setup and the smaller set to count

Use an ordinal interval with least point $o$ and greatest point $s$. Positions below $s$ are visible. A mask is strictly increasing until it reaches $s$, then constant there, and fixes $s$. It is extensive. Write $d(a)$ for its first moved point, defaulting to $s$. Use $ab=a\circ b$. A family passes finite tests if, for every pair $a,b$ and every finite set of inputs $F$, it supplies a label $c$ with

$$
d(c)=a(d(b)),\qquad c(a(x))=a(b(x))\quad(x\in F). \tag{1}
$$

Labels may have the same action. In the ranked version, for nonidentity $a$ and nonidentity answer $c$ require $\rho(c)<\rho(a)$, with ordinal ranks. We can handle the identity separately. DD at $k$ asks for a **finite** complete family on a finite interval with a starter $h$ such that $d(h)=o$ and $h^k(o)<s$. Completeness means the equations hold everywhere with one answer for each ordered pair.

Set $y=h(o)>o$, assumed visible. Put

$$
J_y=\{a(y):d(a)=y,\ a(y)<s\},\qquad X=\{o,y,s\}\cup J_y.
$$

As in [the fixed-starter note, §6](DD-fixed-starter.md), retain the labels with $d(a),a(o)\in X$. Include the identity. Even for infinite $X$, the retained labels preserve $X$ and pass finite tests on it, with their original ranks if present.

Here are the details. For $a,b$ fixing everything below $y$, testing at $y$ gives $ab(y)=c(a(y))$. If $a(y)=y$ this is in $X$. Otherwise $d(c)\ge a(y)>y$, so the next test, for $(c,a)$ at $y$, expresses the same value as $e(y)$ with $d(e)\ge y$. Thus every such $a$ preserves $X$. For a retained bottom move $b$, first test $(b,h)$ at $o$ to see that $b(y)$ is obtained by applying an action fixing below $y$ to $b(o)$. Next test $(b,a)$ at $y$ to get $b(a(y))\in X$. These cover $X$. In a general test for two retained labels add $o$ to the list. Then $d(c)\in X$, and either $c(o)=a(b(o))$ if $a$ fixes $o$, or $c$ fixes $o$. The answer is retained.

On the restricted order call a position **active** if some retained action moves it to another visible point. Write

$$
M=\{x\in X:\exists a\quad x<a(x)<s\},\qquad m=|M|. \tag{2}
$$

A nonactive visible position is called passive. At such a point an action can only fix it or send it to the marker. A cut $P_p$ fixes inputs below $p$ and sends the rest to the marker. The identity is $P_s$.

For the remainder, all actions and tests are on $X$ unless stated otherwise. A noncut action first moves an active point. **When $M$ is finite**, its moved visible inputs form an interval of consecutive active points starting there. Indeed once a point moves visibly, its immediate successor also moves or saturates by strict increase. Iterating this argument must reach saturation after finitely many steps because all these moved inputs lie in $M$. This avoids assuming that a general ordinal mask cannot return to fixing points at a limit. In particular no such action can pass across a passive **input** after starting to move. Its outputs can reach far beyond that interval.

## 2. The ranked theorem for an arbitrary arrangement of intervals

**Theorem 1.** Suppose (1) holds with ranks and $1\le m<\infty$ in (2). Then DD holds for every visible starter length. One bound for the width is

$$
m+(m+1)(m+1)^{N+1},\qquad N=m\binom{3m+1}{m}. \tag{3}
$$

Only the ranks for noncut answers to pairs of noncuts starting in the same consecutive run of active positions are needed after restriction. In particular it is sufficient that only finitely many members of $J_y$ can be moved visibly by any member of the original family. No bound on the total size or order type of $J_y$ is imposed.

### The finite data

Keep the $m$ active positions as individual marks. The passive positions occupy at most $m+1$ gaps, including possible end gaps. A type of a noncut consists of its first moved mark and the ordered list of its moved visible outputs. In this list record each active output exactly and each passive output by the gap it belongs to. Repetitions of a gap are allowed. There are at most $m$ entries. The starting mark and the length determine exactly which inputs supply those outputs, since the moved visible inputs are consecutive in their run. The rest of the rule is fixed by the definition of a mask.

The list is weakly increasing over $2m+1$ possible symbols. Summing over lengths from zero to $m$ gives $\binom{3m+1}{m}$ possibilities before multiplying by the choice of starting mark. Denote the number of realized types by $n\le N$.

For a pair of noncuts starting in the same run, the following information is determined by their types.

* Whether $p=a(d(b))$ is the marker, an active mark or a point in a specified passive gap. In the last case we also know its slot in the output list of $a$.
* For $x\ge d(b)$ with $a(x)$ visible, whether $ab(x)$ is visible. If visible it is either a fixed mark or a specified moved-output slot of $a$. In fact $b(x)>x$ lies beyond or at the common run start. If $b(x)$ leaves the run on the right, $a$ saturates there. If $b(x)<d(a)$ in the run, $a$ fixes it and the output is that exact active mark.

Thus the only variable prescribed output values are copied from the left operand. Inputs $x$ below $d(b)$ need no tests because the prescribed first move makes the equation automatic. Nor do saturated inputs of $a$. All remaining inputs lie in the common run, so testing on that finite run suffices.

Whenever $x\ge d(b)$ and $ab(x)$ is visible we have $a(x)<ab(x)$. Therefore the required input $a(x)$ of the answer is **active**. If $a(x)$ is passive and visible, the answer has to saturate there. In particular an answer starting at a passive point is just the cut at that point. For other passive inputs, the comparisons to a noncut answer's starting mark and its moved input run do not depend on the exact passive coordinate.

### Ordering the types and replacing the gaps

For each type take a representative of least ordinal rank. For every same-run challenge type, use its representative as challenger and record a successful answer to the finite test above. Record a cut as such. For a noncut, record its type and the matching of its forced passive slots to the left operand's slots. The least rank of this answer type is strictly smaller than the least rank of the left type. Consequently we can assign integer heights from 1 through $n$ with every recorded noncut transition going to a strictly smaller height.

Replace each nonempty passive gap by a finite interval with endpoint boundaries at coordinates $0$ and $(m+1)^{n+1}$, the coordinates strictly between them available. Leave empty gaps empty. Realize each type of height $r$ in **all** ways in which successive occupied coordinates in any one gap, including the two boundaries, have distance at least $(m+1)^r$. There is space for up to $m$ slots, and every type is realized. Include every cut on this finite order.

Take a recorded answer of lower height $r'<r$. In each gap, assign its required slots the actual coordinates they copy from the left operand. They have the recorded order and are separated from each other and the boundaries by at least $(m+1)^r$. At most $m$ new slots have to fit in any one interval between them. Subdividing it with distances at least $(m+1)^{r'}$ is possible since $(m+1)^r\ge(m+1)(m+1)^{r'}$. Thus the answer has an allowed realization. All other tests are determined by the types, as checked above. For a recorded cut use the cut at the actual $a(d(b))$.

### Other pairs and the starter

For any pair with the left operand starting in an earlier run, $ab=a$ and the identity answers it. If $b$ starts in the earlier run, $ba=b$, and $ab$ answers $(a,b)$ since $(ab)a=a(ba)=ab$ and $d(ab)=d(b)=a(d(b))$.

Take the monoid generated by the finite realizations and the cuts. On the right a cut $P_i$ is answered by $P_{a(i)}$. On the left $P_i$ answers a challenge $b$ by using $P_i b$ if $d(b)<i$ and the identity otherwise. Thus all generator pairs have answers in the monoid. For a generator on the left and a word on the right, multiply the individual answers in order, using $d(uv)=\min(d(u),d(v))$. For a word on the left, transport by its rightmost generator first, then work leftwards. This proves completeness.

The points $o,h(o),\ldots,h^{k-1}(o)$ are all active. The final visible value is either another mark or a slot in one of the gaps. Hence every realization of the starter type retains all $k$ passes. Counting the marks and replaced gaps gives (3). $\square$

The least-rank step works here because the type retains all inputs on which the starter must keep moving. Taking a least-rank representative after clipping to the first $\omega$ points alone can lose the remaining passes. The bound does not depend on the original ordinal ranks.

## 3. One passive tail, without ranks

Suppose the first $n$ visible points form a finite initial segment $D$ containing $o$, and every point of the remaining visible tail $T$ is passive. Points of $D$ may also be passive. Renumber $D$ from zero.

**Theorem 2.** Assume finite tests without ranks. If no noncut action has three moved outputs

$$
u<v<w\quad\text{in }T\quad\text{with }[u,w)\text{ infinite}, \tag{4}
$$

then DD holds for every visible starter length. In particular, two arbitrary tail outputs per noncut suffice, including pairs separated by an infinite interval. The conclusion also holds when the whole tail has order type at most $\omega$.

There is a more local version. It suffices that the answers needed below can be chosen so that any new tail entry inserted **between** two consecutive prescribed tail entries is in a finite interval between them. There is no restriction on the gap below the first prescribed entry.

### Reduce a challenge to its forced data

Every noncut has a visible list of length at most $n$. The finite test on $D$ handles the whole equation between noncuts since a noncut on the left saturates on $T$. Allow all prefixes of these lists and all cuts as well. For pairs of noncut prefixes there are still full answers among the prefixes and cuts.

Indeed, let $a',b'$ be noncut prefixes of $a,b$. If $a'(d(b'))=s$, the identity works. Otherwise $a'(d(b'))=a(d(b))=p$, since the first moves of the noncut prefixes are unchanged. Put $q=|a'b'|$. For $i<q$ the old equation already gives $c(a'(i))=a'b'(i)$. If $p$ is in $T$, the old answer is the cut there. For $p\in D$ keep precisely the prefix of $c$ of length

$$
L=\max\big(\{p\}\cup\{a'(i)+1:i<q\}\big).
$$

Here indices are zero-based. Inputs $a'(i)$ for $i<d(b')$ are below $p$ and those for $d(b')\le i<q$ are active, hence in $D$. This length is available and at most $n$. It preserves the first move and every required visible output. The next input of $a'$ is at least $L$ or is saturated. When $p\in T$, all moved outputs required of the answer are invisible, so the cut works for the shortened lists as well. This proves the prefix claim. Condition (4) is inherited.

For any such pair take this shortest prefix of an answer, or a cut. For a noncut answer the demand now consists of finite data on $D$, together with a strictly increasing tuple of prescribed outputs in $T$. These tail values are taken from the left list. Prescribed values at fixed inputs below $p$ are in $D$. Tail inputs of the answer at or above $p$ automatically saturate. If there are no prescribed tail values, the trimmed noncut has no tail entries. Otherwise its last output is the last prescribed tail value. Thus no new value is needed above it.

There are only finitely many forms of demand after replacing the actual prescribed tail values by slots. For each realizable form and tuple choose one trimmed answer once and for all. Concretely when $p\in D$ record $p$ and, at each input in $D$ on which the answer is prescribed, the required value (a point of $D$, a numbered tail slot, or the marker). No prescribed input in $T$ can require a visible output then. The same choice works on every occurrence of that demand. We can make these choices for the full prefix family before selecting any finite subset.

### Why the closure is finite

Start with the tail values of $h$. Repeatedly apply all chosen rules whose prescribed tuple consists of values already present. Each stage adds finitely many values. A new value is of one of two kinds.

1. It is strictly below every member of a nonempty tuple of old values.
2. It is strictly between consecutive prescribed values $u<w$. In this case $[u,w)$ is finite by (4) applied to the answer, or by the local hypothesis.

If the closure is infinite, enumerate the values in order of introduction, breaking ties within a stage arbitrarily. Give each new value one parent. In case 1 take the most recently introduced member of its tuple. In case 2 take the upper endpoint $w$. In both cases children are strictly smaller ordinals than their parents.

A fixed parent has only finitely many children of the first kind. Only finitely many values were introduced up through its index in the enumeration, the tuple length is bounded, and the number of forms is finite. The rule was fixed for the entire demand. There are also only finitely many children of the second kind. An ordinal has only finitely many predecessors at finite distance below it, as seen by writing it as $\omega\xi+j$ with $j<\omega$.

We now have a finitely branching forest with finitely many roots and infinitely many vertices. An infinite branch would be a strictly descending sequence of ordinals. This proves finiteness.

Keep $D$, the resulting finite tail set and the marker. Use the noncut prefix actions whose tail entries all lie in the set. Each preserves the set of positions, and our choices answer their pairs, with cuts allowed. Include all cuts on the finite order and take the composition closure as in Theorem 1. The original starter and its orbit survive. $\square$

The local version identifies a specific obstacle for this proof. An inserted value strictly between two prescribed entries infinitely far apart may depend on the more recently created **lower** endpoint. Assigning it to that endpoint need not decrease the ordinal. Assigning it to the upper endpoint need not give finite branching. No claim of necessity for DD is made.

## 4. An example where clipping does not recover the old hypothesis

Here is a way to test that the last theorem really tolerates an infinite $J_y$ at the natural cutoff. It starts from a known finite board, so it supplies no new pass lengths.

Take a prefix-closed complete board of width $s_0$ with starter $H$ reaching $s_0-1$ on its last visible pass. Include all cuts and assume there is a mask taking $H(0)$ to $s_0-1$ as its first move. The width-five example $H=(1,2,4)$ works, using $(0,4)$ for the latter mask.

Double each of the first $s_0-1$ positions to a consecutive pair. Write $n=2(s_0-1)$. Use the passive tail $[n,\omega]$ and marker $\omega+1$. For each nonidentity base mask replace each output $j<s_0-1$ by $2j,2j+1$. If there is a final output $s_0-1$, replace it by **any** pair $u<v$ with $n\le u<v\le\omega+1$, omitting the second entry when it is the marker. Include all cuts $P_p$ for $n\le p\le\omega+1$. For the starter choose $u=\omega$, so its last visible pass lands at $\omega$ itself.

For two doubled masks use an answer at the original width. When the required first move is in the initial segment, double the answer and use the left mask's terminal pair if the product hits the final base output. Where the terminal pair is irrelevant any pair works. This follows by evaluating separately at the two copies of each input. A terminal output of the right operand is ignored by a nonidentity left operand. When the required first move is in the tail, use the cut at the actual first coordinate of the left mask's terminal pair. The original answer then cut at the last base position. An invisible first move uses the identity. For tail cuts on the left, truncating the right mask can remove both terminal entries, just the second, or neither. These are available by prefix closure and the optional marker. On the right the cut transport rule applies.

Here $y=2H(0)$, and $J_y$ contains every $u\in[n,\omega]$. All of these are passive, and there are at most two tail entries in a noncut. Restriction to $X$ can only delete initial points and retains the whole passive tail. Theorem 2 therefore applies even though the full one-point set remains infinite after clipping just above the last pass.

For a finite check I used the shortest, lexicographically first answer closure at width five from $(1,2,4)$, and at width nine from $(1,2,4,8)$. The second board contains $(1,2,8)$, which I used as its starter to hit the last base position. I checked prefix closure after adjoining prefixes and verified every pair of the resulting doubled boards for finite tails.

| Base width | Tail size | New width | Masks | Ordered pairs checked |
|---:|---:|---:|---:|---:|
| 5 | 2 | 10 | 49 | 2,401 |
| 5 | 4 | 12 | 128 | 16,384 |
| 5 | 6 | 14 | 251 | 63,001 |
| 9 | 2 | 18 | 187 | 34,969 |
| 9 | 4 | 20 | 434 | 188,356 |
| 9 | 6 | 22 | 821 | 674,041 |

The verification criterion for each fixed left mask $a$ was inclusion of every $(a(d(b)),ab)$ in the set of pairs $(d(c),ca)$ from the constructed family. The argument for the infinite tail is separate from these checks.

## 5. A restriction on thinning the Silver construction

Write $I_\xi$ for the Silver indiscernibles of $L$ under $0^\#$. Use the usual fact that an order embedding of the indiscernibles induces an elementary self-map of $L$, and shifting the tail from $I_\nu$ onwards by one fixes ordinals below $I_\nu$. See [Martin, *Determinacy of Infinitely Long Games*, §3.4](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=169).

**Lemma.** Let $u=I_\nu$. Suppose $A$ is defined over $L$ by a formula with finitely many ordinal parameters below $u$ and finitely many Silver indiscernibles strictly above $u$. If $u\in A$ then $A\cap u$ is cofinal in $u$.

**Proof.** Fix $\beta<u$. Let $j$ shift the indiscernibles starting with $I_\nu$ one step, and $j'$ do the same starting at $I_{\nu+1}$. More precisely the index maps are the identity below the indicated start and $\xi\mapsto\xi+1$ from there on. They agree on all the defining parameters and on $\beta$. Write $A'$ for the predicate defined by the common shifted parameters. Applying $j'$ gives $u\in A'$. Hence there exists a member of $A'$ strictly between $\beta$ and $j(u)$. Reflect this assertion by $j$ to find a member of $A$ strictly between $\beta$ and $u$. $\square$

Now suppose a finite-test system has a starter with orbit $u_0<\cdots<u_k$ consisting of Silver indiscernibles, on the interval starting at $u_0$. Write $y=u_1$. All the $u_j$ for $2\le j\le k$ are in $J_y$ by the invariance proof in §1. For each $2\le j<k$, every member of $J_y$ below $u_j$ is active, since $h$ strictly raises it and has visible value even at $u_j$.

Consequently, if $J_y$ is defined over $L$ with parameters as in the lemma at **any** such $u_j$, there are cofinally many active points below $u_j$. This defeats both of the finite-active-set criteria. For a definition using only indiscernibles and ordinals below $u_2$, each of $u_2,\ldots,u_{k-1}$ must occur among the indiscernible parameters to escape this argument. When those points are named the lemma gives no contradiction. The conclusion concerns definitions of the **set of possible first images** itself. It does not assume that the individual embeddings are constructible.

### Application to the unrestricted virtual family

In [the earlier virtual construction, §6](DD-fixed-hugeness.md), the label family consists of elementary maps from $V_\gamma^L$ into some $V_\theta^L$ for limit $\theta\le\eta$, with a finite crossing of $\gamma$ on the critical orbit. Here $\gamma,\eta$ are later indiscernibles. Work externally with $V_\eta^L$ countable, as in that construction. The unrestricted $J_y$ is definable over $L$ from $y,\gamma,\eta$. One may clip with an additional parameter $u_k$ above $u_j$.

Indeed, for a proposed value $z$ ask in $L$ for a target height and a winning response strategy in the game of finite partial elementary maps. Prescribe the critical point $y$, the value $z$, the finite crossing at the outset, and fixation of ordinals below $y$ when requested. An actual outside map defeats any internal strategy for the requesting player. Otherwise the internally well-founded tree of legal replies to that strategy, with its ordinal rank, would acquire an infinite branch. The open game is determined in $L$. Conversely a winning response strategy gives an actual map by enumerating the source externally. For the countability and finite prescription argument see [Bagaria, Gitman and Schindler, Lemma 2.6 and Proposition 2.7](https://victoriagitman.github.io/files/GenericVopenkaPrinciples.pdf#page=6).

For $k\ge3$ the lemma thus applies at $u_2$. This explains why merely replacing the starter shift by one through successive indiscernibles does not provide the required finiteness in this unrestricted family. The same obstruction applies to any thinning with the same parameter restriction that still passes finite tests and retains the starter. It leaves open restrictions depending on the whole orbit or on external data.

## 6. A smaller finite-round bound

This section requires neither ordinal ranks nor the assumptions on passive points. Let $\mathcal F_0\subseteq\cdots\subseteq\mathcal F_t$ be a tower with full answers in the next stage to all pairs from the current stage. Let $h\in\mathcal F_0$ move $o$ and put $y=h(o)<s$. This time put $b_*=|J_y(\mathcal F_t)|$, counting **all** its members.

**Theorem 3.** A sufficient depth for a finite board retaining the starter passes is

$$
t\ \ge\ 3\sum_{b=0}^{b_*}1.968^{\,b+2}+4(b_*+1). \tag{5}
$$

The earlier bound used base $2$. One can take the smaller bound at each size. The asymptotic gain in the admissible coefficient of $\log_2 t$ is about $2.4\%$. This still requires logarithmic control.

### Counting families that can survive one further round

On $n$ visible positions let $B$ be a family in which every pair has an answer, possibly **outside** $B$. Then

$$
|B|\le 3\,(1.968)^n. \tag{6}
$$

For a mask $a$ write $g_i=a(i+1)-a(i)$ when both outputs are visible. If $b(i)=j>i$ and $b(i+1)=j+1$, any $a\in B$ with $j+1<|a|$ must satisfy $g_i\le g_j$. In fact the answer $c$ maps the two values at $i,i+1$ of $a$ to its values at $j,j+1$, so the gap cannot shrink.

Put $r=\lfloor 2n/5\rfloor$. For a mask $b$ draw the edges $i\to j$ just described with $j+1<r$. They form disjoint increasing paths since each index has at most one predecessor and one successor.

**Case 1.** Some $b\in B$ supplies at least $n/25$ edges. Sample $a$ uniformly from all masks by independent fair bits, continuing the bits indefinitely. Its successive positive gaps are independent with $\Pr(g_i=t)=2^{-t}$ for $t\ge1$. The probability of fewer than $r$ retained bits in the initial $n$ is at most $e^{-n/50}$. Indeed for the count $S$ one has $\mathbb E e^{t(n/2-S)}=\cosh(t/2)^n\le e^{nt^2/8}$, and Markov's inequality with $t=2/5$ gives the bound. Otherwise all edge tests apply, and we bound the probability of passing them in the unrestricted infinite bit sequence.

On a path with $\ell$ vertices, write the nondecreasing positive gaps as the first positive gap followed by successive nonnegative increments. Summing the independent geometric weights gives the probability of this event as
$$
2^{-\ell}\prod_{j=1}^{\ell}(1-2^{-j})^{-1}.
$$
This product has ratio $1/[2(1-2^{-\ell})]\le 2/3$ upon adjoining the $\ell$th vertex for $\ell\ge2$. Thus a path costs at most $(2/3)^{\ell-1}$. Distinct paths involve disjoint gaps, so the fraction of all masks in $B$ is at most
$$
e^{-n/50}+(2/3)^{n/25}\le 2(0.984)^n.
$$

**Case 2.** Every $b\in B$ supplies fewer than $n/25$ edges. In the first $r$ bits of a uniform mask, let $Z$ count adjacent pairs of ones following the first zero. These are exactly the edges, since before the first missing bit the image index equals the input index.

In $L$ independent fair bits the expected value of $2^{-\#11}$, counting overlaps, is at most $\lambda^{L-1}$ for $L\ge1$, where $\lambda=(3+\sqrt{17})/8$. Indeed it is
$$
\tfrac12(1,1)
\begin{pmatrix}1/2&1/2\\1/2&1/4\end{pmatrix}^{L-1}
\binom{1}{1},
$$
and $\lambda$ is the operator norm of this symmetric matrix. The bound $\lambda^{L-1}$ also holds for $L=0$. Conditioning on the first zero gives
$$
\mathbb E[2^{-Z}]\le 2^{-r}+\sum_{d=0}^{r-1}2^{-d-1}\lambda^{r-d-2}
\le \left(1+\frac1{\lambda(2\lambda-1)}\right)\lambda^r .
$$
The probability that $Z<n/25$ is at most $2^{n/25}$ times this expectation. Using $r\ge 2n/5-1$, the constant is less than 3 and the exponential base is $\lambda^{2/5}2^{1/25}<0.984$. This proves (6) in both cases after multiplying by $2^n$.

### Applying the count

Adjoin the identity throughout. During $p$ successive stages with constant $J_y$ of size $b$, the first $p-3$ stages, when available, restrict to nested families on $b+2$ visible positions. Indeed the first preservation calculation of §1 needs at most two later stages. Starting with a bottom move costs one more stage. The test retaining an answer takes just one step between usable stages. This is the constant-stretch argument of [the fixed-starter note, §6](DD-fixed-starter.md).

If two consecutive restricted families agree, they give the desired complete board. Otherwise the first $p-4$ usable families form a strictly increasing chain inside a family with answers one stage later. Its size is bounded by (6), so $p\le 3(1.968)^{b+2}+4$. This is automatic for $p\le4$ too. Summing these bounds over $0\le b\le b_*$ bounds the number of stages unless there is a complete board. There are $t+1$ stages, proving (5). $\square$

## 7. Remaining target

For a ranked virtual approach, a concrete sufficient statement is that, after allowing the whole finite orbit as parameters, the set

$$
\{z: \exists a,b\quad d(a)=y,\ a(y)=z,\ z<b(z)<s\}
$$

is finite in a family still satisfying (1) with decreasing ranks. One can use just retained $b$ in this display. No restriction is needed on the number of values that cannot move further. Section 5 shows why an orbit-independent definition of this family in $L$ faces a specific problem.

An alternative is a rank-free construction with a finite initial segment and one passive tail. For that route §3 identifies the remaining case of inserting a fresh value in an infinite interval between two prescribed outputs.

These are sufficient conditions. Neither has been obtained uniformly in $k$ from a theory known to be weaker than LT. In particular the finite checks and the improved counting estimate do not establish such a comparison.


## Appendix. Reproducing the finite checks

Run with Python 3 and assertions enabled.

```python
"""Reproduce the base boards and check Section 4. Python 3, standard library."""
from itertools import combinations


def first(a):
    return next((i for i, x in enumerate(a) if x != i), len(a))


def at(a, i, s):
    return a[i] if i < len(a) else s


def compose(a, b):
    return tuple(a[i] for i in b if i < len(a))


def check(board, s):
    for a in board:
        answers = {(first(c), compose(c, a)) for c in board}
        for b in board:
            assert (at(a, first(b), s), compose(a, b)) in answers


def base(s, starter):
    # For a fixed left operand, first occurrence gives the shortest,
    # then lexicographically first, answer.
    choices = [a for r in range(s + 1) for a in combinations(range(s), r)]
    board = {starter}
    tables = {}
    while True:
        more = set()
        for a in board:
            if a not in tables:
                tables[a] = {}
                for c in choices:
                    tables[a].setdefault((first(c), compose(c, a)), c)
            for b in board:
                more.add(tables[a][at(a, first(b), s), compose(a, b)])
        if more <= board:
            break
        board.update(more)
    board = {a[:j] for a in board for j in range(len(a) + 1)}
    check(board, s)
    return board


def doubled(board, s, t):
    n = 2 * (s - 1)
    result = {tuple(range(r)) for r in range(n, t + 1)}
    for a in board:
        if len(a) == s:
            continue
        low = tuple(2*j+i for j in a if j < s-1 for i in (0, 1))
        if a and a[-1] == s-1:
            for u, v in combinations(range(n, t + 1), 2):
                result.add(low + ((u, v) if v < t else (u,)))
        else:
            result.add(low)
    return result


for s, seed in [(5, (1, 2, 4)), (9, (1, 2, 4, 8))]:
    board = base(s, seed)
    h = (1, 2, s - 1)
    assert h in board and (0, s - 1) in board
    for m in [2, 4, 6]:
        n = 2*(s-1)
        t = n+m
        family = doubled(board, s, t)
        g = (2, 3, 4, 5, t-1)
        assert g in family and g[g[g[0]]] == t-1
        check(family, t)
        jumps = {a[2] for a in family if first(a) == 2 and len(a) > 2}
        assert set(range(n, t)) <= jumps
        assert all(len(a) <= n or first(a) == len(a) for a in family)
        print(s, m, t, len(family), len(family)**2)
```
