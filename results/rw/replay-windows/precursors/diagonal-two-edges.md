> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/diagonal-two-edges.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: open. Changes at import: none. Not peer reviewed.

# Two edges in the diagonal tree game

Research draft · follows `diagonal-deadlines.md` and `diagonal-restart.md`

Let $P_2$ be the unchanged numerical question with each tree a single path of length at most two. Both lists may depend on the input word. The subscript counts edges.

* **Lower bound.** Even reading just the first two input digits, the least universal size, when it exists, exceeds $D(k)$ below. This rules out every elementary bound. The earlier proof of much larger growth for unrestricted trees used branching and long paths. The construction here fits in two edges, with a late decision transmitted through one map entry.
* **ZFC reduction.** Failure at all sizes for some fixed $k$ would give one infinite rule with the following property at every positive digit $n$. Somewhere on the board one list exposes two edges through a common finite cut on **every** word starting below $n$, but has a bare root at a bounded word starting at $n$. The other list has height one at zero and no bare root on any bounded word starting at or below $n$. The play and the orientation may vary with $n$. Section 4 gives the stronger strategy statement.
* **Status.** The construction proving the numerical lower bound belongs to a ZFC-provable fragment. The general two-edge question is open in this draft. The new argument does not establish independence.

## 1. The game

Fix $2\le k<N$. Digits are $0,\ldots,N$. A word has $N$ digits indexed from 0. A tree is a prefix-closed set of digit strings of length at most $N$, containing the empty string. Write
$$
 |s|_*=\max(\{|s|\}\cup\{s_j:j<|s|\}).
$$
Thus a test through $m$ sees source nodes of length at most $m$ with labels at most $m$. Target labels may be larger.

**Public game.** Blue and Red alternate bits, Blue first, for $4N^2$ pairs of bits. A rule assigns to each completed play $x$ two lists of trees, written $T_i(x,u)$ with side $i=0,1$ and word $u$. For a nonempty node $s$ put $d=|s|_*$, $b=\max(d,|u{\upharpoonright}d|_*)$. Membership of $s$ may use only the first $d$ digits of $u$ and the first $4b^2$ bit pairs of $x$. The square gives room to write a finite array of bits. The timing convention ensures boards at different sizes restrict to one another. No effectiveness condition is imposed on an individual finite table.

**Reply.** At play $x$ on side $i$, the input word $w$ names the opposing tree. A proposed reply $R=(u,f)$ consists of a word and a digit $f(s)$ for every nonempty node address, whether used or unused. Write
$$
 f^*(s)=(f(s{\upharpoonright}1),\ldots,f(s{\upharpoonright}|s|)).
$$
A reply passes through $m$ if
$$
 s\in T_i(x,u),\quad |s|_*\le m
 \quad\Longrightarrow\quad f^*(s)\in T_{1-i}(x,w).
$$
All tests below use the same side. When transmitting $R$, interleave $u$ with the values of $f$, taking the first $N$ digits. List nonempty addresses in increasing order of $|s|_*$, then length, then lexicographically. The resulting word is denoted $[R]$. In particular its first digit is $u_0$. The first $m$ digits use only addresses of size at most $m$. In particular $[R]_1=f((0))$.

**Test a set $K$ of public outcomes.** Use the following order of choices. Plays can repeat.

1. The challenger names $x_0,\ldots,x_{N-1},x$ in $K$. The defender proposes replies $R_j=(u_j,f_j)$ on the $x_j$, all to the zero word, with $u_j(0)<N$.
2. The challenger picks any word $w$ with $w_j\le u_j(0)+1$. The defender proposes a reply $R$ at $x$ to $w$.
3. The challenger picks $y\in K$. The defender picks $k\le m\le N$ and a final reply $(v,g)$ at $y$ to $[R]$. Require $v_0<m$ and $g((0))<m$. Here $(0)$ is the one-letter address. An unused map entry can be set to zero. The first $m$ replies $R_0,\ldots,R_{m-1}$, the middle reply $R$, and the final reply must all pass through $m$.

Only the final reply has the two strict $m$ bounds. Proposals on earlier plays are fixed before the later challenges. The first-stage $N$ bound leaves room for a successor digit. Empty $K$ passes vacuously.

Let $P(k,N)$ mean that for **every** such public rule there are a side $i$ and a public bit strategy for that side such that the set $K$ of all its possible plays passes the test. The candidate is
$$
\boxed{\displaystyle P:\quad \forall k\ge2\ \exists N>k\ P(k,N).}
$$
Everything inside is a finite search, primitive recursive in $k,N$. The family of ambient objects is elementary to construct. The quantifier over the public rule concerns continuous ways of presenting finite trees. There are no constraints that those trees be correct about a background theory.

Call an initial position a *feeder*, $x$ the *center*, and $y$ the *final position*. Write $K_\sigma$ for the set of plays consistent with a public strategy $\sigma$. A subset of a passing set passes, since every challenge on the subset is available on the larger set.

**Example at $k=2,N=4$.** At one display Blue has the root alone if $u_0=2$ and the path $(2,0)$ otherwise. Red always has the single edge 0. Blue has to start with 2. Blue can pass with $m=3$. Red can also pass on this display alone by starting with 0 on every preliminary and middle answer. The center then receives first digit at most 1, the last play receives first digit 0, and the map sends the 0 edge to 2. If another display supplies a compulsory first digit 1 on a Red feeder, the challenger can force input 2 at the center and the Red defense breaks.

In the rest of the note impose the path restriction. Write $()$ for the bare root, $(a)$ for one edge and $(a,b)$ for two. A path through $m$ is its longest initial segment all of whose labels are at most $m$, since $m\ge2$. A reply is possible when that segment fits in the target by length. Each visible edge has a prescribed image. In the last reply, a visible source beginning with 0 requires a target beginning strictly below $m$. If the source starts elsewhere, $g((0))$ is free.

## 2. A lower bound with just two input digits

For integers $x\ge2$ define
$$
 J(x)=2^{4x},\qquad T(x)=x+1+J(x),\qquad
 G(x)=T^{\circ J(x)}(x+1)+1,\qquad D(k)=G^{\circ J(k)}(k+1).
$$
Here $^{\circ r}$ means $r$ iterations. The clocks in the proof have slack. No optimality is intended.

**Theorem.** For every $2\le k<N\le D(k)$ there is a legal two-edge board defeating both sides. Every list reads at most $u_0,u_1$. In particular $P_2(k,N)$ implies $N>D(k)$, even with that input restriction. Already $T^{\circ J(k)}(k+1)$ dominates towers of twos of any fixed height with a polynomial argument, so no elementary function bounds the least witnesses.

The board has a further property for $N>D(k)$. Blue cannot pass. Every passing Red strategy has in its range a flat Red endpoint of digit $D(k)$, defined below. Here and in the proof the roles can also be played with Red moving first. The selector uses a later pair than the namer.

### 2.1 Endpoints

An option $E_j$ lets Red choose $B_j$ or $R_{j+1}$. The letter denotes the owner, the subscript its digit $n$. The underlying tables have three versions. **In every version replace the owner's path by $()$ when $u_0=n$.** This exception has priority over the table. Write $a=u_0$, $b=u_1$.

| Version | Owner | Blue list | Red list |
|---|---|---|---|
| Flat | Blue | $(k,k)$ | $(k)$ |
| Flat | Red | $(k)$ | $(k,k)$ |
| Root of block $L$ | Blue | $(k,k)$ | $(0)$ |
| Root of block $L$ | Red | $(L)$ if $\max(a,b)\ge L$, otherwise $(k,k)$ | $(0,L)$ |
| Child $d$ of $L$ | Blue | $(d,d)$ if $a\ge L$, otherwise $(k,k)$ | $(0)$ |
| Child $d$ of $L$ | Red | $(d)$ if $a\ge L$, otherwise $(k,k)$ | $(0,d)$ |

In the root version $n\ge L>k$. In a child $n>d>L$. Each individual tree has one path. In particular a first label $d$ makes the entire path invisible at every $m<d$.

A flat owner must start with its digit at every cut, against any input. Used last it forces $m>n$. The root version of a Blue endpoint has the very same two properties. At **any** Blue endpoint, Red cannot answer a packet beginning with the owner digit at any cut. Its source shows at least one edge even at $k$, while the target is bare.

### 2.2 Which options occur

Let $U=\min(N,D(k))$. We give one direct pair for each $0\le j<U$ and a few alternative exits. The last pair $E_{U-1}$ is always flat. Equivalently, generate the full index schedule, discard indices $j\ge U$, replace $E_{U-1}$ by a flat pair at the top level, and omit branches with no remaining pairs. This prescription only uses endpoints of digit at most $U$. It can be executed with arithmetic saturated at $N$.

1. Begin with the flat pairs $E_0,\ldots,E_k$. Start the first block at $L=k+1$.
2. For each of $J(k)$ blocks offer one top-level option. Red may take the root version of $B_L$ or continue into the block. The first direct pair inside is the root version of $E_L$.
3. Set $d=L+1$. Repeat $J(L)$ times. Offer the root version of $E_d$ and a separate choice where Red may take the root version of $B_d$ or enter a child. In the child offer the child versions of $E_{d+1},\ldots,E_{d+J(d)}$. Replace $d$ by $T(d)$.
4. The next unused index is now $d$. Offer a flat $E_d$ at the top level. Start the next block at $d+1=G(L)$.

Blue names options and Red selects exits or endpoints. One play follows just one route. The order of the indices belongs to the later proof by induction. After the final return to a flat pair the next unused index is $D(k)$.

### 2.3 Public timing

Reserve the first pair. In pair 2 Blue announces flat or block. In pairs 3 through $4k^2-1$ Blue chooses the flat pair or block number. In pair $4k^2$ Red selects the endpoint or decides whether to continue into the block. Each class needs at most $k+1+J(k)$ names, within $2^{4k^2-3}$. Ignore unused names by mapping them to valid ones. If there is only one class use it throughout.

At a later stage $x=L$ or $d$ use pairs $4(x-1)^2+1$ through $4x^2-1$ to name the option, and pair $4x^2$ for the selection. The number of options is at most $1+2J(x)\le 2^{8x-5}$. Stages on a route increase strictly.

Check the timing for a node of weight $e$ at public stage $p=\max(e,\max(u\upharpoonright e))$. Before $k$, a block shows just the first Red edge 0 and the flat options show no edges. The early class bit is already known by stage 1. Before $L$ all the block's choices agree, since the owner exception and the changes for a large input digit cannot yet affect an inspected address. For the test on $b=u_1$ the altered first labels are $k,L\ge2$, so the second digit can be read. Before $d$ inside a child the high Blue paths have no visible edge, the low Blue paths agree, and Red shows only 0. The exception at a Red digit deletes its first 0 edge only when $u_0=n$, which already allows public stage $n$. These checks also cover absence of nodes.

### 2.4 Why the final play can force a late cut

Use a root Red endpoint $R_{d+1}$ in block $L$ as the last play. If the incoming packet $z$ satisfies
$$
 \max(z_0,z_1)\ge L,
$$
the target is $(L)$. At $m<L$ the final word starts below $m$, so it misses the owner exception. Its source shows 0 and would need $g((0))=L$, violating the strict cap. At $m\ge L$ the full $(0,L)$ is too long, so only first digit $d+1$ works. Therefore **this packet forces $m>d+1$**.

Now take a Red child endpoint $R_n$ at stage $d$ as center, with $w_0=L$. Its target is $(d)$. A middle answer starting at or above $L$ already sends a large $z_0$. A middle answer starting below $L$ shows a 0 edge at every cut. It must send $f((0))=d$ if it passes anywhere, so $z_1=d$. The preceding final test applies either way. The cut reveals the second edge of $(0,d)$ and forces the first digit $n$ at the center.

For instance take $k=2,L=3,d=4,n=6$. At the child $R_6$ an answer starting with 1 could appear to work through 2 against $(4)$. Its packet starts $(1,4)$. At the earlier $R_5$ the target is $(3)$. Cut 2 fails the map bound and cuts 3 through 5 fail the length or first-digit bound. At any remaining cut the wrong answer at $R_6$ is already exposed.

### 2.5 No Blue strategy passes

Along any route taken by a Blue strategy, Red can continue to a direct pair and vary its last choice to obtain both $B_j,R_{j+1}$. In a block Red could also have exited at $B_L$, and on a child route at $B_d$. These exits are in the range of the very same Blue strategy.

Use $B_j$ as feeder zero and $R_{j+1}$ as center. With proposed first digit $p$ ask for $w_0=\min(j+1,p+1)$ and all other digits zero. For a flat pair choose any last play. For a root pair choose $B_L$ last, for a child pair $B_d$ last. A successful cut is respectively at least $k$, greater than $L$, or greater than $d$. At that depth the feeder against the one-edge Red tree forces $p=j$. The center now faces a bare target and every Blue source there shows an edge. This is impossible.

### 2.6 What a passing Red strategy would have to contain

First, $B_0$ is impossible by the zero challenge at the center. We prove the following implication for digit $n\ge1$. If Red has the indicated $R_n$ with its earlier endpoints, it cannot have **any** version of $B_n$ in the construction.

Use $R_n$ at the center. For a flat $R_n$ take a zero challenge. Otherwise use the earlier flat $R_L$ as feeder zero and ask for $w_0=\min(L,p+1)$ with other digits zero, where $p$ was proposed there. A successful test requires $p=L$ already at the smallest cut, whence $w_0=L$. If the middle answer starts with $n$, choose $B_n$ last. This fails at every cut. For a wrong first digit use the following alternatives.

* At a flat $R_n$ the middle answer already fails.
* At a root $R_n$ take the flat $R_L$ last. One has $m>L$, the target at the center is $(L)$, and the wrong source has two visible edges.
* At a child $R_n$ take the earlier root $R_{d+1}$ last. Section 2.4 refutes that answer. If its low word did not send $d$ at the 0 edge, it already fails at every cut.

The middle proposal is fixed when the challenger selects one last play. No common cut across two choices of last play has been assumed.

Induct on $j=0,\ldots,U-1$. Once $B_j$ is excluded, Blue can name the route to $E_j$. Red cannot divert to $B_L$ or $B_d$ where available, since their digits are at most $j$ and their exclusion was proved for every version. Thus $R_{j+1}$ is present. The flat $R_L$ came from the preceding top-level return or the initial segment. For a child the root $R_{d+1}$ came from $E_d$. Hence the implication just proved excludes $B_{j+1}$ wherever needed.

The final pair is flat. At $U=N$ its $R_N$ used last would need $N=v_0<m\le N$. This proves the theorem.

### 2.7 Consequence for arbitrary two-edge boards

Exactly the spare-pair argument of §3.9 of `diagonal-restart.md` applies. For completeness, suppose $P_2(k,N)$ and take a two-edge board which leaves the last pair at each observation deadline unused. On opening 00 play that board shifted by one pair. If the first bit is 1 enter the above construction with the first player naming. If the opening is 01 enter it with the second player naming. A passing strategy must permit 00, since the naming player loses. Its opponent can also send it into the branch where it is the selector. Its range therefore includes the flat endpoint of its own color at $D=D(k)$.

On the original board the challenger may consequently free any subset of feeder slots $0,\ldots,D$ and prescribe those challenge digits arbitrarily through $D+1$. The remaining feeders in that interval and the middle proposal must also pass through $D+1$. To see this, insert the flat endpoint in the free slots. Use the zero challenge and that endpoint last to force all their proposed digits before changing the challenge. At each new challenge use the endpoint last again to verify the extra depth of the middle proposal. An ordinary last play may still use a different cut. This is a consequence of the original statement on the same class.

## 3. What the construction does and does not show

The first two input digits suffice even when $k$ varies. The simpler version that omits the children needs only one. In that version use root paths $(k,L)$ for the owner, except for the bare root at its digit, and $(k)$ for the nonowner. Use a genuinely flat $B_L$ as the top-level exit. For Blue the alternative flat $B_L$ forces inspection beyond $L$. For Red the earlier flat $R_L$ does so. Giving each block $J(L)$ direct pairs already gives a tower of height growing with $k$ after the successive returns.

The extra iteration in §2 uses the ability to see a large value in **either** of the first two packet digits. Without the map bound the low-cut test at the previous Red endpoint fails. For example $m=k<L$ can then send 0 to $L$. This identifies the use of that bound in this proof. It does not prove that removing the bound weakens the numerical assertion.

For any fixed number of input digits the infinite minimum is a Borel function of the play. Only countably many input prefixes need be compared, and each path's height is Borel. Choosing a smaller minimum, then applying Borel determinacy and the finite extraction below, proves this numerical fragment in ZFC. Thus fast growth in §2 alone gives no evidence for a lower bound beyond ZFC. It also does not improve the unrestricted iterated Ackermann estimate of `diagonal-restart.md`.

## 4. An upper argument using the order of the replies

Assume there are counterboards for all $N>k$ at one fixed $k$. Restrict a board to smaller sizes by retaining the corresponding digits, addresses and public bits. An old passing strategy persists in any extension. Ignore extra public bits, pad proposals by zero, retain the old cut, and use the old challenge prefix, which still fits the old alphabet by the strict feeder bound. Only the inspected old feeder slots matter. Old target nodes persist. Thus the finite bad boards form a finitely branching tree with arbitrarily high nodes. Take an infinite branch.

In the resulting rule words are in $\mathbb N^\mathbb N$, labels are natural numbers and the public play is infinite. The same deadlines hold. We need only find a strategy that passes at finite cuts on the infinite board. The compactness argument in §4.3 then gives a contradiction.

### 4.1 The words we have to defend against

Fix a positive digit $n$. A menu $M$ is a countable union of compact sets of words, contains $\{0,\ldots,n\}^{\mathbb N}$, and all its words start at or below $n$. Require that if $u\in M$, interleaving $u$ with a sequence of map digits having at most two nonzero entries again gives a member of $M$.

One choice is all bounded words with first digit at most $n$. Another is the smallest menu, obtained by starting with the box and closing under finitely many such interleavings. It is a countable union of compact sets because there are countably many ways to insert the map digits at each step. Neither menu restricts the actual feeder words.

For play $x$ let $h_i(u)$ be the full path length on side $i$, and let $h_i^m(u)$ be the length through $m$. Suppress $x$ in this notation. Define
$$
 z_i=h_i(0),\qquad r_i=\min_{u\in M} h_i(u),\qquad
 a_i=\sup_{m\ge k}\min_{u_0<n} h_i^m(u).
$$
The zero in $z_i$ is the zero word. The last minimum ranges over **all** words with the indicated first digit. Each quantity is Borel in the public play. In fact $h_i(u)\le t$ is closed jointly in play and word, so existential quantification over the menu gives a countable union of closed sets by compact projection. At fixed $m$ the last minimum only needs countably many length-$m$ prefixes. In particular $a_i\le z_i$.

Call side $i$ available on $x$ if
$$
 r_i\le r_{1-i}\quad\hbox{and}\quad a_i\le z_{1-i}.
$$

**Claim.** Any compact set $K$ of plays on which one fixed side is available passes the infinite test.

Take a list of feeders from $K$ and a center. Temporarily allow **every** challenge in the compact box $\{0,\ldots,n\}^{\mathbb N}$. For each such challenge at the center take a full reply minimizing height on $M$. Its source fits because the challenge lies in $M$. Zero the unused entries, so the packet is again in $M$. At every last play there is then a full reply from $M$. Its two first entries fit the strict bounds at a sufficiently large finite cut. This finite success for the middle and final proposals persists on a neighborhood of the challenge and the last play, since each required target membership is a finite observation.

For each challenge first take a finite subcover over last plays with **the same middle reply**, then a finite subcover over the challenge box. Let $H$ bound the finitely many cuts. Now, before any actual challenge, choose the first $H$ feeder words starting below $n$ that answer through $H$, using $a_i\le z_{1-i}$. Such words need not be in $M$. Choose arbitrary remaining words starting below $n$. The genuine challenge lies in the box. Use the replies already found. The order of choices is correct because the bound was proved for the entire box before setting the feeder digits.

### 4.2 A forced transition at every digit

If no side is available at a play, then up to exchanging colors the following three conditions hold for lists $S,T$.
$$
\begin{aligned}
 &\exists H\ \forall u\ (u_0<n\ \Longrightarrow\ h_S^H(u)=2),\\
 &\exists u\in M\ (u_0=n\ \land\ h_S(u)=0),\\
 &z_T=r_T=1.
\end{aligned}
$$
Conversely these three conditions give no available side. Indeed if the two minima tie, the smaller zero height gives an available side. Otherwise let $r_S<r_T$. Unavailability implies
$$
 0\le r_S<r_T\le z_T<a_S\le z_S\le2.
$$
So $r_S=0$, $r_T=z_T=1$ and $a_S=z_S=2$. The supremum here is attained because the heights are integers in a finite range. The root witness cannot start below $n$.

In fact for each $n,M$ there must be a Blue public strategy avoiding Red availability and a Red public strategy avoiding Blue availability. Otherwise [Martin's Borel determinacy theorem](https://www1.cmc.edu/pages/faculty/MONeill/math188/papers/martin1.pdf) gives a strategy forcing availability for one side. Its compact range passes by §4.1. At the joint play of the two avoiding strategies the three displayed conditions necessarily hold. One infinite counterboard has to support the entire family of strategies.

There is a useful extra constraint when crossing two such strategies. Take the bounded-word menus at $n<l$. Pair the strategy avoiding Red availability at $n$ with the one avoiding Blue availability at $l$. Write $r_i(j)$ for the bounded minimum through first digit $j$, with $a_i(j)$ defined as above.

* Blue cannot have $r_B(n)=0$. Such a word gives Blue both tests at $l$, since it starts strictly below $l$.
* If $r_B(n)=2$, failure of Red availability requires $a_R(n)>z_B=2$, impossible.
* Thus $r_B(n)=1$. A witnessing Blue word gives $a_B(l)\le1$. If $z_R=0$, Red is available at $n$, so $z_R\ge1$. Blue failure therefore implies $r_R(l)=0<r_B(l)=1$.
* If $r_R(n)>1$, all **bounded** Red words starting at or below $n$ have length two. If $r_R(n)\le1$, failure requires $a_R(n)=2$ and $z_B=1$, so all Red words starting strictly below $n$ expose both edges by a common cut.

Consequently in either case a Red root is attained at a bounded word starting in $[n,l]$, and Blue has minimum one up to $l$. Reversing the crossing reverses the colors. This comparison retains the distinction between all words and bounded words. Inferring a common cut in the first of the two cases would lose that distinction.

**A refinement distinguishing challenges from packets.** One can require the joint play for a given $n,M$ to satisfy a further disjunction. Either

1. $S$ has a bare root on the actual challenge box $\{0,\ldots,n\}^{\mathbb N}$, necessarily at first digit $n$, or
2. every word $v$ of $T$ shows its first edge by $\max(k,v_0+1)$. In particular $T$ has no genuine root, even on an unbounded word.

To see this, enlarge each color's available set by the following Borel condition for that color $T$. Require $z_T=1$, no opposing bare root on the challenge box, and some $m\ge k,v_0<m$ with $h_T^m(v)=0$. These conditions are Borel by compact projection on the box and a countable search over finite prefixes in the last test. At such a play use the zero word as feeder and as middle answer. It fits every challenge in the box, and the packet lies in $M$. As last play use the specified $v,m$ against any packet with the unused map set to zero. This works jointly with the original available plays by the very same finite subcovers. At the joint play avoiding both enlarged sets the original three conditions still hold. If the first alternative fails then the extra availability condition must fail for $T$, proving the second. This refinement never assumes that every word in $M$ can actually be forced into a packet.

### 4.3 Extracting finite replies

For clarity, the compactness step is as follows. The range of an infinite public strategy is compact, as is the product of that range for the feeder list and center. For each such tuple freeze the feeder proposals. The legal challenges form a product of finite intervals. Freeze one middle proposal at a time and cover all last plays by finitely many neighborhoods as in §4.1. Next take a finite cover of the legal challenges. All conditions used are finite observations, including the first $m$ entries of the feeder list inspected at a cut. In particular the chosen feeder proposals work for nearby feeder lists and centers. Their digits are unchanged, so the same challenge box applies. Take a finite cover of those tuples.

Only finitely many cuts, digits, word prefixes, addresses, slots and public bits have been used. Choose a restriction large enough to retain all of them, with room for the successors of the relevant first digits. Extend a finite public play along the strategy to apply the cover. Retain the feeder words on all slots used by the finite tests or the challenge cylinders and choose zero elsewhere. A finite challenge extends to the appropriate infinite box on those relevant coordinates, filling all irrelevant coordinates by zero. Copy the chosen middle proposal on all entries used for the final cover, and similarly copy the permitted final replies. Any unrecorded entries may be zero. This gives a strategy passing on a finite restriction, contradicting the bad branch.

### 4.4 Two consequences and the remaining gap

**A ZFC fragment with unbounded input dependence.** Fix $n\ge1$. On each finite board require that at every play and for either list, if its zero word shows two edges by a cut $m\ge\max(k,n)$, then every word starting with $n$ shows at least one edge by that same cut. This condition is inherited under restriction and persists on an infinite branch. The first and second lines of the transition in §4.2 are now incompatible, by taking $m$ large enough. Thus ZFC proves the numerical statement for this class. Only one first digit is subject to that condition. The second label and the trees at other inputs may still read arbitrarily many digits.

**An elementary fragment.** Suppose a fixed early public prefix of $p$ pairs specifies one list $T$ whose zero tree has height at most one, on every completion of that prefix. No condition on $T$ at other inputs is needed. Set $M=2^{2p}$ and $m_j=\max(k,M+1)+M-j$ for $0\le j\le M$, taking $N\ge m_0$ with the prefix available. At index $j$ give the other side $S$ every play with a word starting at or below $j$ whose source shows no edge through $m_j$. Give $T$ every play where every such $S$ word starting at or below $j+1$ shows an edge through $m_j-1$.

For each fixed public color, all the plays it receives at index $j$ pass together at $m_j$, even though the role of that color can vary. Use the root witness on $S$ plays and the zero word on $T$ plays. The map bound is met on $T$ plays by the early first edge of the target. For $j<l$ either $T$ gets the play at $j$ or $S$ gets it at $l$. If neither color can force its set at any index, take the two avoiding strategies at each index by backward induction. Among the $M+1$ joint plays two have identical early prefixes. Both crossed plays share that prefix as well. Cross to avoid $T$ at the smaller index and $S$ at the larger. This contradicts the disjunction. This extends the earlier one-reference result to a variable list with arbitrary drops below its zero height.

**Why the transition alone is insufficient.** At a fixed orientation put $(0)$ on $T$ everywhere. On $S$ put $(k,k)$ except for a root at first digit $n$, with the digit announced by the first occurrence of a public marker at a stage $n\ge1$. A missing marker gives no exception. This is legal since a word starting at $n$ allows stage $n$ to decide its first edge. Every positive transition occurs. Yet the preceding elementary proof applies with a fixed reference. A proof using only the existence of the transitions cannot settle the general case.

## 5. Audit and decision

Run `python3 check-diagonal-two-edges.py` with assertions enabled. The script checks 900 ordered numerical profiles, 43,254 Blue center cases, 686,400 Red center cases including the free choice of the map entry, 638,016 terminal cases, 874,248 classes of timing observations, and 5,460 small schedules with substitute block widths. It also checks the clock inequalities up to 500. These are local checks. They do not enumerate all public strategies or formalize the infinite argument.

The closest project references are the public interval schedule and transfer in `diagonal-restart.md` §§2–3 and the fixed-reference and failed height tests in `diagonal-deadlines.md` §§2 and 6. The closest outside comparison I found was [Evan Leach, *Infinite Communication Complexity and KW Games*](https://arxiv.org/abs/2609.00633), on well-founded communication and Borel separation. Here the public bit transcript must settle individual observations by fixed deadlines, with a separate finite reply test on its range. I have no claim of priority.

**Decision.** The board uses no model fragments, proof certificates or guessed global truth predicate. Its special feature is that the second packet digit can compel a later inspection even on a path of length two. The growth construction already works in a ZFC fragment, so further enlargement of these same intervals is a poor test for independence. The numerical upper bound from one measurable for the entire path class in `diagonal-deadlines.md` §7 still applies. This is below the intended upper benchmark in hypothesis strength. No strict implication between arithmetic principles is claimed.

The next question is whether the avoiding strategies in §4.2 can coexist with failure of the actual finite test on every restriction. A promising place to attack that implication is the gap between a root in a menu and a root in the **packets actually sent by one strategy**. At the lower-bound child the only way to avoid one large packet digit is to expose the other. In contrast, a menu closed under all possible map values includes many packets the defender would never send. A ZFC proof would need to select those packets jointly with the feeder costs, or find a different way around the gap. No independence or Woodin lower bound follows here.

