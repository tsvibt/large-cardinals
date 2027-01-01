> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/diagonal-restart.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Restarting the inspection in the diagonal tree game

Research draft · 26 December 2026 · Follows `diagonal-stages.md`

**Results for the unchanged finite principle.** Define $F_0(x)=2x$ and let $F_{h+1}(x)$ start at $x$ and iterate $z\mapsto F_h(z+1)$ exactly $x$ times. Write $A(x)=F_x(x)$. For $k\ge7$ the new bound is
$$
 \boxed{P(k,N)\ \Longrightarrow\ N>A^{\circ k}(k).}
$$
The earlier argument gave one diagonal evaluation at a smaller index. Here the output of a block becomes the starting size of the next block. The construction also gives a transformation between boards, and a global coloring for families with a limited number of possible obstructions. The strengthened test in §2 describes what can be extracted from $P$. It adds no assumption to $P$.

**Limit.** This is an arithmetic growth result. It does not settle PA independence or ZFC independence. Section 5 identifies the obstruction to global coloring with a two-party search problem with deadlines. For the whole family of flat endpoints we locate the communication limit within a factor of two.

## 1. The finite rule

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
All tests below use the same side. When transmitting $R$, interleave $u$ with the values of $f$, taking the first $N$ digits. List nonempty addresses in increasing order of $|s|_*$, then length, then lexicographically. The resulting word is denoted $[R]$. In particular its first digit is $u_0$. The first $m$ digits use only addresses of size at most $m$.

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

**Small example.** At $k=2,N=4$ let Blue's tree be a single edge 0 if $u_0=2$, and the path $(0,2,0)$ otherwise. Red always has the path $(0,2)$. At every cut Blue must start with 2. Blue can pass using $m=3$, while Red can pass by using first digit 0 on the feeders and at the center. Its preliminary answers keep the center challenge below 2 in the first coordinate, and the middle answer gives the final play an input starting with 0. If a second play lets the challenger supply the digit 2 against Red, this defense breaks.

## 2. What a different board can force

Fix $k\ge7$. The following functions specify a convenient numerical bound, with generous room for sending map entries. For $h\ge1$ put
$$
 a=h+4,\qquad I(a)=\sum_{j=1}^{a-1}a^j,\qquad
 r(h)=\max(h+1,I(a)+1).
$$
Put $r(0)=1$. The one-letter address $(a)$ is the first address of weight $a$ for $a\ge2$. There are exactly $I(a)$ earlier addresses, since they are the nonempty strings of length less than $a$ over $0,\ldots,a-1$. For example the entry $f((0))$ is at packet index 1, while $f((a))$ is at index $2I(a)+1$. Indices begin at 0.

For $L\ge8$ put
$$
 h(L)=\max\big(\{0\}\cup\{h\ge1:h+7\le L,\ 2^h r(h)\le L\}\big),
 \qquad B(L)=F_{h(L)}(L)+1,\qquad
 D=B^{\circ 4k}(k+1).
$$
Here $D$ depends only on $k$. For clarity $h$ without an argument below is a level and $h(L)$ is the level available at size $L$.

### The strengthened test

Assume $D<N$. Use the original test except for the following extra liberties and requirements.

* The challenger can designate **any subset of the first $D+1$ feeder slots** as free before the defender replies. At a free slot no feeder answer is needed and the challenge digit can be anything from 0 through $D+1$. Ordinary slots retain the original rules.
* The ordinary feeder answers at indices $j<D+1$ and the middle answer must pass through $D+1$ in addition to the original test. These are the very same proposals.
* At the last play one still chooses $m\ge k$ with the original two strict bounds. Ordinary feeders before $m$ and the middle answer must still pass through $m$.

In particular, use all $D+1$ free slots, fill the other feeder slots arbitrarily and put zeros in the tail of the challenge. For every word over $0,\ldots,D+1$ of length $D+1$, padded by zeros, we get one answer through $D+1$ with a possible terminal completion against **each** last play. If the board reads only those first $D+1$ word digits, any continuation is equivalent. Setting no slots free recovers the original conditions with an extra simultaneous depth guarantee.

**Transfer theorem.** If $P(k,N)$, then $N>D$. Moreover every size-$N$ board whose observations at stage $b$ use at most the first $4b^2-1$ public pairs has a side and strategy passing the strengthened test. The loss of one pair is explicit. There is no restriction on which word digits can be read beyond the original rule.

**Global coloring consequence.** Consider a finite family $X$ of positions, each consisting of two word-indexed lists satisfying the input timing rule. Say the positions agree before $k$ if all observations with $b<k$ agree. For $K\subseteq X$ apply the strengthened test directly to those positions. Suppose the nonempty inclusion-minimal sets that fail for Blue can each be named with $b_0$ bits and a member of any named set can be chosen with $b_1$ more bits, where
$$
 b_0+b_1\le 4k^2-1 .
$$
Under $P(k,N)$, if the positions agree before $k$, there is one coloring of **all** of $X$ such that every monochromatic subfamily passes the strengthened test for its color. For example this holds for $n=|X|\ge1$ with $n+\lceil\log_2 n\rceil\le4k^2-1$. If each minimal Blue obstruction has at most two members, it suffices that $\lceil\log_2(n(n+1)/2)\rceil+1\le4k^2-1$. No compatibility of the subfamilies with an original strategy is required.

**Proof of the coloring consequence.** If Blue passes on $X$, color it Blue. Otherwise construct a new public board. The first $b_0$ Blue moves select a minimal bad Blue set by a surjection. On the next $b_1$ pairs Red selects a member of the chosen set by a surjection. Ignore all remaining moves. This fits the reduced clock, since the positions agree before $k$. Every Blue strategy allows the whole set it named on a fixed initial history, by varying later Red moves. It fails. By the transfer theorem a Red strategy passes. Its range of displayed positions meets every named set, since Blue can choose each name. Color that range Red and its complement Blue. The complement contains no minimal bad Blue set. Heredity gives the conclusion. Copies of the same display make no difference because plays can repeat.

This is a bounded conversion between boards. For comparison the four-cycle obstruction in §3.7 of `diagonal-stages.md` has a growing supply of possible pairs and distinguishes the owners very early. The proof here needs enough public bits to commit to the family before Red chooses a member. In particular the result does not convert every individual passing strategy to a coloring of its own board.

## 3. The board used for amplification

We first construct a board with two roles. For readability call the player naming options Blue and the beneficiary Red. The construction also works with their move order reversed. It has the following properties.

1. Every Blue strategy fails.
2. If $N\le D$, every Red strategy fails.
3. If $N>D$, every passing Red strategy includes a particular display where Red must start with $D$ at **every** cut $m\ge k$, for every incoming word.

These claims continue to hold as obstructions in a larger range, by heredity. The third property is conditional and needs no assumption that Red can pass.

### 3.1 Displays available at stage $k$

A *flat* endpoint of owner $i$ and digit $n$ gives that owner the single edge 0 at $u_0=n$, otherwise the path $(0,k,0)$. The other list is constantly the path $(0,k)$. Initial segments and roots are always included. All flat endpoints agree up to observations strictly before $k$. At every $m\ge k$ the owner must start with $n$, and the nonowner cannot answer an input starting with $n$. As a final position for the owner, this forces $m>n$.

Write $E_j=(B_j,R_{j+1})$, with owner and digit given by the letter and index. A direct option lets Red choose one of the two. If the pair is flat, Blue cannot allow both endpoints. Use $B_j$ at slot 0, $R_{j+1}$ at the center and $w_0=\min(j+1,p_0+1)$, where $p_0$ is the digit offered at slot 0. Any success forces $p_0=j$ and defeats the center. Red cannot allow $B_0$, by the zero challenge. Red also cannot allow a flat $R_j$ and any $B_j$ of the construction together. Use $R_j$ at the center. Its required digit $j$ goes first in the packet and defeats the last play $B_j$. All $B$ endpoints used below have the same nonowner obstruction at digit $j$.

### 3.2 Which intervals are offered

Set $U=\min(D,N)$. First offer the flat pairs $E_0,\ldots,E_{\min(k,U-1)}$. If these exhaust $0,\ldots,U-1$, stop. Otherwise begin with $L=k+1$. At each of at most $4k$ steps put $L'=\min(B(L),U)$.

* Add one option at stage $k$ on which Red may take the **flat** $B_L$ or proceed to a later block starting at stage $L$. The block offers indices $L,\ldots,L'-2$. Omit the option if this interval is empty.
* Add a separate direct **flat** pair $E_{L'-1}$ at stage $k$. This is the return to the original public time.

Continue with $L'$ until reaching $U$. The options at stage $k$ are all offered side by side. The order of the intervals is an order of proof, not an order in which the public play traverses blocks.

The role of the return is central. Suppose Red has already been forced to allow $R_j$ at the end of a later block, where $j=L'-1$. We will show this excludes even the flat $B_j$. Hence the additional flat pair forces a flat $R_{L'}$. This new endpoint forces $m>L'$ against **every packet**, including those with only small entries. The next block has a fresh supply of word coordinates.

### 3.3 Inside one later block

Set $h=h(L)$. The public schedule here is the interval recursion from the previous draft, now beginning at $L$. A node has history
$$
 t=(L=t_0<t_1<\cdots<t_s=d),\quad 0\le s\le h.
$$
At the root also offer $E_L$. A node with $q=h-s$ levels left offers the consecutive indices $d+1,\ldots,F_q(d)$, truncated at $L'-2$.

* For $q=0$ offer $d$ direct pairs.
* Otherwise start with $x=d$. Repeat $d$ times, offering a direct pair $E_c$ at $c=x+1$ and a second option where Red can take $B_c$ with the current history or continue into the child with $c$ appended. The child covers $c+1,\ldots,F_{q-1}(c)$. Replace $x$ with its end.

Omit empty continuations and all options after truncation. A direct pair uses the current history. In particular $n\ge d$ at every endpoint of digit $n$. The endpoints of the interior pairs have different trees from the flat ones.

**Clock.** Reserve the first public pair for later use. At stage $k$ the number of options is at most $9k+1$. The naming player can use the pairs from 2 through $4k^2-1$, and the selecting player uses the last pair. At a later node $d$ there are at most $2d+1$ options. Use the naming player's bits from pair $4(d-1)^2+1$ through $4d^2-1$, leaving the final pair to the selector. In particular $2d+1\le 2^{8d-5}$. Ignore all other bits for decoding. This works whichever player moves first. All future stages on a route strictly increase.

### 3.4 Why the new trees are needed

A new block starts at $L$ but the test still allows a cut at $k$. A final play from the new block might be indistinguishable from another endpoint at that early cut. We arrange that a middle answer either exposes a defect using a flat endpoint, or transmits enough information to prevent an early cut at the new final play. We use three possible first labels, 0, $a=h+4$ and $d$. The entry $f((0))$ detects a jump from a low word. The separate entry $f((a))$ handles the recursion inside the new block.

Put $r=r(h)$, $W_s=2^{h-s}r$, so $W_s\le L$. A word is low if $u_0<L$, high otherwise. A path's height is its number of edges, and all unspecified labels are zero. Define the tree in the following order.

1. **Owner exception.** If this is the owner's list and $u_0=n$, give just the edge 0 and stop.
2. **Last path.** In every other case include a path starting with $d$, of height $h+7$ for the owner and $h+4$ for the nonowner.
3. **Low words.** Include a path starting $(0,k)$ of height $h+6$ for Blue and $h+5$ for Red. In the Red list at a Blue-owned endpoint shorten this path to height 2 if $u_1\ge d$. There is no path beginning with $a$.
4. **High words.** Let $l$ be the largest $j\in\{1,\ldots,s\}$ with $t_j\le\max(u\upharpoonright r)$, default zero. Include a path $(0,k,L)$ of height 3 and a path beginning $(a,k,L)$ of height $h+3-l$. In the nonowner's list shorten **both** to 2 if $\max(u\upharpoonright W_s)\ge d$.

At $h=0$ the address $(a)$ need not be transmitted inside any special window, since there is no recursive inspection in that case. The marker $a$ is always different from $d$ since $h+7\le L\le d$.

**Timing audit.** For address weight $e$ use the allowed public stage $b=\max(e,\max(u\upharpoonright e))$. Before stage $k$ the only nonempty node visible anywhere is the edge 0. For a low word the shortening at a Blue endpoint uses digit 1 only at weight at least $k$. If that digit reaches $d$, the public stage already reveals the endpoint. For a high word the first digit reveals at least stage $L$. All tests using $r$ or $W_s$ to decide the height of a high path occur at its third edge or later, with weight at least $L$ because the third label is $L$. Before $d$ the last path is invisible, the exception and the shortening cannot occur, and only thresholds at or below $b$ affect $l$. These are known from the public route. This verifies the timing even for addresses where one of the high paths is absent.

### 3.5 Local comparisons

The following statements all refer to endpoints inside the block.

* At $m\ge d$, the owner has to start with $n$ since its height $h+7$ path otherwise becomes visible and the opposite tree has height at most $h+6$. At every $m\ge k$ the nonowner loses against first digit $n$, since $(0,k)$ is visible.
* At a Blue-owned feeder, every successful Blue answer through $m\ge L$ to zero must start at least at $L$. The Blue low path has height $h+6$ and the Red zero tree has height at most $h+5$.
* At a Red-owned center against a high input, a low Red answer cannot pass through $L$. Its height $h+5$ path exceeds the Blue high target of height at most $h+4$.
* At that same center, a low Blue answer through $L$ against a high input must have $f((0))\ge d$. The source path beginning with 0 has height $h+6$. Only the target path beginning with $d$ could accept it. Even a target with the owner exception satisfies the implication vacuously.

Here the height comparisons use visible **source** paths. They impose no bound on target labels.

### 3.6 Earlier plays as the last test

For a route $t$ assume the tested side has its flat endpoint of digit $L$. Also assume it has the earlier endpoints $A_j$ for $1\le j\le s$, of its own color in $E_{t_j}$ with history through $t_{j-1}$. Their digits $b_j$ are $t_j$ for Blue and $t_j+1$ for Red. Write $D_j=t_{j-1}$.

As final play $A_j$ forces $m>b_j$ under either of these conditions on the incoming packet $z$.

* $z_0\ge L$ and $\max(z\upharpoonright W_{j-1})\ge D_j$.
* The tested side is Blue, $z_0<L$ and $z_1\ge D_j$.

Indeed $m\ge D_j$ forces the owner exception and hence $m>b_j$. Suppose $m<D_j$. The exception is impossible because $v_0<m<D_j\le b_j$. With $m<L$ the final word is low and the owner has at least three visible edges on its 0 path. With $m\ge L$ this holds for both low and high final words. The opposite target has only paths of height at most two away from the first label $D_j$, by the respective shortening rule. Since $g((0))<m<D_j$ the source path cannot fit.

### 3.7 Exposure inside a block

Use earlier own endpoints $A_j$ as feeders in slots $j=1,\ldots,s$. If their proposed first digits are $p_j$, challenge with $w_j=\min(t_j,p_j+1)$. Whenever $m\ge D_j$, the feeder is inspected because $j\le h<L\le m$, and forces $w_j=t_j$. Set unused digits to zero and use repetitions for unused slots.

There are two center tests, both at a Red-owned endpoint $R_n$.

* For Blue testing the pair $E_{n-1}$, use $B_{n-1}$ as feeder zero and $w_0=\min(n,p_0+1)$. Any successful cut at least $L$ implies $w_0\ge L$, by the Blue low feeder comparison.
* For Red testing a proposed center answer of first digit different from $n$, use the flat $R_L$ as feeder zero and $w_0=\min(L,p_0+1)$. Any success gives $w_0=L$.

For each proposed middle answer we can choose **one** last play so that success requires $m\ge d$ or is already impossible.

**Low middle word.** For Red choose the flat $R_L$ last. It forces $m>L$, so the low Red answer fails. For Blue with $f((0))<d$, use the flat $B_L$ last. It forces $m>L$, contradicting the fourth local comparison. For Blue with $f((0))\ge d$ and $s>0$, the packet begins with the low first digit followed by $f((0))$. The second condition in §3.6 applies at $A_s$, forcing $m>t_s=d$. If $s=0$ the flat endpoint already suffices.

**High middle word.** If $s=0$ take the flat endpoint last. Otherwise let $q$ be the largest $j\in\{1,\ldots,s\}$ whose $t_j$ is reached by the first $2W_s$ packet digits, default zero. This window contains the first $W_s$ word digits and $f((a))$ because the latter is at index $2I(a)+1$. It fits since $2W_s=W_{s-1}\le L$.

If $q=s$ use $A_s$ last to force $m>d$. Otherwise choose $A_{q+1}$. The packet reaches $t_q$ within $W_q\ge2W_s$ if $q>0$, and when $q=0$ its first digit already reaches $L$. The first condition of §3.6 forces $m>t_{q+1}$, so $w_0\ge L$ and $w_{q+1}=t_{q+1}$. At the target the path beginning with $a$ has height at most $h+3-(q+1)$ and the 0 path at most 3, or there is only the exceptional edge. The corresponding source path at $a$ has height at least $h+3-q\ge4$, since its word window is below $t_{q+1}$ and no shortening or owner exception applies. This path is visible through $m$. The image cannot use the path beginning with $d$ since $f((a))<t_{q+1}\le d$. Contradiction.

At no point are two last plays tested at a common cut. If a proposed feeder is wrong at an inspected depth, the purported success already fails there.

### 3.8 Finishing the public argument

**Blue cannot pass.** On a direct flat option vary the last Red bit to obtain both endpoints. On a block option the corresponding flat $B_L$ is available. Follow Red's continuations to any direct option reached under that Blue strategy. Changing an earlier Red selection at its last pair gives exactly the earlier Blue endpoints in §3.6, and varying the final Red selection gives both members of that direct pair. Apply the Blue test of §3.7. Any remaining success has $m\ge d$, so the first feeder must start with $n-1$ and the challenge starts with $n$. At $R_n$ this defeats Blue.

**Red must take the right endpoints.** We need the following cross comparison for $j\ge1$. If a passing Red range contains an interior $R_j$ with its required earlier Red endpoints and flat $R_L$, it cannot contain *any* $B_j$ of this construction. Put $R_j$ at the center with the Red feeders of §3.7. If the middle word starts with $j$, choose $B_j$ last. Its owner gets one edge against the packet and Red shows $(0,k)$ even through $k$. If the word starts otherwise, §3.7 forces inspection at least through $d$ or refutes success outright. The wrong owner digit is impossible through $d$. For a flat $R_j$ the same cross comparison was proved in §3.1.

Induct over $j=0,\ldots,U-1$. The endpoint $B_0$ is impossible for Red. For $j>0$, the previous step gave $R_j$, with every earlier endpoint it needs, so the cross comparison rules out $B_j$. Blue can name the public route to $E_j$. On an interior route Red cannot divert to $B_L$ or any $B_c$ at a previous node, since those digits are at most $j$ and already forbidden. Red therefore allows $R_{j+1}$ at the direct pair. Its required earlier Red endpoints came from smaller indices along the route. The flat $R_L$ for the block came from the preceding flat pair. This proves the induction.

The last direct pair is flat even after truncation, so Red's range contains flat $R_U$. For $U=N$ use it last. Red would need $v_0=N<m\le N$. Hence neither side passes when $N\le D$. For $U=D<N$ we obtain the promised flat $R_D$ in every passing Red range.

### 3.9 Transferring to the given game

Suppose $P(k,N)$. The previous argument gives $N>D$. Use the first pair on a new board as follows.

* If the first player chooses 1, enter the construction of §3 with the **second** player as beneficiary, ignoring the second bit.
* If the first player chooses 0 and the second chooses 1, enter it with the **first** player as beneficiary.
* On 00 play the given board starting at the next pair, ignoring its last unused pair. The spare pair at each observation stage makes this legal.

A passing first-player strategy must choose 0, since the naming role loses in the first branch. A passing second-player strategy must answer 0 to 0 for the same reason in the second branch. Thus a passing strategy restricts to a strategy on the given board. The unplayed last pair of the given game can be filled arbitrarily. Every resulting display occurs in the larger range. Also the opponent can enter the branch where this side is beneficiary, so its range includes the flat endpoint of digit $D$ for that side. The public schedule ignores any already fixed opening bits.

For a strengthened challenge put that endpoint in all free feeder slots. Its first digit is forced to $D$ in each free slot before $D+1$ because one can choose it last to force $m>D$.

More explicitly, freeze the original feeder proposals. The zero challenge is legal. After the proposed middle answer choose the flat endpoint last. The resulting $m\ge D+1$ verifies the forced digits on **all** designated slots and the deeper requirement on the ordinary early feeders, which were fixed before this challenge. Thus every strengthened challenge is already legal without clipping. At any such challenge freeze the proposed middle answer. Choosing the flat endpoint last verifies this same middle answer through $D+1$. Choosing each main play last instead gives the required original final tests, possibly at different cuts. This proves the transfer.

There are two limits on this argument. It does not raise $m$ to $D+1$ when the challenger names a particular main play last. Also it does not give independent free choices at arbitrarily late input slots. A late feeder need not have been inspected. Clipping those digits ensures agreement up to a successful cut but a target address of greater weight can read beyond it. The first $D+1$ slots avoid this problem.

## 4. Growth and base theory

The functions $F_h$ are increasing in the positive argument and nondecreasing in the level, by induction. Each step $B(x)$ at least doubles $x$. For $x\ge 40{,}000$ we have $h(x)\ge2$ and
$$
 B(x)\ge F_2(x)\ge 2^{2^x}\ge 2^{(x+8)^2}.
$$
Indeed $F_1(x)=2^x(x+2)-2$, and the first two iterations already give the indicated lower bound. The crude estimate $2^x r(x)\le2^{(x+8)^2}$ follows from the geometric sum defining $I(x+4)$. Thus $h(B(x))\ge x$ and
$$
 B(B(x))> F_x(x)=A(x).
$$
Starting at $k+1$ the first $2k$ steps reach at least $2^{2k}(k+1)>40{,}000$ for $k\ge7$. The remaining $2k$ steps dominate $k$ iterations of $A$. This proves the numerical bound. The notation here defines the hierarchy explicitly. In standard terminology an iteration count growing with the argument is the next successor step beyond a diagonal Ackermann function. For comparison of conventions see [Erickson, Nivasch and Xu, § on the fast-growing hierarchy](https://jeffe.cs.illinois.edu/pubs/pdf/fusible.pdf#page=10).

**Weak base.** The intended arithmetic formalization is over elementary arithmetic with exponentiation. Compute all $F$ values at levels and arguments up to $N$ saturated at $N$, treating $N$ as absorbing. Evaluate only the $4k$ saturated steps and truncate the public schedule at $N-1$. The test $2^h r(h)\le L$ for $h\le L$ is elementary by the displayed sum. Tables for the schedule, trees, proposals and strategies have codes bounded by a fixed stack of exponentials in $N$. Bounded induction on the route and on $j\le N$ verifies the obstruction if the outer computation reaches $N$. Hence a successful witness leaves the top value below $N$. Monotonicity and absorption imply all entries used to compute it are unsaturated. Restrict the tables to these dependencies to get a certificate of the true computation. The two-step comparison can likewise be performed with saturation, yielding totality of $k\mapsto A^{\circ k}(k)$ from $P$ over this base. This is a proof draft, not a formal verification.

The numerical construction alone still falls in the ZFC fragment of §4 of `diagonal-stages.md`. Once $k$ is fixed all the special endpoints read at most $D$ input digits, uniformly in $N$. The transfer theorem allows the main board to have unbounded input dependence. A single Ackermann evaluation, or the iteration here, is far below the intended independence target. The known upper proof of $P$ from one Woodin in `woodin-diagonal.md` is unaffected.

## 5. An exact communication formulation

The fixed-menu proof in §2 has a more useful generalization. It gives an exact restatement of the remaining gap in terms of deterministic communication. Local computation is unrestricted.

Let $X$ be any nonempty finite set of positions. For a position $x$ let $\pi_b(x)$ be the table of all tree-membership observations whose public stage is at most $b$. An output protocol sends one bit from Alice and then one from Bob in each pair. At the end of pair $4b^2$, the transcript so far must determine $\pi_b$ of the output. In particular the final transcript gives one position. Both people know $X,k,N$.

* Alice privately holds a subset $R\subseteq X$ passing for Red.
* Bob privately holds a subset $C\subseteq X$ passing for Blue.
* They have to output **one position outside $R\cup C$**.

Notice the exchange of roles. Alice moves in Blue's public slots but holds a Red-passing set. Bob moves in Red's slots but holds a Blue-passing set.

**Theorem.** There is a board with outputs in $X$ defeating every strategy if and only if this protocol exists. Consequently $P(k,N)$ says exactly that no such protocol exists on the full space of positions. On a board with one spare pair, the same obstruction applies to the strengthened test under $P(k,N)$, with deadlines $4b^2-1$.

**From board to protocol.** In the ordinary finite win/lose game of reaching $C$, Blue has no strategy reaching $C$ against every opponent. Such a strategy would pass by heredity. Backward induction gives Bob, knowing $C$, a Red strategy avoiding $C$. The dual argument gives Alice, knowing $R$, a Blue strategy avoiding $R$. Run them against one another. The board supplies the answer and all deadlines.

**From protocol to board.** A transcript prefix leaves a rectangle of possible private inputs, since each person's messages depend only on their own input and earlier bits. Remove empty branches. Replace each missing child of a reachable node by a copy of its other child, including the entire output subtree. Equivalently, public bits that would enter an empty child are interpreted as the other bit before continuing. This preserves the depth, turn order and observation deadlines. Every interpreted prefix has a nonempty rectangle.

Suppose a public Blue strategy has passing output set $C$. Bob answers using the protocol with that private $C$. Along the interpreted transcript this $C$ stays possible, even if public Blue made arbitrary moves. At a Bob move his prescription is available, and at an Alice move the nonempty child changes only Alice's part of the rectangle. At the end the output is outside $C$, a contradiction. Exchange the roles for Red. This proves the theorem and handles strategies that do not behave like any single fixed private input.

**Relation to coloring.** With no communication bound, the protocol exists precisely when the search problem is total. The failure of totality is a covering $X=R\cup C$, equivalent by heredity to a passing coloring. Thus the problem of getting strength from a failure of global coloring becomes the concrete problem of meeting the observation deadlines. Without deadlines this is the monotone Karchmer–Wigderson relation on the positive inputs $X\setminus R$ and negative inputs $C$. For the classical correspondence see [the University of Washington notes on Karchmer–Wigderson games](https://courses.cs.washington.edu/courses/cse599i/24sp/notes/CSE599_Spring_2024_Notes.pdf#page=48) and [de Rezende et al., Remark 2.15](https://www.ias.edu/sites/default/files/math/csdm/19-20/deRezendeMeNoPiRo-KRW.pdf#page=14). Here a coordinate of the answer is itself a finite table to be revealed in stages. The add-on is the timing restriction and its analysis for this comparison problem.

### A calculation for the entire flat family

Take both flat endpoints $B_n,R_n$ of §3.1 for each $0\le n\le N$. Put $c=4k^2$. For these endpoints alone we have the following two bounds.

* If $N\le 2^{2c-1}$, a board defeating every strategy exists.
* If $N>2^{2c}$, no such board exists, even if later bits can be used to specify the exact digit.

**Thresholds.** A Blue-passing set is contained in one of
$$
 C_b=\{B_n:n\le b\}\cup\{R_n:n>b+1\},\qquad 0\le b<N.
$$
Indeed take the largest owned digit or 0 if absent. Owning $N$ fails the final bound. Any opposing digit at most $b+1$ can be challenged at the center using the largest owned digit in slot zero, or just the always available digits 0 and 1 if there is no owned digit. Conversely $C_b$ passes. Use the required digit at owned endpoints and zero at all others, at all three steps. The opposing endpoints never see their exceptional digit. At $m=N$ the maps fit and meet the caps since $k<N$. The Red-passing sets are analogously contained in
$$
 R_r^*=\{R_n:n\le r\}\cup\{B_n:n>r+1\},\qquad 0\le r<N .
$$

Therefore Alice and Bob can replace their private sets by these supersets and seek a missing endpoint. A missing Blue endpoint has $b<n\le r+1$ and a missing Red one has $r<n\le b+1$. For $b<r$ the owner must be Blue, for $b>r$ Red. Either works on a tie. At stage $k$ the ownership is already visible, since at the zero word the nonowner has height 2 and the owner has height 1 or 3, all visible by then. All earlier profiles are identical.

**Upper limit on the method.** Consider threshold inputs $(r,b)=(2j+1,2j)$ and $(2j,2j+1)$ for $0\le j<\lfloor N/2\rfloor$. Different orientations must give different prefixes by pair $c$. Two pairs of the same orientation at different $j$ cannot share a prefix either, since the rectangle would include a strict comparison in the other direction. This needs at least $2\lfloor N/2\rfloor$ prefixes. For odd $N$ add $(N-1,N-1)$, which cannot share any of the previous rectangles, since a cross input would require the opposite orientation. Thus $N\le2^{2c}$.

**Protocol.** Put $Q=2^{c-1}$ and $T=2Q$, so $N\le QT$. In the first $c-1$ pairs Alice sends $H=\lfloor r/T\rfloor$ and Bob sends $j=\lfloor (b\bmod T)/2\rfloor$. Both fit. In the last pair Alice sends $p=[r\bmod T\ge2j+1]$. Bob sends Blue if $\lfloor b/T\rfloor<H$, or if the high parts are equal and $p=1$. Otherwise he sends Red.

| Owner sent | $p$ | Output digit $n$ |
| --- | --- | --- |
| Blue | 1 | $HT+2j+2$ |
| Blue | 0 | $HT$ |
| Red | 0 | $HT+2j+1$ |
| Red | 1 | $(H+1)T$ |

In the first row the low part of $r$ is at least $2j+1$ and the low part of $b$ is at most $2j+1$. In the third row the low part of $r$ is at most $2j$ and that of $b$ is at least $2j$. The other two rows have strictly different high parts. In each case the output lies in the indicated missing interval and hence within $0,\ldots,N$. The full endpoint is known by stage $k$.

This gives a quantitative reason to leave the flat family. A more ingenious sequence of public choices on those same endpoints can gain at most a factor two beyond this protocol. The restart construction bypasses the comparison bound by delaying the appearance of information about ownership and by giving earlier answers control over later tests.

## 6. Checks and research decision

Run `python3 check-diagonal-restart.py` with assertions enabled. The program searches actual edge maps of the small trees, uses sparse words for the long windows, tests packet and owner comparisons, and compares a truncated generator to a separate saturating computation. It covers 405 schedules with 186,831 inductive choices, 13,196 early-profile comparisons, 21,600 flat cases and 54 checks on public bit counts and role order. It tests selected histories at levels 0 through 3. It also checks 4,473,924 threshold input pairs at small communication budgets and 54,740 pairs that cannot share a transcript rectangle. It does not enumerate arbitrary games or check a formalization in EA.

The nearest project construction is the staged comparison in `diagonal-stages.md`. The old packet windows got smaller at each level. The new ingredient is the return to a flat pair, plus three root labels that let the next block restart after a large increase in the available window. No model construction or extra correctness clauses appear in the finite rule. The one-Woodin proof uses determinacy after a collapse to secure a strategy with answers against all words. Here the new finite argument forces answers to a bounded range of words while still allowing an early final cut. The subset-selection argument is the elementary hitting-set argument from §4 of `woodin-diagonal.md`. It now applies with the stronger simultaneous test. [Miller's work on analytic hypergraphs](https://glimmeffros.github.io/publications/infinitedimensional.pdf) concerns countable Borel colorability. [Taranovsky, Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html) uses estimators for projective determinacy. Neither comparison supplies this quantitative transfer. Priority remains open.

**Decision — redirect from pure numerical iteration.** The arithmetic construction supplies a stronger lower bound but stays in a ZFC-provable class. The input prefixes that can now be challenged are long. The number of bad sets that can be named in time may still be small. The useful next question is whether the missing-position protocol in §5 can exploit a tree of genuinely unbounded input prefixes to meet the deadlines, or whether a communication lower bound can be proved in ZFC for the full family. The independent arithmetic target remains $\mathsf{PA}+P\vdash\operatorname{Con}(\mathsf{ZFC})$. Neither implication has been proved.
