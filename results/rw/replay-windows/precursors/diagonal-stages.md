> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/diagonal-stages.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# What one strategy forces in the diagonal tree game

Research draft · 26 December 2026 · Companion to `woodin-diagonal.md`

Three results for the unchanged rule are worth keeping separate.

1. **Finite lower bound.** The least witness $N$ eventually exceeds every primitive recursive function of $k$. The proof forces a Red strategy to make a succession of choices that agree with a coloring, even when different choices are revealed at very different public times.
2. **Infinite comparison.** The one-Woodin consistency lower bound for determined colorings survives if we test only countable compact monochromatic sets of plays compatible with **one** strategy of their color. On one board, any dishonest agreeing play can even be the only dishonest play in the range of a strategy that fails the test. The strategy may depend on the proposed error. Section 3.7 gives a finite board of every size on which both players have passing strategies and no coloring works even for compatible pairs and singletons.
3. **ZFC upper bound for a fragment.** ZFC proves the finite principle when each input word is read only up to a prescribed finite length depending on $k$. This includes the entire class used for result 1. On the unrestricted board the most direct attempt to extend the proof encounters a complete $\Sigma^1_2$ set, even with $G_\delta$ terminal failures.

The finite result separates the principle from $I\Sigma_1$. Neither PA independence nor ZFC independence is established. The extra public choices below are ways of filling in an allowed board. No new conditions are imposed on the finite witness.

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

## 2. An Ackermann lower bound

Define $F_0(d)=2d$. To compute $F_{h+1}(d)$, start with $x=d$ and do $x\leftarrow F_h(x+1)$ exactly $d$ times. Put
$$
  k_H=\max\{H+5,(H+1)2^H\}.
$$

**Theorem.** For $k\ge k_H$,
$$
 P(k,N)\quad\Longrightarrow\quad N>F_H(k)+1 .
$$
The counterexamples use trees consisting of at most two paths, of height at most $k$, reading only the first $k$ word digits. For $H=1$ the formula gives $F_1(k)=2^k(k+2)-2$. The earlier bound $N>2^{4k^2}$ can be better at small parameters. The point is the unbounded iteration level.

### 2.1 Why a strategy has to make consistent choices

We will present pairs $E_j=(B_j,R_{j+1})$, one for each $0\le j<N$. Subscripts are digits. There is a public route to each pair on which Red chooses one endpoint. Some routes let Red divert earlier to a Blue endpoint with a smaller index. We arrange three facts, subject to earlier plays specified below.

* A passing Blue strategy cannot allow both endpoints of a pair.
* A passing Red strategy cannot allow both $R_j$ and $B_j$, even if the two come from different parts of the construction.
* Red cannot allow $B_0$ or finish with $R_N$.

Thus Red, if successful, has to allow $R_1$, then $R_2$, and so on. The difficulty is timing. At stage $k$ there are too few public bits to offer the entire succession. At a much later stage $d$, the defender might end the test at $m=k$, before the new tree branches even become visible. We use earlier plays first as feeders, then as possible final positions to rule out exactly those premature cuts.

### 2.2 The two paths

Fix $H,k,N$ as above and put $r=H+1$, $W_s=r2^{H-s}$ and $h_l=H+3-l$. A history is
$$
 t=(t_0=k<t_1<\cdots<t_s=d),\qquad s\le H.
$$
An endpoint has this history, an owner (Blue for $B_n$, Red for $R_n$), and a digit $n$. When $s>0$, the schedule will have $n\ge d$. A path of height $a$ has $a$ edges, with all unspecified labels zero. Include all prefixes.

Given a word $u$, let $l$ be the largest $j\in\{1,\ldots,s\}$ with $t_j\le\max(u\upharpoonright r)$, or zero if none. The ordinary path starts with $(0,k)$ and has height $h_l$, always at least three.

| List | Path beginning with 0 | Path beginning with $d$ |
| --- | --- | --- |
| Owner, $u_0=n$ | Single edge | Absent |
| Owner, $u_0\ne n$ | Ordinary | Height $H+5$ |
| Other side | Ordinary, shortened to 2 if $\max(u\upharpoonright W_s)\ge d$ | Height $H+4$ |

The first edge 0 is always present. At any cut $m\ge d$ an owner can pass only by starting with $n$, since the taller path fits nowhere. That first digit also suffices. At every $m\ge k$ a nonowner cannot answer an input beginning with $n$. Its visible $(0,k)$ cannot fit into a single edge.

**Timing.** Histories are revealed by the schedule in §2.5. Once the public block for $d$ ends, the display or the next activation time is known. For an address of weight $e$ the allowed public stage is $b=\max(e,\max(u\upharpoonright e))$. If $e<k$, only the first edge 0 can occur. Otherwise all word windows used are at most $k$. While $b<d$, the $d$ path is invisible, shortening cannot occur, and the owner's exception cannot occur since $n\ge d$ on a later history. Only thresholds at most $b$ can affect the ordinary height. These were already announced. This also deals with a large word digit that makes the allowed public stage later than the address weight.

### 2.3 How earlier positions force inspection

For the history $t$ and the side being tested, assume the range contains, for each $1\le j\le s$, an earlier endpoint $A_j$ owned by that side. Its history ends at $D=t_{j-1}$, and its digit is $a_j=t_j$ for Blue or $a_j=t_j+1$ for Red. These will be the two endpoints of the earlier pair $E_{t_j}$, used separately for the two strategies.

At feeder slot $j$ use $A_j$. If the feeder starts with $p_j$, set
$$
 w_j=\min(t_j,p_j+1).
$$
This is always legal. A successful cut $m\ge D$ forces $p_j=a_j$, hence $w_j=t_j$. Indeed $j\le H<k\le m$, so this feeder is inspected.

As a final position $A_j$ forces $m>a_j$ whenever $j=1$ or the first $W_{j-1}$ digits of the incoming packet reach $D$. To prove it, if $m\ge D$ use the forced owner digit and the strict bound on $v_0$. If $m<D$ the exceptional digit is impossible because $v_0<m<D\le a_j$. The source path beginning with 0 has at least three visible edges. The target path beginning with 0 has been shortened to two, and $g((0))<m<D$ rules out the other target path. For $j=1$ we already have $m\ge D=k$.

**Inspection lemma.** At the center with history $t$, suppose the side is the nonowner or the proposed owner's word does not begin with its required digit. With the above feeders and challenge digits, after seeing $R=(u,f)$ we can choose a final play such that any success has $m\ge d$. Slot zero is still free. The remaining unspecified slots can be repetitions and the other challenge digits can be zero.

For $s=0$ this is automatic. Otherwise let $q$ be the largest $j\in\{1,\dots,s\}$ whose $t_j$ is reached by the first $2W_s$ entries of $[R]$, with default zero. This packet window contains the first $W_s$ digits of $u$ and $f((0))$. It fits because $2W_s=W_{s-1}\le k$.

* If $q=s$, use $A_s$ last. Its condition holds because $W_{s-1}=2W_s$, or because $s=1$. It forces a cut beyond $d$.
* If $q<s$, use $A_{q+1}$ last. For $q>0$ the signal reaching $t_q$ is within $W_q\ge2W_s$. For $q=0$ no signal is required. Thus $m>a_{q+1}\ge t_{q+1}$ and feeder $q+1$ forces $w_{q+1}=t_{q+1}$. The target path starting with 0 has height at most $h_{q+1}$ since the challenge digit is among the first $r$. The source path starting with 0 has height at least $h_q$, because the first $W_s$ digits of $u$ are below $t_{q+1}\le d$ and the owner exception was excluded. It is visible through $m\ge k$. Finally $f((0))<t_{q+1}\le d$, so it cannot use the other target path. This is impossible.

The choice of **one** last position depends on the proposed map as well as the word. There is no exchange of the quantifiers on $y$ and $m$.

### 2.4 Forbidden choices

Here and below, saying that a range contains an endpoint means that it contains a public play displaying it. Earlier positions are required only for the indicated history.

**Blue.** Suppose both $B_j,R_{j+1}$ of one pair and its earlier Blue endpoints are available. Put $B_j$ at slot zero, $R_{j+1}$ at the center and use $w_0=\min(j+1,p_0+1)$. The center is a nonowner. Inspection forces $m\ge d$, hence $p_0=j$ and $w_0=j+1$. The center cannot answer.

**Red.** Suppose $R_j$ and $B_j$ are both available, with the earlier Red endpoints for $R_j$. Use $R_j$ at the center, $w_0=0$, and the prescribed other slots. If the middle word starts with $j$, choose $B_j$ last. Its target is just one edge and the Red source has two visible edges at every cut. If the middle word starts otherwise, apply the inspection lemma to $R_j$. At $m\ge d$ the tall path prevents success. No relationship between the histories of $R_j$ and $B_j$ is required.

Red loses already at $B_0$ as center with input zero. For $R_N$ with its earlier Red positions, put $R_N$ both at the center and in slot zero, and take $w_0=0$. A wrong middle digit is excluded by inspection. If it is $N$, the packet begins with $N$ so $A_s$ forces $m\ge d$ when $s>0$, and this is automatic when $s=0$. Now slot zero would have to start with $N$, contrary to the preliminary bound.

### 2.5 The public schedule

A node with history ending in $d$ and $h=H-s$ levels left offers the consecutive pairs with indices $d+1,\ldots,F_h(d)$. The root also offers $E_0,\ldots,E_k$. Omit all indices above $N-1$ and any empty continuation. A direct option for $E_j$ lets Red choose $B_j$ or $R_{j+1}$ with the current history.

* At $h=0$ offer $d$ direct options, through $2d$.
* At $h>0$ start with $x=d$. Repeat $d$ times. For $a=x+1$, offer a direct option for $E_a$ and a separate option on which Red may choose $B_a$ with the current history or continue to the child with $a$ appended. That child covers $a+1,\ldots,F_{h-1}(a)$. Set $x$ to its end.

There are at most $3d+1$ options including the extra root options. In the block from pair $4(d-1)^2+1$ through pair $4d^2$, Blue's $8d-4$ bits name an option by a surjection. Red's last bit of that block makes the binary choice. Ignore earlier Red bits in the decoding, and all later bits once an endpoint is fixed. A child activation is strictly later. Every prefix of the route is therefore known by its advertised stage.

For any Blue strategy follow Red choices that always continue until a direct option. Varying just the last Red bit yields both endpoints. At each earlier continuation one could instead have chosen the Blue endpoint there. These are exactly the earlier Blue positions needed in §2.4. Thus Blue fails.

For a putative passing Red strategy induct on $j=0,\ldots,N-1$. The range cannot contain $B_j$. For $j=0$ this is immediate. Otherwise $R_j$ has already been obtained from $E_{j-1}$, and its required earlier Red positions come from strictly earlier indices than $j-1$. Use the Red argument of §2.4. Now Blue names the route to $E_j$. Every earlier diversion would give a forbidden $B_a$ with $a<j$. The direct option therefore gives $R_{j+1}$. Eventually $R_N$ and all its earlier positions occur, a contradiction. This proves the theorem.

### 2.6 Arithmetic consequences

For clarity, the bound does not presuppose a total Ackermann hierarchy in the base theory. Over elementary arithmetic (EA) fill the table through level $H$ and argument $N$ with all entries saturated at $N$. At a successor step replace $x+1$ by $\min(N,x+1)$, with $N$ absorbing. Use this table for the truncated schedule. Whenever the top entry at $k$ is at least $N-1$, the schedule covers all required indices. All tables, strategies, comparison maps and lists in the argument have sizes bounded by a fixed stack of exponentials in $N$ and can be coded using bounded induction and exponentiation. A successful $N$ thus gives a top entry below $N-1$. Every entry used in that computation is unsaturated, by monotonicity and absorption, so the table restricted to its dependencies certifies an actual computation. Taking $k=k_H$ gives totality of $H\mapsto F_H(k_H)$, and by monotonicity also of $H\mapsto F_H(H)$ for positive $H$.

For the growth comparison, a primitive recursive function of several arguments is bounded by some fixed $F_t$ evaluated at the maximum of its arguments and 2. Initial functions satisfy this directly. In composition, raise all component bounds to the same level and use two iterations at the next level. In primitive recursion, for input bound $n$ the initial value and at most $n$ steps require at most $n+1$ iterations, keeping the original arguments bounded by the running estimate. Two more levels absorb these. Increasing the level once more gives a strict bound. The diagonal therefore dominates every primitive recursive function. In particular no primitive recursive function bounds the least witness for all $k$.

The numerical predicate is elementary under the finite coding. If $I\Sigma_1$ proved $P$, minimization would give a provably total function contradicting [Buss, *Proof Theory of Arithmetic*, Theorem 3.1.1, p. 123](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=45). This also rules out PRA. The stronger arithmetic implication sought is $\mathsf{PA}+P\vdash\operatorname{Con}(\mathsf{ZFC})$, which remains open in this investigation. This argument by itself says little about the distance to ZFC.

## 3. From a wrong color to an actual strategy range

On the infinite board the public game lasts $\omega$ bit pairs, labels and words are unbounded, and the preliminary list is infinite. Drop the $N$ bounds, retain the successor challenge and both strict final bounds, and require a finite cut $m\ge k$. Write $D_i$ for the set of plays dishonest for side $i$, meaning that some word $w$ admits no genuine reply on all nodes:
$$
 x\in D_i\quad\Longleftrightarrow\quad
 \exists w\ \forall u,f\ \exists s\ 
 [s\in T_i(x,u)\ \wedge\ f^*(s)\notin T_{1-i}(x,w)].
$$
Here and below a defect uses a nonempty address. At every play at least one side is honest. Order the trees by root rank with $\infty$ for trees having a branch. An arrow exists exactly from a tree of smaller or equal rank to one of greater or equal rank. For a well-founded target choose suitable children recursively by the rank inequality. For a target with a branch map each level onto that branch. Compare the minimum ranks of the lists. Any set of plays honest for $i$ passes for $i$, by taking genuine replies and finally choosing $m$ large enough.

A set of plays is **compatible with side $i$** if it is contained in $K_\sigma$ for some strategy of side $i$. Two distinct plays are compatible precisely when their first disagreement is an opponent move. The same pairwise criterion suffices for an arbitrary set, since it makes all prescriptions at shared histories consistent.

Consider the following requirement on a coloring $c$ of plays.

> Every countable compact set of plays of color $i$ that is compatible with side $i$ passes for $i$.

This is weaker than testing arbitrary countable compact sets. The test itself does not inspect the strategy. We show that this restricted requirement already forces honesty throughout the main part of a suitable board.

### 3.1 Two displays

Use colors Blue and Red. At $H^i_{j,n}$, $j,n\ge0$, put $d=\max(k,j+1)$. Side $i$ gets the root alone if $u_0=n$, and the path $(d,0)$ otherwise. The other side always gets the single edge 0. At $H^i_\infty$ give $i$ just the root, and the other side the edge 0. At $H^i_{j,\infty}$ the exception never occurs.

At $E^i_s$ give $i$ the single edge 0. For an opposing input $a$ give the other side all paths $(l,0)$ with
$$
 l\ge2,\qquad a\upharpoonright l\text{ is not a prefix of }s .
$$
Here $s$ can be finite or infinite. The lower cutoff 2 leaves time for routing. When $s$ is finite any $a$ gives at least one such path. On a final test for $i$ with $s$ a prefix of $a$, the bound on $g((0))$ implies $m>|s|$.

### 3.2 Who controls which public bits

Number bit pairs starting at 1. The main game starts with $00$. If both choose 1 give both sides a bare root at all inputs. If exactly one chooses 1, let $i$ be the side that chose 0. In this region the following choices are made.

* At pair 2, $i$ can take an immediate display of a bare root for $i$ against the single edge 0, or proceed. A singleton forces this exit to have color $i$.
* At pair 3, $i$ chooses ordinary displays or the four choices below.
* On the ordinary route the opponent's bit at pair 4 selects $H^i$ or $E^i$.
* On the other route pair 4 selects an $H$ display. Its owner is Blue when the bits agree, Red when they differ. The delay parameter is $j=0$ and the finite digit $n$ can be freely coded after pair 4.

For ordinary $H$ the opponent sends $j$ in unary after pair 4, as $1^j0$. An endless sequence of ones gives $H^i_\infty$. After the stop, $i$ sends $n$ in unary, with absence of a stop giving $n=\infty$. For the four choices let the owner send $n$ in the same way directly after pair 4.

For $E$ the opponent proposes a stream of unary blocks after pair 4. Side $i$ can veto a proposed stop using its bit **one pair later**, in which case the attempted block and all later blocks are discarded. Bits of $i$ answering a proposed 1 are ignored. The completed digits form $s$. This convention works for both move orders.

The first four pairs suffice for all weight-one decisions. At stage $b\ge2$, an $H$ observation needs at most $4+b+(b+1)$ pairs whenever $d\le b$, and the delayed path is invisible otherwise. For $E$ at label $l\le b$ one only compares the first $l$ blocks against specified digits at most $b$. A block larger than the required digit is detectable immediately after that digit's possible stop. Thus $4+b(b+1)+1\le4b^2$ pairs suffice, including the veto. The $l$th test reads only $l$ word digits. These are legal displays on the original clock.

### 3.3 Forcing the auxiliary colors by compatible pairs

On the four-choice route read the following cycle in order, with the last row returning to the first. Hold every earlier bit fixed.

| Pair 4 | Owner | Next pair | Player moving at first difference |
| --- | --- | --- | --- |
| 00 | Blue | 10 | Blue |
| 10 | Red | 11 | Red |
| 11 | Blue | 01 | Blue |
| 01 | Red | 00 | Red |

Every finite $n$ in these four choices is forced to have its owner's color. Prove this simultaneously for all four choices by induction on $n$. For $n=0$, on the wrong side the zero challenge at the center fails, since its edge cannot map to the bare root. For $n>0$ take an occurrence of $n-1$ in the next row as feeder zero. It already has the opposite color. Its delay is $k$, so any successful cut forces its first digit to equal $n-1$. Use $w_0=\min(n,p_0+1)$, where $p_0$ is the feeder's proposed digit. At the center the wrong side again fails. The two plays first differ at a move of the owner of the challenged display. Thus they are compatible for the supposed wrong color. This proves the induction even when copies of the same display could initially have different colors.

Every ordinary $H^i_{j,n}$ for finite $n$ is now forced to have color $i$. For $n>0$ use the same feeder argument with the four-choice route, first differing at $i$'s pair 3 bit. For $n=0$ or $H^i_\infty$ use the zero challenge. Every ordinary $E^i_s$ for finite $s$ is likewise forced. If colored oppositely, use it as center and a four-choice display of the wrong color with digit $a=\max(2,|s|+1)$ as final play. The final answer must have $v_0=a<m$. The center must then show the path $(a,0)$ on the wrong side, which cannot map into one edge. Again the two plays are compatible with the side being tested.

### 3.4 One strategy can contain all the witnesses it needs

Take a main play $x$ dishonest for $i$, with defeating word $w$. The following construction uses no information about its color. On the main route let the strategy agree with $x$ along that play. On the unilateral route for $i$ proceed to the ordinary displays. Prescribe the following moves there.

**Feeders.** When the opponent names $j$, output $n_j=\max(0,w_j-1)$. With fixed unused bits, choose one play $x_j$ for each such request and their limit $H^i_\infty$. The limit exists since the digit is sent only after the index ends. A successful cut forces $p_j=n_j$ for $j<m$, since $\max(k,j+1)\le m$. The challenge $w'_j=\min(w_j,p_j+1)$ is legal and agrees with $w$ up to every successful cut.

**Final tests.** Form a tree $S$ of possible prefixes of a transmitted middle reply at $x$ to the intended $w$. At length $l$ reject a prefix as soon as it exhibits a defect using source and image addresses both of weight at most $l$, and with all required source digits and map values decoded. Rejections persist. Every infinite path would give a genuine answer, so $S$ is well-founded. Include the empty prefix.

On the $E$ route veto exactly those proposed completions that would leave $S$. Every completed string is finite. Every $s\in S$ occurs on the canonical proposal of its unary blocks followed by ones, with no veto. Take these canonical plays. They form a countable compact set. In fact a limit of proposals with infinitely many completed blocks would give an infinite path in $S$. A limit with finitely many completed blocks has its last finite prefix in $S$ and is again canonical. Use zeros for unused bits, including the responses to proposed ones.

All the chosen plays, including $x$, are compatible with the **same** strategy. The only divergence from the main route at the first pair is the opponent's. The opponent also chooses the ordinary display type and the feeder index or proposed blocks. The two compact families and $x$ have compact union $C$.

Now use the indicated feeders, center $x$ and clipped challenge. After the proposed $R$, let $s$ be the longest prefix of $[R]$ in $S$. Choose its canonical $E^i_s$ last. Success forces $m>|s|$. But a middle reply passing at $m$ has $[R]\upharpoonright m\in S$. Every check then uses a target address of weight at most $m$, so the agreement of $w'$ and $w$ through $m$ suffices. This contradicts maximality.

Consequently $C$ fails for $i$, and so does the entire range of this strategy. Since §3.3 forces all auxiliary plays in $C$ to have color $i$, the restricted coloring requirement rules out color $i$ at $x$. **All main plays must receive an honest color.** It suffices to use only the countable compact subsets just constructed and the singleton and pair tests in §3.3.

### 3.5 A universal board where the center is the only dishonest play

Here is a concrete choice of the main route. At every input include the path of zeros of length $L=\max(k,3)$. When $u_0=0$ include the infinite path of zeros. At other words let the tail of $u$ choose a section in an arbitrary coded tree on pairs of natural strings. Use the Blue bit stream after pair 1 to code the two trees, one bit per nonempty address pair in a fixed enumeration including the side. Use the following rule whether or not the streams agree.

For a node of length $e$ check all nonempty prefix pairs of equal length at most $e-1$ using the tail of $u$ and the proposed path, whose code index is among the first $e$ bits. Require each such bit to be 1. To guarantee that any disagreement makes *both* lists have branches at every word, also include the following extra paths. If the first disagreement is at stream bit $p$ (one-based), include the infinite path starting with label $p+1$ followed by zeros. The first edge has weight $p+1$, so this addition is legal. All unions include the root and all prefixes. For the branch with $u_0=0$ the section checks can simply be omitted.

On agreeing plays $x(z)$ with both streams $z$, the section has a branch exactly when its original coded tree section does. Each missing bit on a branch is eventually checked. The finite padding has no effect on branches. Every main play passes as a singleton for both sides at $m=L$, using zero inputs and mapping every edge to 0. Both sides also have genuine replies against the zero word. At a disagreement both are honest.

For $x(z)\in D_i$, let the strategy in §3.4 write the prescribed stream $z$ regardless of the opponent on the main route. Every other main play in its range is then a disagreement. Every auxiliary play in its range is honest for $i$, even with arbitrary unused bits. We have proved the following equivalence on agreeing plays.
$$
 x\in D_i\quad\Longleftrightarrow\quad
 \exists\sigma\ \big[x\in K_\sigma,\ K_\sigma\setminus\{x\}
 \text{ is honest for } i,\ K_\sigma\text{ fails for }i\big].
$$
In the forward direction **every singleton** of this range passes for $i$. The reverse direction follows from honest coverage of the entire range if $x$ were honest too.

Yet each player also has a passing strategy on this board. Choose 0 at the opening and take the immediate exit on a unilateral deviation. All remaining plays are main plays, where the zero path of length $L$ works at the common cut $L$. At the exit the owner's source is the bare root. Even if the exit is removed, choosing the ordinary route, $n=0$ and vetoing every stop suffices. The empty $E$ then has target label 2, which fits at $m=L$. This exhibits the difference between a strategy exposing an error and a strategy selected to pass.

**Descriptive complexity.** Each $D_i$ on agreeing plays is complete $\Sigma^1_2$ under continuous reductions. For any $\Sigma^1_2$ predicate use the tree normal form $\exists a$ such that a section is well-founded. Give this family to the opponent of $i$, with the first digit 1 and tail $a$, and give $i$ only trees with branches. This realizes the predicate as dishonesty for $i$. The converse complexity bound follows from the definition. For background see [Jech, §25, especially Theorem 25.12](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/25-descriptive_set_theory.pdf#page=9).

In fact no boldface $\Delta^1_2$ coloring satisfies the restricted requirement. For a universal $\Sigma^1_2$ predicate $U$ and $z=(z_0,z_1)$ use both lists to realize $U(z_i,z)$ as existence of a well-founded tree on list $i$. Denote the resulting agreeing play by $x_z$, a continuous function of $z$. If both color classes were $\Sigma^1_2$, take $z_i$ to code the predicate that $x_z$ has color $1-i$. At this pair exactly the side opposite the assigned color has a well-founded tree. That side alone is honest, a contradiction.

### 3.6 The remaining quantifier and the Woodin comparison

Use $k=2$. For every arithmetically presented infinite public board ask for a coloring satisfying the restricted requirement of §3 and for which playing for one's own color is determined. Call this infinite assertion $C_{\rm comp}$. It is equiconsistent over ZFC with a Woodin cardinal.

For the lower bound, use the routing in §§3.2–3.4. Replace only the main route by a given lightface $\Delta^1_2$ bit game on the moves after pair 1. For each side represent its payoff by existence of a well-founded section using a recursive tree on the payoff play, choice real and path. At length $e$ check prefixes on the first $e$ bits of game play, input digits and path labels. This fits the clock, and one may pad both lists by the fixed finite zero path. Exactly the winning side has a well-founded section. The proof of §3.4 applies to each main play without requiring any common stream. A coloring meeting the restricted requirement must therefore give the correct payoff on that entire route. Either player who unilaterally deviates against a main choice can be defeated by the other player's bare-root exit. A winning strategy thus restricts to a winning strategy of the given game. Integer moves can also be played by unary blocks on the moving player's turns with intervening dummy turns and loss for stalling. Decoding and the stall convention preserve lightface $\Delta^1_2$. By [Koellner and Woodin, Theorem 6.1, p. 145](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=145), this determinacy hypothesis gives an inner model with a Woodin cardinal.

For the upper bound use the collapse extension by $\operatorname{Col}(\omega,\delta)$ for a Woodin $\delta$. For each arithmetic rule represent the two disjoint failure sets $D_i$ by projections of ground-model trees in the extension. A witness gives the defeating input and an ordinal ranking of the countable tree searching for a reply, using ordinals below the ground-model $\delta^+$, now $\omega_1$. By [Neeman, Corollary 6.10 and the proof of Lemma 6.11, p. 55](https://www.math.ucla.edu/~ineeman/detLR.pdf#page=55), Red can avoid Red's failure in the extension or Blue can force that projection in the ground model. In the second case Blue still avoids Blue's failure in the extension. Otherwise the ground-model tree of plays following that strategy with witnesses for Blue's failure would have a branch in the extension, hence already in the ground model. The two witnesses would persist, violating disjointness. Color every play of the resulting strategy by its side and elsewhere choose an honest side. This gives a determined coloring even with the unrestricted compact tests.

Compare this to checking only **whole monochromatic strategy ranges** in a determined coloring. That version is equivalent on each board to existence of one passing strategy. From a passing strategy color its closed range by its side and everything else oppositely. Every opposing strategy intersects the range in their joint play. Every entirely monochromatic range therefore passes by heredity. Conversely a winning strategy for such a coloring passes. The distinction is precisely whether one can test a compact monochromatic subset of a range containing other colors.

### 3.7 A finite separation at every size

This gives a short reason to abandon one proposed implication. For **every** $2\le k<N$ there is a single finite board with both of the following properties.

* Both sides have passing strategies.
* Every coloring fails on a monochromatic singleton or a monochromatic pair compatible with a strategy of its color.

Unless the first public pair is 11, give both players just the root at all inputs. Either player can force this by playing 0. After 11 use pair 2 for the four-cycle in §3.3. The owner receives the bare root at $u_0=n$ and the two-edge path $(k,0)$ otherwise. The nonowner receives the edge 0. The owner sends $n$ after pair 2 by counting initial ones, stopping at the first zero or at $N$. The label 0 is determined at pair 2. Testing the owner's delayed edge against $u_0$ needs at most $u_0+1$ further bits, which fits by stage $\max(k,u_0)$.

The compatible-pair induction of §3.3 forces the owner's color all the way from $n=0$ to $n=N$. But an owner at $n=N$ cannot pass even the singleton. Its final word must have $v_0=N$ and $v_0<m\le N$. This contradiction uses only one input digit and height at most two. For the smallest instance $k=2,N=3$, the four rows force successive digits $0,1,2,3$, then the last singleton fails.

The separation does not depend on adding an unused region. Remove the first pair altogether and run the cycle immediately. Red can still guarantee a pass by always choosing the bit opposite Blue's at the first pair, taking ownership and sending $n=0$. Every Red source can then be just the root. The coloring contradiction is unchanged. The optional neutral region above makes both players able to pass.

Thus a passing strategy cannot in general be converted into a globally correct coloring **of that finite board**, even with both compatibility and a two-play limit. This leaves open reductions that change the board or use consistency of answers across different sizes. The infinite result is different because the final digit has no maximum there.

## 4. A ZFC proof and its obstruction

On an infinite board with fixed $k$, define the following predicates separately for each side $i$.

* $A_i(y)$ holds if some incoming word admits no final answer at any finite cut with the two strict bounds.
* $Z_i(x)$ holds if there is no fixed $n$ for which, at each depth $M\ge k$, some reply to zero starts with $n$ and passes through $M$. The replies may depend on $M$.
* $R_i(\sigma,x,w)$ holds if $x\in K_\sigma$ and no proposed middle reply at $x$ to $w$ works for every $y\in K_\sigma$. Here working means that some cut and final answer pass the middle and final tests, ignoring feeders. The cut and final answer may depend on $y$.

Then $A_i$ is analytic, $Z_i$ Borel and $R_i$ closed. A particular success through a finite cut depends on finitely many coordinates, even if it uses large image labels. For a fixed proposed middle reply the existence of a successful final completion is open. To require this for every $y\in K_\sigma$, parametrize the opponent by an arbitrary infinite bit stream and use the continuity of play and compactness of the stream space. The condition remains open. Existentially projecting the middle proposal preserves openness. Also $x\in K_\sigma$ is closed, giving the assertion about $R_i$.

Write
$$
 S_i=\{\sigma:K_\sigma\cap A_i=\varnothing\},\qquad
 J_i=A_i\cup Z_i\cup\{x:\exists \sigma\in S_i\ \exists w\ R_i(\sigma,x,w)\}.
$$

**ZFC theorem.** If both $S_i$ are analytic, there is a passing strategy.

Indeed $J_i$ is then analytic. It is contained in $D_i$. An honest play admits genuine replies to zero and to every final input, the latter with a sufficiently large cut. At an honest center a genuine middle reply works for every final play in any $K_\sigma$ with $\sigma\in S_i$. Thus $J_0$ and $J_1$ are disjoint. Separate them by a Borel set and use Borel determinacy to obtain a strategy avoiding its own $J_i$. See [Jech, §25, separation of analytic sets](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/25-descriptive_set_theory.pdf) and [Tserunyan, Theorem 13.18](https://www.math.mcgill.ca/atserunyan/Teaching_notes/dst_lectures.pdf#page=56).

For its given feeder list and center choose digits $n_j$ witnessing failure of $Z_i$ on the feeders. For each $w$ in the compact product $\prod_j[0,n_j+1]$ a middle answer works, since the strategy belongs to $S_i$ and avoids $J_i$. First cover the final plays by finitely many neighborhoods using this same middle answer, and then cover the product of possible $w$ by finitely many neighborhoods with these choices. Let $M$ be the largest cut used. Choose feeder answers with the specified digits through $M$ before the challenge is made. The choices work in the original order of play.

**Finite consequence.** In particular if $A_i$ is $F_\sigma$ then $S_i$ is $G_\delta$, since the strategies whose compact range hits a fixed closed set form a closed set. Suppose for each $k$ the lists read at most the first $b(k)$ input digits for some prescribed finite $b(k)$. There are only countably many input prefixes on the infinite board. For each fixed one, having no successful final answer is closed. Both $A_i$ are therefore $F_\sigma$. This argument even works if the map from incoming word to target tree is locally constant at every word for each fixed play, without a common prefix bound, since an eventually zero word then witnesses any failure. For the finite corollary we use the fixed bound so that it survives limits of boards.

If there were bad finite boards of every size for a fixed $k$, their restrictions would form a finitely branching tree with an infinite branch. Restrict by retaining the smaller digit alphabet, shorter public plays, smaller addresses and the corresponding input prefixes. A passing smaller strategy would still pass in an extension by ignoring additional moves and padding proposals. The old feeder digits have room for their successors, extra feeders are never tested and the transmission order on the relevant entries is unchanged. Hence badness is inherited by restrictions.

The infinite branch gives an infinite board of the same input bound, so choose a passing strategy. To extract a finite size, freeze successful feeder proposals for each list and center. Compactness over final plays and then the product of challenges gives finitely many middle and final proposals, cuts and cylinders as above. These remain valid near the given list and center with the same initial proposals. Cover the compact space of lists and centers by finitely many such neighborhoods. Only finitely many entries and coordinates are used, including the feeder digits that specify the challenge cylinders. Choose $N$ larger than all the needed cuts, entries and coordinates, with room for successors and all public bits. Any finite list of compatible plays extends to an infinite one. Retain the indicated entries and use zeros for unused proposals or coordinates. A challenge can be padded to the original box on coordinates outside the finitely many cylinders. This passes on a finite restriction, a contradiction.

### 4.1 Even simple terminal failure sets can defeat this proof

On the universal board in §3.5 both $A_i$ are $G_\delta$. Here are the details.

* Main plays have neither failure. On immediate exits and the identical-tree branch the classification is constant on the corresponding basic region.
* On $E^i_s$ the owner has a terminal failure exactly when $s$ is infinite. This is $G_\delta$, by requiring arbitrarily many completed blocks. The nonowner admits a final answer precisely when there is an $m\ge k$ with $|s|\ge m$ and $s_0<m$. The word must match $s$ through $m$ to avoid a visible two-edge source path. Existence of such an $m$ is open.
* On the $H^i$ route the owner has a terminal failure exactly for $j$ finite with $d=k$ and $n=\infty$. This is closed, since only finitely many $j$ qualify. For $j$ finite and $d>k$ the delayed path can be hidden at $k$. The other side has a failure when $j=\infty$ or when $j,n$ are both finite. The latter two alternatives are respectively closed and open. In the four-choice region use the same analysis with $j=0$.

Nevertheless, each $S_i$ is complete coanalytic. For a tree $S$ on natural numbers containing the root, write a fixed main stream, use the ordinary routes, always send $n=0$ in the $H$ case, and veto exactly the proposed stops leaving $S$ in the $E$ case. This is continuous as a function from tree codes to strategy codes. Its range avoids $A_i$ exactly when $S$ is well-founded. An infinite path would let the opponent produce an infinite $s$, while a well-founded tree forces every completed $s$ to be finite. Membership in $S_i$ is coanalytic directly from its definition.

There is a stronger obstruction. On the agreeing main plays of this board,
$$
 J_i=D_i.
$$
For the nontrivial inclusion take the strategy from §3.5 for a dishonest $x$. Its range avoids $A_i$ and $Z_i$, and every singleton passes. The final tests in §3.4 defeat each middle reply even if the actual intended $w$ is used with no clipping. Thus $R_i(\sigma,x,w)$ holds. The strategy also realizes a genuine failure of the complete test at this center with legal feeders. Consequently even restricting the search to strategies on which every singleton passes and both preliminary and terminal failures are absent leaves the center obstruction complete $\Sigma^1_2$. No analytic family of terminal-safe strategies can collectively witness all these center errors by $R_i$, since that would give an analytic projection.

This diagnoses the specific failure of the separation proof. It cannot rule out choosing a particular passing strategy in ZFC. In fact §3.5 supplies two.

## 5. Checks, comparisons and decision

Run `python3 check-diagonal-stages.py` with assertions enabled. It constructs both paths, searches for actual edge maps with a fixed or capped image of the 0 edge, and compares the recursive public schedule with a separately evaluated saturated table. It also checks the first-disagreement cycle, the finite prefix veto protocol and the public bit budgets on small parameters. The run covered 174 truncated schedules with 21,177 direct options, 1,660 comparisons for packets below the last threshold, 5,120 binary proposal streams across five finite trees and 53,031 digit and cut cases for §3.7. The checks are local and do not search arbitrary strategies or prove the theorems.

The closest project comparison is §§4–7 of `woodin-diagonal.md`. That argument used unrestricted compact families and one block of public choices. Here the same numerical rule admits iterated choices, and the infinite obstruction uses only compatible subsets. The one-Woodin upper bound for $P$ itself follows by taking the leftmost infinite path through a hypothetical computable tree of bad boards in §4. This path is arithmetic, since extendibility is decided with the halting set. It persists in the collapse extension of §3.6, where an honest strategy and the finite restriction argument of §4 contradict badness. The conclusion is arithmetic and absolute back to the ground universe. The ordinary proof-theoretic growth comparison and the descriptive set theory inputs are standard. The closest outside comparisons from the earlier review are [Friedman on strategy invariance](https://fomarchive.ugent.be/2010-June/014827.html), [Taranovsky, Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html) and [Miller on countably infinite dimensional analytic hypergraphs](https://glimmeffros.github.io/publications/infinitedimensional.pdf). I have no priority claim.

**Decision — simplify the full problem and redirect away from two special cases.** Section 3.7 rules out the direct finite conversion on the same board. Set aside the bounded-input fragment as a large-cardinal target. Its fast growth is compatible with a ZFC proof. The finite objects remain ordinary trees and maps, with no satisfaction tests or model witnesses. The unresolved feature is whether unbounded word dependence can constrain the *choice* of strategy. The four-choice construction forces colors for a family of plays but lets a player suppress that family. Any proposed reversal needs a reason why every passing strategy, or a strategy canonically recoverable from it, must retain sufficiently many such plays. Simply putting a witness family inside one possible strategy has now been tried and is insufficient.
