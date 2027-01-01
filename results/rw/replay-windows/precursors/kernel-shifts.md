> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/kernel-shifts.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Endomorphisms that preserve losing positions

Large cardinals project · 26 December 2026 · Proof draft for review

**Question.** Can one legal word of length $n$ have $n$ distinct letters such that every deletion of a letter is implemented by an endomorphism preserving the outcomes of all games defined by binary terms? The maps act on the whole algebra. A separate, elementary rule generates the vocabulary before we ask about its endomorphisms.

I get the following bounds over ZFC for the assertion $K$ that this works for every $n\ge 2$. Write $S_k$ for the existence of a $k$-subtle cardinal and $T=\mathsf{ZFC}+\{S_k:k=1,2,\ldots\}$.

$$
\boxed{\quad (\forall k\ge 1\ S_k)\quad\Longrightarrow\quad K
       \quad\Longrightarrow\quad \operatorname{Con}(T).\quad}
$$

The left hypothesis is one internally quantified assertion. The theory on the right has one axiom per standard positive integer. A single Woodin suffices, as does a measurable. The lower bound would rule out a ZFC proof, assuming consistency of $T$. The proof uses Friedman's existing reversal from order-invariant relations. I have not established a Woodin-level lower bound, an equivalence with a published principle, or a reversal over PA.

For words of length two, the minimum alphabet size is **eight**. The upper example is computer checked, and the lower bound is by hand. The main cost of the general result is a closure rule during vocabulary generation. Without it the minimum drops to three, and the general lower bound is open here.

## 1. The finite question

**Words.** Take a finite alphabet $X=\{0,\ldots,m-1\}$. A vocabulary $W\subseteq X^n$ contains the constant words and, with each word, contains every word on its letters. Write $h(x)=\max_i x_i$. Adjoin a separate symbol $\bot$, distinct from the letter 0.

**Algebra.** Name $\bot$, cyclic rotation $\rho$ and the following ternary operation.
$$
 B(x,y,z)=
 \begin{cases}
 \bot & x,y,z\in W,\quad h(y),h(z)\le h(x),\quad y_1\le z_1,\\
 x & \text{otherwise}.
 \end{cases}
$$
Rotation fixes $\bot$. One can use a single ternary operation with the constant by taking $\rho B$ instead. Putting $y=z=\bot$ gives rotation, and $n-1$ further rotations recover $B$.

**Games.** For each binary term $t$ in these operations, play on the words. From $x$ one can move to $y$ just when
$$h(y)<h(x)\quad\text{and}\quad t(x,y)=x.$$
A player unable to move loses. Solve in increasing order of height. Write $L_t$ for the set of losing positions. This is the kernel of the directed game graph. No two members are connected by a move, and every vertex outside it has a move into it. At a winning word, the first winning reply means the lexicographically first legal move to a member of $L_t$.

**Generate the vocabulary.** Start from any finite list of seed words, add the constants and close under making words on the letters of each individual word. Apply the following rule simultaneously for all words and games.

> If $y$ is the first winning reply to $x$, replace every occurrence of the largest letter of $x$ by any one letter of $y$ and include the resulting word.

Again include every word on the letters of each new word. Recompute the games and repeat until unchanged. There are at most $m^n$ strict enlargements. No moves or outcomes are supplied with the seed. There are only finitely many term games, explicitly bounded in §2. The family includes a vocabulary for every seed and every $m,n$. Equivalently, a vocabulary belongs to the family exactly when it is closed under the displayed rule, since it can itself be the seed. I make no claim of monotonicity of the first replies as the seed grows.

**Maps.** A kernel-preserving endomorphism $f$ is an ordinary endomorphism of this algebra satisfying
$$
 f(x)\ne\bot\quad\Longrightarrow\quad
 (x\in L_t\ \longleftrightarrow\ f(x)\in L_t)
 \qquad\text{for every }x\in W\text{ and every binary term }t.
$$
These maps form a monoid. They are exactly the endomorphisms of the expansion by the unary functions that keep a losing word and send everything else to $\bot$, one function for each distinct game. All these tables are determined by the starting data.

**The principle $K$.** For each $n\ge2$, some generated algebra has a word $p_1\cdots p_n$ with $p_1<\cdots<p_n$ and kernel-preserving endomorphisms $f_i$, $1\le i<n$, with the following action.

* Erase words of height $\ge p_n$ to $\bot$, and keep every other word nonzero.
* For each $f_i$ fix every letter below $p_i$. Send $p_j$ to $p_{j+1}$ for $i\le j<n$.

Action on letters means action on constant words. Thus the images of the first $n-1$ marks omit whichever mark we choose. The last omission is given by truncating the identity. The first map alone iterates along the whole list of marks. All identities are checked everywhere, including inputs that are erased.

This is a single $\Pi^0_2$ sentence. A finite code for the alphabet, seed, marks and maps has a primitive recursive check. One may even enumerate every seed and every map at each fixed $m,n$. The unbounded question concerns how large a word can admit these shifts.

## 2. What the operations do

**Classification.** Each endomorphism is induced by a strictly increasing map $e:[0,d)\to X$ taking legal words on its domain to legal words. Apply it letter by letter to those words and send the rest to $\bot$.

Indeed, if $x$ survives, $B(x,y,y)$ shows that every $y$ with $h(y)\le h(x)$ survives and has image height at most $h(f(x))$. For surviving words the reverse comparison also follows from this test, so strict height comparisons are preserved. The live heights form an initial segment. Rotation makes the image of a live constant word constant, giving $e$. For a live word $x$, compare each rotated first letter against its own constant word in both directions using $B$ with anchor $x$. Both comparisons must still hold. This determines $f(x)$ coordinatewise. Conversely the indicated substitution respects the guard and comparison whenever $x$ survives. If $x$ is erased both sides give $\bot$.

**Expressiveness.** The games are exactly the unions of relative order patterns, with ties, on $(x,y)$ subject to $h(y)<h(x)$. A term returns $\bot$ or a rotation of an input, with the choice determined by the pattern. For the converse, represent true by $x$ and false by $\bot$. For such values $u,v$ the term $B(x,u,v)$ gives NAND. Negating $B(x,\rho^a u,\rho^b v)$ for $u,v\in\{x,y\}$ tests the corresponding inequality, since both heights pass the guard. Boolean combinations give all patterns. This proves the assertion and bounds the game count by $2^{(2n)^{2n}}$.

This observation cuts both ways. The vocabulary and endomorphisms are ordinary finite objects. The term language nevertheless has all the expressive power of arbitrary order-invariant move rules. It is important to count that as part of the complexity of this proposal.

## 3. The first nontrivial size

For $n=2$ take $X=\{0,\ldots,7\}$ and allow all pairs except those joining 5 to 6 or 7 in either direction. Equivalently take the pairs on $\{0,1,2,3,4,5\}$ and the pairs on $\{0,1,2,3,4,6,7\}$. Use marks $6,7$. Fix 0 through 5, send 6 to 7, and erase every word containing 7.

The companion program checks that the 60 words are already closed under replacement and verifies the homomorphism on all $61^3$ triples. The decreasing pairs of words realize 29 order patterns. A reduced ordered Boolean decision diagram assigns one bit to each pattern. For each word $x$ it computes
$$
 L(x)=\bigwedge_{h(y)<h(x)}
       \neg\big(b_{\operatorname{pat}(x,y)}\land L(y)\big).
$$
Keeping the running conjunction in lexicographic order also gives a Boolean formula for each possible first winning reply. Equality of node identifiers in the same reduced diagram checks equality of functions over all $2^{29}=536{,}870{,}912$ games. This example even carries the first replies correctly. The program cross-checks its symbolic solver by direct enumeration on a smaller vocabulary.

### Why seven letters cannot work

Suppose the marks are $p<q$. Write $A(a,b)=(a,b)$ and $D(a,b)=(b,a)$ for $a<b$, and $C(a)=(a,a)$. Say $a,b$ are joined if both orders of the pair are legal. All games used below are order-pattern games. Only listed moves are allowed, always with a strict drop in height.

First, $p>0$ by the game allowing all moves to lower constants. Also **$p-1$ cannot be joined to $p$**. Allow only ascending pairs to move to a constant strictly between their endpoints. The shift would turn the losing pair $(p-1,p)$ into a winning pair $(p-1,q)$.

Two consequences of replacement will be used repeatedly.

* If $D(p,q)$ has first winning reply containing $a<p$, then $a$ is joined to $p$.
* If $a$ is joined to $p$ and $a+1<p$, then $a$ is joined to $a+1$. Use $A(a,p)$ in the game moving only from ascending pairs to interior constants. Its first winning reply is $C(a+1)$.

We force successively the neighbors $0,1,2,3,4$ of $p$. After forcing $j$ the forbidden pair above implies $p\ge j+2$.

1. From descending pairs allow just constants below their smaller endpoint. The first reply at $D(p,q)$ is $C(0)$.
2. From descending pairs allow all ascending pairs below their smaller endpoint. The first reply is $A(0,1)$, legal by the second consequence.
3. Keep those moves. Also let $A(a,b)$ move to $C(a)$, and constants move to all lower constants. Now exactly $C(0)$ loses among constants. Thus the first winning reply at the root is $A(1,2)$.
4. Keep the descending and ascending moves from step 3, and instead let constants move to all descending pairs below them. $D(0,1)$ loses, so exactly $C(0),C(1)$ lose among constants. The root's first winning reply is $A(2,3)$.
5. We now have $p\ge5$ and the legal consecutive pairs through $3,4$. Use the following game.
   * $C(a)$ moves to lower constants.
   * $A(a,b)$ moves to ascending pairs below $a$, and to $A(a,d)$ for $a<d<b$.
   * $D(a,b)$ moves to descending pairs below $a$, to $A(c,a)$ for $c<a$, and to $C(a)$.

   The positions $A(0,1)$ and $A(1,2)$ lose. Every descending pair whose smaller endpoint is 0, 1 or 2 wins via $C(0), A(0,1)$ or $A(1,2)$ respectively. But $D(3,4)$ loses. The descending targets below 3 all win, $C(3)$ wins, and each legal $A(c,3)$ wins via one of the two losing ascending pairs. Likewise all legal $A(c,p)$ win, using $A(0,1)$ for $c=0$ or $c\ge2$ and $A(1,2)$ for $c=1$. Hence the lexicographically first winning reply at $D(p,q)$ is $(4,3)$. This forces the neighbor 4.

Consequently $p\ge6$ and $q\ge7$. Together with the checked example this gives the exact minimum.

## 4. Upper bound by indiscernibles

Fix $n$ and assume a $2n$-ineffable cardinal $\lambda$, in the tuple sense of [Friedman, §2](https://arxiv.org/pdf/math/9811187#page=13). This follows from $S_{2n+1}$ by Theorem 2.2. The argument actually gives endomorphisms preserving first winning replies at every surviving word.

On the full vocabulary $\lambda^n$, solve all the order-pattern games by transfinite recursion on height. Lexicographic order on fixed finite tuples of ordinals is a well-order. For each game name the losing predicate and the $n$ coordinate functions of its first winning reply, using the input word itself as the default at a loss. Use the structure on $\lambda$ consisting of these predicates and functions and the order.

**Step 1.** Choose $p_1<\cdots<p_{2n}$ such that increasing sublists of the same length have identical types over any finite parameters below both first entries. To see this, code formulas with finite parameter tuples by ordinals below $\lambda$. There is a club of ordinals closed under this coding. To a $2n$-set assign the subset of its minimum coding true instances on initial sublists, with parameters below the minimum. Ineffability gives a stationary homogeneous set, where agreement is by restriction to the smaller minimum. Intersect with the coding club. Pad any shorter list on the right before comparing it to another. This gives the required property, including for formulas expressing identities between terms.

For the Woodin upper bound alone, a Woodin has a measurable below it. A normal measure on the latter gives a measure-one homogeneous set for each finite-arity two-coloring by the usual diagonal intersection argument. These sets are stationary, so Theorem 2.6 of the same reference gives the required ineffability for every finite arity.

**Step 2.** Let $H_a$ consist of all term values in this structure on the first $a$ generators $p_j$. On $H_{2n-1}$ define $\sigma_i$ for $1\le i<n$ by replacing $p_j$ by $p_{j+1}$ for $j\ge i$ and keeping the earlier generators. Step 1 makes this well defined, strictly increasing and preserving every named predicate and function. It sends $H_a$ into $H_{a+1}$ for $a<2n$. It fixes each value $v<p_i$ in its domain. Indeed the equation of a representing term to $v$ is preserved by shifting the suffix, using $v$ and the earlier generators as low parameters.

**Step 3.** Generate a finite vocabulary of ordinal words. Start with all words on $p_1,\ldots,p_n$. For each word add all its ambient first winning replies, the words obtained by the single-letter replacement in §1, and all words on each resulting support. Continue downwards. Every new support obtained by a reply or replacement has strictly smaller maximum than the source. Close under all words on that support at the same time. The tree of such steps is finitely branching and has no infinite branch by well-foundedness of the ordinals. Thus only finitely many words appear. Their letters lie in $H_n$.

Now close under pointwise images by the $\sigma_i$ of words wholly below $p_n$. This also terminates. A vertex below $p_1$ stays fixed. A vertex in $[p_j,p_{j+1})$ for $j<n$ either stays fixed or goes to at least $p_{j+1}$, since the relevant map then moves $p_j$. Thus an individual vertex undergoes at most $n-1$ strict changes. Fixed steps can be omitted from its trajectory. After $b$ strict changes it lies in $H_{n+b}$, so every map used has sufficient domain. There are finitely many choices of maps and finitely many starting vertices.

Closure under words on each support persists by pulling the word back to the original support. Closure under ambient replies and replacements persists too. The reply has lower height than the original word, so it travels under the same substitution. The substitution preserves the named reply functions, order and equality, and hence also the replacement. These arguments apply at each image step.

**Step 4.** Keep just the letters that occur and renumber them in increasing order. Solving the games anew on this finite vocabulary gives the ambient losses and first winning replies. Induct on height. Every available winning move is an actual ambient winning move by the induction hypothesis, and whenever the ambient player can win its very first winning reply was retained. In particular the final vocabulary is unchanged by the generation rule and can be used as its own seed.

Apply $\sigma_i$ on the words below $p_n$ and erase the rest. The classification in §2 gives actual endomorphisms. Step 4 gives preservation of the kernels. This proves $K$.

## 5. Lower bound by the least winning reply

The reduction targets [Friedman, Lemmas 5.33 and 5.34](https://arxiv.org/pdf/math/9811187#page=51). The point of using a long word is that letters outside the game currently being played can survive a replacement.

Fix a short length $k\ge2$, a requested number $d\ge2$ of marks, and an arbitrary order-invariant relation $R$ on pairs of $k$-tuples of naturals, with $R(x,y)$ implying $h(y)<h(x)$. We will obtain nested finite nonempty sets $B_1\subseteq\cdots\subseteq B_d$, marks $p_1<\cdots<p_d$, and a predicate $P$ on $B_d^k$.

### 5.1. Carrying unused letters in a word

Take a long instance of $K$ of length $n$, specified below. Call a short tuple legal when its letters lie together in some legal long word. Encode a short tuple $x$ by $\widehat x$, appending copies of its last coordinate up to length $n$. On legal short tuples play the game $R$, and let $P(x)$ mean that $x$ wins.

The following long game is a binary term game by §2. From a word $u$ with first $k$ coordinates $x$, allow exactly the moves to $\widehat y$ for which $R(x,y)$. This is a pattern condition and height strictly drops. On padded words the game is the short game. Consequently on *every* legal word beginning with $x$, the outcome is $P(x)$ and its first winning reply, if one exists, is $\widehat y$ for the lexicographically first short winning reply $y$. Padding preserves lexicographic order.

Say that a set $S$ fits if it is contained in the support of one legal word. Suppose $|S|\le n-k$ and $x\in S^k$ wins. Start a word with $x$ and append a list of all of $S$, repeating entries if necessary. The resulting word is legal. For each letter $c$ of the first winning reply to $x$ we conclude
$$
                  (S\setminus\{\max S\})\cup\{c\}\quad\text{fits}.
$$
This uses the actual single-letter rule. We can retain all the letters of the reply one after another if we have enough higher letters to remove.

### 5.2. Obtaining the nested sets

Set $b_1=1$, $b_{i+1}=b_i+1+k b_i^k$, and take
$$
 M=d+k\sum_{i=1}^{d-1} b_i^k,\qquad n=M+k.
$$
Start with the fitting set of the first $M$ marks. Reserve marks $p_{d+1},\ldots,p_M$ to remove. Put $B_1=\{p_1\}$. During phase $i<d$ process every $x\in B_i^k$ that wins. For each of its first reply's $k$ letters use §5.1 once, removing the greatest remaining reserve mark and keeping the new letter. All added letters are below $h(x)\le p_i$. After this phase put the newly added letters, $B_i$ and $p_{i+1}$ together to form $B_{i+1}$.

Throughout, the set of retained letters and unused marks fits and has size at most $M$. The bound $|B_i|\le b_i$ proves that we have enough reserve marks. Thus $\max B_i=p_i$, all of $B_d^k$ is legal, and for $i<d$ and $x\in B_i^k$ we have
$$
 P(x)\quad\longleftrightarrow\quad
 \exists y\in B_{i+1}^k\ (R(x,y)\land\neg P(y)).
$$
Moreover when such a witness exists, the lexicographically first one in $B_d^k$ belongs to $B_{i+1}^k$, since we retained the globally first one in the short game. This gives clauses (i)–(iii) of Lemma 5.33, even without its restriction on the maximum of $x$.

### 5.3. Comparing placements

Take any short tuple of high marks from $p_1,\ldots,p_d$, allowing repetitions, and interleave it with fixed low coordinates from $B_d$ below all the high marks. Moving the high entries to any other placement of the same order type, still above the low coordinates, keeps $P$ unchanged.

It suffices to move one occupied slot $j$ to a vacant neighbor $j+1$, moving all repetitions together. Form a common preimage by keeping the occupied slot at $j$ and lowering all occupied indices above $j+1$ by one. The tuple uses only $B_d$, so its padded word is legal. The shifts omitting $j+1$ and $j$ give the original and moved words respectively. Both fix the low coordinates and both are live there because $d<n$. Kernel preservation gives equality. Connect two placements by sliding each to the rightmost placement, starting with the rightmost occupied slot. These paths always stay above the low coordinates. This is precisely clause (iv).

### 5.4. Where the published proof enters

This supplies the full finite conclusion needed for each $k,R,d$ in Lemma 5.33. Restricting to marked maxima if necessary, apply the compactness argument of Lemma 5.34. It produces the countable ordered predicate with an unbounded sequence of atomic indiscernibles, the specified recursion at marked heights, and least witnesses. The rest of Friedman's Part 5 uses these structures for the order-invariant relations chosen there. I invoke that argument from Lemma 5.34 through [Lemmas 5.84, 5.90 and Theorem 5.91](https://arxiv.org/pdf/math/9811187#page=85) for $\operatorname{Con}(T)$ over ZFC.

The published theorem is stated for Friedman's principles. The argument above enters his proof midway. It does not assert that his theorem names $K$, or that $K$ implies his Proposition A. Verifying the reduction against the hypotheses at that entry point is the main external dependency.

## 6. Without the replacement rule

Let $K^-$ use every vocabulary containing the constant words and closed under making words on a given word's letters. Keep the endomorphism and game requirements literally unchanged. The upper proof still applies. The use of §5.1 to keep a new letter together with previously held ones is the first missing implication in the lower proof.

**At length two, three letters suffice.** Use just $00,11,12,21,22$ on $0,1,2$, with marks 1 and 2. Fix 0, send 1 to 2 and erase words containing 2. Only constants survive. The only lower targets for $11$ and $22$ are constants. Whenever any lower constant is allowed they can move to $00$, which always loses. Thus the shift preserves every kernel. Two letters cannot work because 0 cannot move. The replacement rule would already force $01$ and $10$ from a move $21\to00$.

**A doubly exponential lower bound still holds.** For every $n\ge5$, even in $K^-$, any two marks $a<b$ satisfy
$$
 b-a\ \ge\ 3\cdot 2^{2^n-3}-2.
$$
Here letters are their indices in the full finite alphabet. There is one game witnessing the bound.

Let $s=2^n-3$. Choose distinct patterns $U_0,\ldots,U_s$ of length $n$ on exactly two increasing letters. There are $2^n-2$ such patterns. Choose distinct patterns $V_1,\ldots,V_s$ on exactly four increasing letters. Even using all four letters in the first four slots gives $24\cdot 4^{n-4}$ choices. Write $U_j(a,b)$ for the corresponding word, and similarly for $V_j$. Use just the following moves, whenever the words are legal.

* $U_0(a,b)$ can move to the constant word on $a$.
* $U_{j+1}(a,b)$ can move to any $V_{j+1}(a,c,d,e)$ with $a<c<d<e<b$.
* $V_{j+1}(a,c,d,e)$ can move to $U_j(a,c)$ or $U_j(c,d)$.

Every move lowers height and the rules depend only on order patterns. Both moves out of a legal $V$ are present by the vocabulary condition. Hence a win at $U_{j+1}(a,b)$ requires two winning subintervals $[a,c]$ and $[c,d]$ at level $j$. At level 0 a win requires width at least 1. At successive levels the minimum necessary width satisfies $D_0=1$, $D_{j+1}=2D_j+2$, giving $D_j=3\cdot2^j-2$.

For each fixed $j$, the $U_j$ positions on pairs of marks have the same outcome by the adjacent-slot argument of §5.3, using all $n$ marks and truncation of the identity for the final omission. At level 0 all win. If all win at level $j$, choose any five marks in order as $a,c,d,e,b$. The four-letter word fits, and both its moves go to wins. Thus $U_{j+1}(a,b)$ wins, so all marked pairs win at that level. Induct up to $s$. This proves the claim and gives $m\ge 1+(n-1)D_s$.

This argument explains why simply spacing out a small set of marks is expensive. The same five marks certify a split at every level. After an endomorphism carries that fact to each short marked interval, the actual winning strategies there need room for the entire binary tree. The bound itself is elementary and gives no independence result.

## 7. Controls, comparison and decision

* **Keep replacement and discard kernel preservation.** Use all words on $n$ letters and the evident shifts. This works immediately. The generation rule on its own has no consistency cost.
* **Keep the kernels and allow all words on the alphabet.** No first moved letter is possible. At zero the game allowing all moves to lower constants detects the change. At any positive first moved letter, pair it with its predecessor, repeating entries for length $n$. A game from that two-letter pattern to an interior constant detects the new gap.
* **A single orbit.** Every ordinary endomorphism acts by an increasing substitution and possible erasure. Each letter can only rise, stabilize or disappear. Iterating any one endomorphism on the algebra therefore has eventual period 1. The proof uses different omissions to transport outcomes. This rules out a direct interpretation of growing periods by iterating a single such map. It does not prove a separation from LT over a weak base.
* **Model-fragment check.** The starting data are ordinary finite words. Each seed determines full operation tables and all winners by finite computation. No part of the witness supplies partial products, a truth assignment, chosen replies or approximations to an embedding of a universe. The concern that survives is different. Binary terms can express every order-pattern game, and replacement ensures that first replies can be kept beside unrelated letters. Those two design choices explain why Friedman's proof is accessible.
* **Prior work.** The operation returning its first argument or a distinguished zero has a precedent in [Shallon's graph algebras](https://acta.bibl.u-szeged.hu/38634/1/math_051_fasc_001_002.pdf#page=5). The closest comparison in strength is [Harvey Friedman, *Finite functions and the necessary use of large cardinals*](https://arxiv.org/pdf/math/9811187), especially §§2, 5.2 and 5.3. Compare also [*Order invariant graphs and finite incompleteness*](https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf), where a free family reduces specified sets of vertices under a shift. Here every decreasing game has a uniquely determined kernel on one finite vocabulary, and the same total maps preserve them all. The project's earlier board principle $F$ uses numerical replies from lower rows. Here the maps need preserve only the win/loss bit. I have no priority claim.
* **Upper-bound references.** See [Karagila's large-cardinal notes](https://karagila.org/files/LC-2025.pdf#page=31) for the measurable cardinals below a Woodin, [Jech on normal measures](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/10-measurable_cardinals.pdf#page=12) for homogeneous sets, and Friedman's Theorems 2.1, 2.2 and 2.6 for the finite hierarchy.

**Decision — simplify.** My preferred next target is $K^-$. Can preservation of outcomes alone give the joint legality needed in §5, perhaps with different witnesses? The alternative to try is a ZFC construction using separate supports for the two subintervals in §6, so that each individual game is served without keeping unrelated winning replies together. Proving either would locate the role of replacement. The stronger version $K$ gives a benchmark at the finite subtle hierarchy. Its upper proof only needs a finite list of indiscernibles over lower parameters. It does not need one critical point that reaches arbitrarily far while preserving a given predicate, the feature of Woodinness we originally hoped to isolate.

The companion file is `check-kernel-shifts.py`. Run it under Python 3.10 or later with assertions enabled. It verifies the finite examples and compares the endomorphism classification with exhaustive enumeration on three very small algebras. It does not verify the infinite proof.
