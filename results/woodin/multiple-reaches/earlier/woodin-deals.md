> **Provenance.** Imported 2026-12-31. Source: branch cardinals/woodin-multiple-reaches, commit ec225533b749, path jobs/2026-12-26-woodin-multiple-reaches/earlier/woodin-deals.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# First hits and increasing piles

Large cardinals project · 26 December 2026 · Research draft for review

[Previous interval game](woodin-intervals.md) · [Project question](../../../program/questions-by-cardinal/README.md#woodin)

**Follow-up.** [Removing the recursive score](woodin-deals-audit.md) gives a primitive recursive construction. The lower bound below concerns the scored version.

**Question.** Can you deal marked points from $k$ increasing piles, with the actual positions hidden, so that the order of the deal suffices to predict the results of all the searches? Each turn opens another card. The searches find the positions to be processed on future turns. A successful deck must last until the searches stop, however the piles are interleaved.

The principle $G$ below has a primitive recursive witness check. My proposed bounds over ZFC are

$$
\left[\text{for every positive integer }k\text{ there is an }(\omega\cdot k)\text{-Erdős cardinal}\right]
\ \Longrightarrow\ G\ \Longrightarrow\
\operatorname{Con}\!\left(\mathsf{ZFC}+
   \{\text{there is an }n\text{-subtle cardinal}:n=1,2,\ldots\}\right).
$$

The upper assumption is a single internally quantified assertion, and a single $\omega^2$-Erdős cardinal suffices. A measurable cardinal also suffices. The lower implication uses the second half of Friedman's 1998 argument. I have not formalized that implication in PA or established that the adaptive rule increases consistency strength. The result points toward Erdős cardinals. It does not isolate a Woodin cardinal.

**Why keep this version?** The turns in one interval must visit enough positions to solve an entire smaller instance of the search problem. Those turns supply fresh positions for a larger instance in the next interval. Theorem 2 gives an iteration bound on the size of the deck. A single static scan gives the existing consistency lower bound. The repeated increase in arity is the part whose logical strength remains to be identified.

## 1. The finite problem

### What is a search?

Take a finite linear order $X$ with a family $\mathcal A$ of allowed sets, closed under subsets and containing every singleton. Call an allowed set a face and the set of distinct entries of a tuple its support. An $r$-row is an ordered $r$-tuple whose set of entries is allowed. Repetitions are permitted. Write $|a|=\max a$ for the height of a row.

Choose positive integers $r,t$ and **any set $P$ of order patterns with ties** on $r+rt+t$ places. Here a pattern simply says how each pair of entries compares. Compute the following table in increasing order of height, separately for each such choice.

At row $a$, list in lexicographic order all packets $(b_1,\ldots,b_t)$ of $r$-rows satisfying

$$
|b_i|<|a|\quad(1\le i\le t),\qquad
  \operatorname{pat}\big(a,b_1,\ldots,b_t,f(b_1),\ldots,f(b_t)\big)\in P .
$$

Concatenate the tuples in the indicated order. The **key** of a packet is the first entry of $b_1$. Set $f(a)$ to the key of the first packet, or to $|a|$ for an empty list. The recursion uses this unrestricted first key throughout.

A query on $a$ asks for the first packet with key in an open interval. It returns the whole packet or reports failure. The packet list can be viewed as a binary word on ordered candidates, marking the successful ones. Different searches can use each other's returned positions as endpoints.

**Scan.** Given a set $D$ of positions and a positive integer $s$, perform all queries with $1\le r,t\le s$, all $P$, each allowed $a$ on $D$ and endpoints in $D\cup\{-\infty,+\infty\}$ in increasing order. Rows used as witnesses range over the board, even outside $D$. Record which proposed rows are allowed, hits and failures, and all returned entries. Call the set of returned positions $U_s(D)$.

For example, at $r=t=1$ take $P$ to accept every pattern. At position 8 on $X=\{0,\ldots,9\}$ the unrestricted first key is 0. The query with endpoints 2 and 7 returns 3. The unrestricted first key used in computing subsequent rows is still 0.

### The deal

Mark a set $E\in\mathcal A$ of $m\ge k$ positions. A partial deal is a list of distinct marks with no decreasing subsequence of length $k+1$. Equivalently, one can distribute its entries among $k$ piles in which each successive entry increases. Indeed, assign an entry to the pile indexed by the length of the longest decreasing subsequence ending there. A full deal uses all $m$ marks.

Deal the first $k$ cards. Put those positions into the pending set $D$, with $s=k$ cards dealt. While $D$ is nonempty,

1. Set $h=\max D$. Scan $D$ with bound $s$.
2. Remove $h$ and add all returned entries below $h$.
3. Draw the next card $e$. Keep it pending if $e<h$. Increase $s$ by one.

In a single formula the update using the old values of $D,s,h$ is

$$
D\longleftarrow (D\cup U_s(D)\cup\{e\})\cap X_{<h}.
$$

Thus each turn asks for a card, even when the scan found nothing. A card above the cutoff still increases the allowed arity. Every turn strictly decreases the pending maximum if there is a next turn.

**The two winning conditions.**

* **Replaying.** On any two partial deals of the same order pattern and length at least $k$, the complete records agree up to increasing relabeling. The relabeling must carry each dealt mark, pending set, removed maximum and queried packet entry to the corresponding one. It preserves all orders and ties across the record. The same rows must be allowed and the same queries must fail. Sort the two lists of dealt marks. At the first slot where they differ let $c$ be the smaller of the two marks. Every pair of corresponding recorded positions $u,v$ must satisfy $\min(u,v)<c\Rightarrow u=v$. For identical lists the records must be identical.
* **Endurance.** On every full deal the pending set empties without a request for an additional card beyond the deck.

For a partial deal run until the process stops or asks for the first missing card. Include that last scan if it asks for a missing card. If it stops early include the unused presented marks only as comparison points. Replaying applies to every finite legal prefix, even one which cannot be extended to a full deal in the chosen deck. This convention avoids dependence on how many unused positions happen to fit in a particular gap.

**$G$. For every $k\ge1$ there are $X,\mathcal A,E$ satisfying both conditions.**

There is no input round bound. The order, allowed sets and marks are all that a witness contains. One can number the positions in order. Pattern tables, packet lists and deals can be enumerated by bounded finite loops, and the update takes at most $|X|$ turns before stopping or running out of cards. The increasing bijection of two finite records, when it exists, is fixed by the ranks of the recorded positions. Hence this is one $\Pi^0_2$ sentence.

### The first exact case

For $k=1$ take $X=\{0,1,2,3\}$, all subsets allowed and $E=\{1,2,3\}$. The first scan at any positive $x$ has $r=t=1$. If a rule accepts $x>b=f(b)$ its first packet is at 0. Otherwise induction gives only default values and no hits. Windows with the one endpoint $x$ add nothing new. The union of hits is exactly $\{0\}$. The second scan at 0 has no lower rows. Both subsequent cards are higher than the respective maxima. Thus three marks work. One fails immediately. With two, marking zero breaks replaying on the first scan, and avoiding zero forces a third draw. The minimum is three.

## 2. A proof of the upper bound

**Theorem 1.** For input $k$, an $(\omega\cdot k)$-Erdős cardinal suffices.

Use the regressive formulation in Definition 4.14 of [Nielsen and Welch](https://people.maths.bris.ac.uk/~mapdw/games-ramsey-like-cardinals.pdf#page=19). We give the homogeneity argument explicitly to identify the exact order type needed. Work on the full ordinal board below the cardinal $\kappa$, with every finite set allowed. The search recursions are well defined by ordinal height. A scan of a finite set still returns only finitely many packets. The lexicographic order on tuples of any one finite length is a well-order. For this proof search the successful packets directly in that well-order, with no assumption that their keys form a finite set.

### Replaying on an infinite set of marks

For each finite increasing tuple of ordinals code the order diagrams for all arrangements of that tuple as partial deals. Here the diagrams record ranks, ties, the order of all events and the success, failure or unavailability of each query. Each record is finite, so the codes are natural numbers. For each possible record entry we also have a function of the tuple giving an ordinal or a missing-value symbol. We want the same order diagrams and literal agreement on any outputs below the first changed input.

Here are details of that thinning. Work on a club of infinite ordinals closed under coding finite tuples of smaller ordinals and natural numbers. For a given output function and a split of its input into a common prefix and a nonempty tail of length $j$, compare two separated $j$-tuples $u<v$. Color their concatenation by a code for the following data whenever they exist.

* an increasing prefix $a$ of the requisite length below $\min u$,
* an ordinal $\xi<\min u$ and an orientation such that exactly one of the values on $(a,u),(a,v)$ is $\xi$, with the orientation naming which one.

Use a fixed least code and reserve zero for no such discrepancy. These are regressive colors. Include the natural order-diagram colors too. Combine the countably many colorings into one by assigning each a distinct sufficiently large arity and ignoring its extra final arguments. Use the Erdős property to obtain a homogeneous $H$ of order type $\omega\cdot k$. Every finite tuple has room for all required final arguments.

A nonzero constant discrepancy code contradicts itself on three successive $j$-tuples, since the middle one would both give and fail to give the indicated value. To compare two overlapping or interleaved tails, compare both with a later third one. This proves the required exact agreement for values below the smaller of the first differing slots. We have proved replaying for all finite deals from $H$.

### Why a finite deck suffices

Form the finitely branching tree of relative orders of legal partial deals which still need another card, including the short prefixes before the first $k$ cards. Replaying makes this independent of the particular marks realizing a relative order. An infinite branch would define a linear order on the draw numbers with no decreasing subsequence of length $k+1$. Assign piles as in §1. This order is the union of $k$ increasing sequences, each of type at most $\omega$.

Such an order is a well-order of type at most $\omega\cdot k$. There can be no infinite descent, since one pile would have infinitely many entries of it. Each successive full $\omega$-block must exhaust a pile, since some pile occurs infinitely often in that block and has order type at most $\omega$. No entry remains after $k$ such blocks.

Realize the entire branch inside $H$. Each prefix still needs another card, yielding infinitely many strictly decreasing pending maxima, impossible for ordinals. By König's lemma the tree has bounded height. Choose $m$ beyond it and take any $m$ marks in $H$.

### Restricting to a genuinely finite board

Run all partial deals on these marks on the full board. Retain the marked set and each pending set as faces. Retain the supports of all rows of the packets returned, treating the different lower rows as separate faces. Only finitely many faces are requested initially.

For every such face, every row on it and every rule with $r,t\le m$, keep the separate supports of the rows in the unrestricted first packet, if it exists. Repeat this for those supports. Each child face has strictly smaller maximum than its parent. The trees are finitely branching and have no infinite branch. Take the union of their vertices as $X$ and their downward closure as $\mathcal A$.

By induction on the row maximum every unrestricted first answer on a retained row is unchanged. Its selected lower rows are available, and a new earlier packet would have been a candidate on the full board. The same reasoning applies to the specific interval hits retained initially. Failures stay failures. All runs repeat exactly, including their allowed rows, since every subset of each original pending set was retained. Finally renumber in order.

A normal measure also gives the needed simultaneous regressive homogeneity. For fixed arity induct by making the last argument immaterial on a measure-one set for each earlier tuple, then diagonalize these sets and use the induction hypothesis. On singletons use normality. Intersect across the countably many arities. This gives a measure-one homogeneous set, from which one can take the required order type. Thus a Woodin suffices already via a measurable below it.

## 3. How one interval pays for the next

Define $L(b)$ to be the least size of a board with an allowed set $B$ of $b$ marks satisfying the following **single-scan test**. For each nonempty $S\subseteq B$, scan $D=S$ once with $s=\#S$. Require replaying of those reports for every two subsets of equal size, listed in increasing order, including the requirement of fixing positions below their first difference. We do not require any further draws. The size being minimized is the number of positions in $X$, including unmarked ones. This is a comparison function. It is absent from the definition of $G$.

**Theorem 2.** Choose integers $b,d\ge1$ and put $k=b+d$. Set $b_0=b$ and put

$$
b_{i+1}=L(b_i).
$$

Every witness for $G(k)$ has at least

$$
k+\sum_{i=0}^{d-1}L(b_i)
\tag{1}
$$

marks. The argument itself produces the required single-scan witnesses.

### 3.1 Localizing the search using a guard

Fix a pending mark $g$. The board above $g$ consists of the sets $A$ strictly above $g$ for which $A\cup\{g\}$ is allowed. Use their union as its set of positions. To run any rule there on the original board, append $g$ as the last coordinate of each row. Use arity $r+1$ with the same $t$. Require that the last coordinates of the current row and all lower rows coincide and that every ordinary entry exceeds this common coordinate. Ignore the last coordinates in the old pattern test.

This is another permissible order-pattern rule. The extra coordinate changes neither the height nor the key. On valid packets it does not change lexicographic order. Induction on row height shows that it implements exactly the original search on the board above $g$, including the hits in any window. The rule never names $g$ as a constant.

### 3.2 Extracting a board from future turns

Consider a moment just before a scan in a successful full deal. Suppose a mark $g$ and $b$ higher marks forming a consecutive group $B$ among the sorted dealt marks are pending. I claim that the play must spend at least $L(b)$ further turns with maximum strictly above $g$, including the current turn.

**Making room to compare subsets.** Write $n$ for the number of cards dealt. Every pending position must eventually be removed as a maximum. A smaller pending position survives each update until it is removed. Thus $m-n\ge b+1$ already, before proving any stronger bound.

Re-embed the $n$ dealt marks in $E$ preserving the entire deal order, leaving $b$ unused slots immediately after the group, before the next higher dealt mark if any. This is possible since $n+b\le m$. Call this the reference placement. Replaying transports the actual record to this placement by one increasing map on the entire record. In particular the group and guard are still pending. We only compare partial deals, so no later cards need to be fixed.

Take any two $s$-element subsets $S,S'$ of the reference group. Replace the group in the presented prefix by $S$ in its first $s$ slots and fill the remaining $b-s$ slots in order from the spare positions. Do the same for $S'$ with the **same** fillers. Leave everything else as in the reference placement. Both partial deals have the same order pattern as before. At their current scan the guard and the entire replacement group are pending by replaying.

Every single-scan query on $S$ above $g$ occurs at that scan via §3.1 since $r+1\le s+1\le n$. The extra pending marks do not affect the result of that query. The corresponding query on $S'$ is on exactly the same slots. The first difference of the two sorted prefixes is exactly the first difference of $S,S'$. Thus we have both order agreement and literal agreement of all outputs below that difference. For $S=S'$ there is nothing to prove.

All these particular queries occur together in the reference scan itself, because the entire reference group is pending. The two queries give the same packets there as in the two separate placements, since each query depends only on its inputs and the underlying table. Transport the whole reference record back to the actual scan by the single inverse order map. It preserves equalities between positions in different packets and their comparisons with the first differing marks. Hence $B$ in the actual board above $g$ passes the single-scan test.

**Counting the positions required by these scans.** Start a smaller board above $g$ with face $B$. Keep the supports of all lower rows of all hits in the single-scan test just proved. For every new face, for all rows on it and all rules $r,t\le b$, keep the separate supports of the lower rows of their first unrestricted packets. Repeat and take subsets. The restriction argument in §2 proves that the single-scan test still holds. Including subfaces introduces no unverified rows, since every row on a subface already occurs on its parent face.

Every retained position is paid for by a turn with maximum above $g$. Indeed $B$ is pending. The first layer of packet supports is obtained at the current scan, strictly below its maximum and above $g$. Whenever a whole face is pending above $g$, its required recursive witnesses are returned at that very scan by the guarded rules. Every coordinate in a packet is below the maximum of its input row, hence below the pending maximum. The guard is still present. Thus all members of each new face are pending together after the update. The query bound can only increase. Induction through the extraction gives the assertion for the whole smaller board. Its distinct vertices each have their own removal turn. This proves the claim.

### 3.3 Forcing the iteration

Start with $d$ marks $g_1>\cdots>g_d$ and a group of $b$ marks above them. Deal these $k$ cards first. For each $i=1,\ldots,d$ arrange the next $b_i$ draws as follows.

* If $i<d$, put them in increasing order strictly between $g_{i+1}$ and $g_i$.
* For $i=d$ put them in increasing order above all previous cards.

This is a legal order pattern. Give each initial card a separate pile. Use the pile starting at $g_{i+1}$ for batch $i<d$ and the pile of the highest initial card for the final batch. Any needed finite prefix of this prescription can be realized by ranking its entries in $E$.

By §3.2 the first $b_1$ removals are above $g_1$. Therefore all the first batch, if $d>1$, is pending when it has been dealt. The next guard $g_2$ is also pending. Apply §3.2 again to this batch. The same induction works at every step. If the prescribed draws would exceed the deck, truncate the prescription to exactly $m$ positions. The step at which it runs out contradicts §3.2 on this full deal. This proves (1). Alternatively one can produce the needed values of $L$ along the way by first choosing any full completion of the prescribed order, then re-embedding the current prefix when prescribing the next batch.

The complete packet matters in this argument. Returning just the key would no longer ensure that the other lower rows used to certify that key get their own turns.

### 3.4 Explicit numerical consequence

For $b\ge3$,

$$
L(b)\ge b^2.
$$

In a single-scan witness write the marks in order. The gap before the first mark and each of the $b-1$ internal gaps must contain at least $b-1$ unmarked positions. For the first gap, compare hands omitting respectively the first and second marks. For an internal gap compare with a longer gap in the same two adjacent slots of a $(b-1)$-element hand. Omit the mark immediately after the pair in one hand and the right member of the pair in the other. For the last pair, instead omit the preceding mark or the left member of the pair.

A gap of length $j<b-1$ could be distinguished from the longer gap by asking for $j+1$ strictly increasing lower points in it. Use $r=1$ for the first gap and $r=2$ for an internal gap, taking constant lower rows. The pattern ignores their replies. The query succeeds precisely in the longer gap. This contradicts replaying. Counting the marks and gaps gives the bound.

In particular with $b=3$ and $k\ge4$ the deck needs at least

$$
k+\sum_{i=1}^{k-3}3^{2^i}
$$

marks. With six piles the successive batches already have sizes at least $9,81,6561$, giving at least $6{,}657$ marks. Seven piles give at least $43{,}053{,}379$. For twelve piles this bound has 245 digits. These are elementary lower bounds on size, not evidence of independence in themselves. The more informative inequality is (1), which iterates the actual static search problem.

## 4. What is already strong in one scan?

Write $S$ for ZFC plus a separate axiom asserting existence of an $n$-subtle cardinal for each positive standard integer $n$. Write $S^+$ for ZFC plus the single sentence quantifying over all positive integers.

**Theorem 3.** Over ZFC,

$$
G\ \Longrightarrow\ \forall b\ge1\ L(b)\text{ exists}
\ \Longrightarrow\ \operatorname{Con}(S).
$$

The first implication follows already from the first scans of $G(k)$ for varying $k$. To see it directly, fix $b$ and use $k=b$. Every increasing $b$-element hand is a legal beginning and is scanned. The deck has at least $2b$ marks, since the $b$ initial pending positions each require their own removal and draw. Use the first $b$ marks as the static set. To compare any two subsets of size $s$, put them at the beginning of two initial hands, using the same $b-s$ fillers from the upper half. The larger scans contain all the requested smaller queries, and including fillers does not change the answers. This proves the first implication independently of the iteration bound.

### Reduction to the finite-function result

The second implication is by reduction to the **conclusion** of Lemma 5.3 of [Harvey Friedman, *Finite functions and the necessary use of large cardinals*, pp. 839–840](https://arxiv.org/pdf/math/9811187#page=37). Here are the details to specify the direction of the reduction.

Fix a row arity $r$, desired grid size $p$, and a rule in Friedman's $\mathrm{BEF}(r+1,r)$ using $t$ lower rows. On a finite closed row domain $A$, its recursive function at $x$ is the least $z$ in the field of $A$ below $|x|$ for which there are $t$ lower rows making a specified Boolean combination of order comparisons among $x,z$, those rows and their replies true. It defaults to $|x|$. When $z<|x|$ the height bound on those witnesses is precisely $|x|$.

Take $l=\max(r,t+1)$ and a static witness on $p+l$ marks. Number all positions in order. Let $A$ consist of **all** allowed $r$-rows. It is closed under coordinate reselection because the family of allowed sets is hereditary. Its field is the entire board because all singletons are allowed. Take the first $p$ marks for the desired grid.

Use packets of $t+1$ lower rows. The first row nominates its first entry $z$ and its own reply is ignored. The other $t$ rows and their replies implement the given comparison test. These conditions are a set of order patterns. Every proposed $z<|x|$ is available via its constant row. Lexicographic minimization minimizes $z$ first. Induction on height identifies the unrestricted first-key function with Friedman's recursive function, including the default.

For two grid tuples of the same order type take their sets of distinct entries and pad each, on the right, to size $l$ with the same marks from the $l$ reserved ones. The two unrestricted searches are corresponding queries. If one reply is below every coordinate, the other is below every corresponding coordinate by order agreement. The smaller of the two minima is at most the first difference of the padded hands. Thus the reply on that side is fixed by replaying, giving the same literal reply on both sides. Equal supports and order types already give identical rows. This is precisely regressive regularity on the grid.

This gives Lemma 5.3 uniformly. From here I use the published argument after that lemma, including the application in Lemma 5.5 and the construction through Lemmas 5.84 and 5.90 leading to the first claim of Theorem 5.91. Theorem 5.91 itself is stated for Friedman's propositions. The use here is of the common downstream proof from the finite regularity assertion. The [published paper](https://annals.math.princeton.edu/articles/13028) is the source of that argument. This is a ZFC reduction, with no claim of a new formalization or a reverse implication.

### What deleting the feedback does

$S^+$ already proves the existence of every $L(b)$. For a fixed $b$, the comparison argument of §2 for a single scan has only finitely many output slots and input lengths $\le b$. Pad the colorings on fewer variables to arity $2b$ and code their finite vector on a club closed under tuple coding. A $(2b-1)$-ineffable cardinal suffices by the regressive formulation in Friedman's Theorem 2.7. Such a cardinal exists below a $2b$-subtle cardinal by Theorem 2.2. For details on the club, extend the coded coloring arbitrarily off the club, apply stationary homogeneity, then intersect with the club. Restrict to a finite board as in §2.

Likewise, if a predetermined bound is put on the number of draws and the game is simply called off at that bound, all prefixes have bounded arity. For any fixed prefix length there are finitely many diagrams and slots, since the number of new positions per query is bounded in terms of the arities, and the number of queries at a turn is bounded by the current finite size of the pending set and the number dealt. The same proof works with $2b$ replaced by twice the maximum number of cards considered. What this proof does not provide is a bound at which the scans themselves are finished.

## 5. What the restrictions do

* **Drop the restriction on the order of the deal.** The assertion fails. Deal in strictly decreasing order. The most recently dealt card is pending. Since the next one is smaller, it too enters the pending set. This continues through the last card, leaving a further request. A fixed bound on the number of increasing piles prevents this infinite obstruction in the upper proof.
* **Return only the first key.** The initial reduction in §4 survives. The count of later turns in §3.2 used every entry of each selected packet. Whether an equally strong iteration follows for keys alone is open in this argument.
* **Allow only unrestricted first hits.** The guarded extraction and consistency reduction still work with the corresponding static function. In particular I have no evidence that arbitrary windows add logical strength here. The new feature in (1) is the repeated use of future cards forced by the returned positions.
* **Remove the exact agreement below the first changed card.** The passage from order agreement to literal equality in §4 would fail. For instance two corresponding replies could both be below the first input but be different lower points. I do not have a lower bound of the same strength for this version.

## 6. Relation to the preceding Woodin experiment

I changed the object. In the preceding game the challenger named arbitrary functions on a complete finite binary cube and a responder tried to lift them to a larger cube. Here each order-pattern rule produces its own word of hits. Replies determine which rows, intervals and arities are available next. The finite family of allowed supports lets separate witnesses coexist without forcing the board to contain the Cartesian product of all positions. The new principle does not settle the previous two-round single-source question.

One direct extension of that earlier question has a short upper bound. In the notation of §9 of the [interval note](woodin-intervals.md), keep just $J_0,C,R,0,1,F$ and block size $B=2^d$. Let each challenge be a pair of selectors, one at each of **two** smaller widths. A response must preserve equations holding at both widths. For every fixed number of adaptive rounds there are two arbitrarily large source widths $a<b$ in blocks that work with target $b+1$, with a primitive recursive bound given a minimum width.

At each size take the union of components whose column 0 is zero up to the last block, allowing either value in that block. This region is closed under the left-child operation on words. At a diagonal root the only 1s are possibly in the last block. Even for $q$ arbitrary named selectors the possible term values there are among $0,1,F$, the $q$ answers and the last $B$ positions. At the next node each lower endpoint gives at most one positive interval hit. Thus along a path of height at most $d$ there are at most $B+(d+1)(q+3)$ values at each node.

Record, on the left path at each word in the region, the sorted sets of term values at the nodes, using ranks only. Include the ranks of the named values, bits read at each rank and the full transition table of $J_0$ from pairs of ranks at the child to ranks at the parent. The path ends by repeating the root. The set of these records determines all equations on this region by induction on terms. Its number of possibilities is bounded by a primitive recursive function of $B,q$. At each additional round pair a type with the set of types of all one-selector extensions at one fewer round. Iterating the finite powerset bound with $q$ increasing by one per round remains primitive recursive. Choose widths $a<c$ of the same initial type at least two apart by pigeonhole, and put $b=c-1$.

On this region at $c$ use the matching strategy from $a$ after restricting each challenged selector to the corresponding region. Off the region the first hit in column 0 is before block $b$, counting from zero. Truncate to the first $b$ blocks and evaluate the other source selector there. This respects $F$, reads and interval searches. Each parent stays in the same case as its left child. The two answers therefore combine, including against adaptive challenges. This calculation explains why merely adding source rows is an inadequate reason to expect a new consistency strength.

### Scope and next test

The upper proof for $G$ uses the fact that every infinite legal order of dealing can be realized on one set of indiscernibles, and every pending maximum must then decrease. It does not reconstruct the joint system of ultrafilters from the Woodin characterization. For perspective, [Wilson's talk on virtual Woodin cardinals](https://www2.fields.utoronto.ca/talks/Virtual-Woodin-cardinals-and-partition-relations) describes a different weakening of the Erdős property using many finite homogeneous sets. I have no reduction between it and $G$.

The next question I would test is **whether $S^+$ proves $G$**. One possible route is to replace the single infinite homogeneous set in §2 by finite sets whose histories are compatible when a new interval opens. A result in the other direction would be $G\Rightarrow\operatorname{Con}(S^+)$ over ZFC. The iteration in (1) alone cannot establish such a result, since $S^+$ already proves totality of $L$ and every finite iteration of it. The argument would have to use agreement among different continuations of the same history.

### Finite checks

The accompanying Python script uses only the standard library. Run with assertions enabled.

| Test | Cases |
|---|---:|
| First pile and $L(2)$ | Both exact minima are 3 |
| Guarded packet lists and first-key recursion | 280 rows |
| Restriction to selected lower supports and interval answers | 6,720 checks |
| Partition into increasing piles | All 46,233 permutations of sizes 1 through 8 |
| Short-gap witnesses | 206,636 gaps |
| Comparing subsets after reserving spare positions | 8,533 comparisons |
| Batch sizes | A legal 6,657-card schedule at $k=6$, arithmetic at $k=7,12$ |

The checks exercise the finite steps. They do not search for a winning deck at the larger parameters or verify the set-theoretic implications. The constructions and bounds are proposed proofs. No priority claim is intended.
