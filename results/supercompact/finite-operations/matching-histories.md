> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/matching-histories.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: open. Changes at import: none. Not peer reviewed.

# How much of a market comes back with a sample?

26 December 2026 · Supercompactness project · Research draft · Companion program `check-matching-histories.py`

**Finding.** A sample can recover whole markets through the operation of taking partners in both directions. The recovery from a finite set always terminates, even on a well-ordered infinite alphabet. This gives a finite Ramsey question with a proof from a supercompact, a significantly weaker upper bound, and an essential distinction between two ways of using the infinite hypothesis.

* With independently specified outcomes on overlapping small samples, even one fixed set of preferences detects supercompactness exactly. On $m$ indices its finite markets have exactly $m^m$ stable outcomes.
* When we ask for the existence of finite markets with repeated histories, the need to glue independently specified outcomes disappears. Finite orders of subtlety suffice. I have no lower bound against ZFC for this finite statement.

The interesting part of the proposal is the extraction by taking partners. The two directions play different roles even in the smallest example.

## 1. The finite question

A board is any set $D$ of length-$k$ words on a finite ordered alphabet. A word's date is its largest letter. At each date $h$ hold one market. The applicants are all words of date $h$. The places are all words of earlier dates. Each place takes at most one applicant **at this date** and is available again at every later date. A word can thus apply once and host many times.

Use one rule for acceptable pairs and strict preferences on both sides. It can see only the relative order and equalities of the letters in the words being compared. Within one relative position, prefer the coordinatewise earlier candidate. More precisely, if the pairs $(u,v)$ and $(u,w)$ have the same order type, both candidates are acceptable to $u$, and $v_i\le w_i$ for every $i$ with $v\ne w$, then $u$ prefers $v$. This applies on either side. All acceptable partners are preferred to being single. Match each market stably, meaning that only acceptable pairs are used and no applicant and place both prefer one another to their current outcomes.

For a set $S$ with $S^k\subseteq D$, start with the words in $S^k$. **At every date represented so far, add the partners of all retained participants on both sides.** Repeat until nothing changes. Keep the resulting words, their order of letters, the marked set $S$ and the matches at the represented dates. Call this the history of $S$. A letter inside a word activates a date only when it is the maximum of a retained word.

> **Matching histories.** For every $k,n\ge1$ and every preference rule, is there a finite board with stable matchings and $n$ marked letters $E$, with $E^k\subseteq D$, such that equally large nonempty subsets $S,T$ of $E$ have identical histories up to increasing renaming, fixing every letter below the first difference of $S$ and $T$?

The first difference for $S\ne T$ is $\min(S\mathbin{\triangle}T)$. The increasing bijection between the two alphabets used in the histories must send $S$ to $T$, carry the words and matches exactly onto the other words and matches, and leave identical initial segments below that difference. For $S=T$ use the identity. No maps need to be guessed. The two increasing enumerations specify the only possible comparison.

This is a $\Pi^0_2$ assertion over PA. Rule tables for pairs and triples are finite. Check strict total orders on acceptable lists by testing up to four words, using at most $4k$ letters, and check mutual acceptability. All verification including history closure is elementary in the finite data. Finitely many boards and all their matchings on a **given** alphabet can be enumerated in elementary arithmetic. The alphabet size is unbounded.

## 2. A sharp example

Take two-letter words. At date $h$, let the mixed words $(g,h),(h,g)$, with $g<h$, apply for earlier doubles $(j,j)$. Everyone agrees on each side's ranking. Places take the applicants in increasing order of $g$, putting $(g,h)$ before $(h,g)$. Applicants prefer smaller $j$. No other pairs are acceptable. This forces matching the two ordered lists in parallel for as long as both last. Their first members must pair, and deletion proves the rest.

For three marks take $0,2,4$. Keep all nine words on the marks, plus $11,33$. Here $02$ means $(0,2)$.

| Date | Forced pairs |
|---|---|
| 2 | $02\leftrightarrow00$, $20\leftrightarrow11$ |
| 4 | $04\leftrightarrow00$, $40\leftrightarrow11$, $24\leftrightarrow22$, $42\leftrightarrow33$ |

The history of $\{0,2\}$ picks up $11$. The history of $\{2,4\}$ picks up $33$. The intervening dates have no eligible applicants. Keeping every word on the five letters would destroy the example.

**Sharp bound.** For $k\ge2$ use all words with exactly two letters $g<h$ as applicants, ordered first by $g$ and then lexicographically. Again only earlier constant words supply places. Write $m=2^k-2$. For $n\ge3$ the least alphabet size is
$$
                          1+m(n-1).
$$
No full board works, however large.

**Proof.** Fix the largest mark $h$ and compare the two-letter histories $\{g,h\}$ as $g$ runs through the smaller marks. There are at least two choices. A bidder on $g,h$ cannot win a place below $g$. If it did, the same bidder pattern at the smallest mark (by the history isomorphism) would also win a place below that mark. That winning place would be fixed on moving to another mark, giving two winners of the same place. The inverse argument matters too. The place $g^k$ cannot be won by a bidder whose smaller letter is below $g$, since the same bidder would then win two different places at $h$. Here and below a constant word is identified with its letter when unambiguous.

Consequently the first bidder of the $g$ block takes $g$ itself. If $g$ were still free it would take it or a smaller place, and all earlier bidders have smaller letters. For two successive smaller marks, the first bidders of their blocks therefore occupy their own places. All $m$ bidders of the first block win before the second starts. By equality of all two-mark histories every marked pair has all $m$ wins. Each consecutive interval $[g,g')$ of marks thus contains at least $m$ letters, using the market at $g'$. On a full board the first bidder at $g$ has zero-based rank $mg$, while the place has rank $g$. Agreement is impossible for two different $g$.

Conversely use the multiples of $m$ from $0$ to $m(n-1)$ as marks. Take their full word cube and every constant word, with nothing else. In a history the only additions are the $m-1$ extra constants immediately after each chosen mark except the last. The same block description works on each subset and respects the fixed initial segments. $\square$

**Computations.** The checker exhausts all 513 marked two-letter boards for three marks on three or four letters, and verifies the construction for six parameter pairs up to $k=6$. It also checks the full-board failure on small instances. These are checks of the proof, not evidence for high consistency strength.

## 3. Why the histories are finite

Work with any ordinal alphabet, any board and arbitrary partial matchings in its markets. There is no stability assumption in this paragraph.

Every word has at most one earlier partner in its role as an applicant. From any finite seed, follow these links down. Each path is finite by well-foundedness. Let $H$ contain the dates of this finite family. At each date in $H$ every earlier word has at most one later partner there. Close upward along these edges using only dates in $H$. This adds finitely many words since branching is finite and dates strictly increase within $H$. Every new word already has its downward edge accounted for, namely the one by which it was added. Hence this is exactly the history. For an initial family of $b$ words with downward closure of size $d$, even $d\,2^{|H|}$ bounds the result, by counting increasing paths.

Now suppose the matches were stable. Keep just this history as a board. In every surviving market both ends of each retained match are still present. Every retained participant has the same outcome, so a new blocking pair would already have blocked before deletion. All histories generated by smaller seeds inside the retained history are unchanged. This last fact allows one finite board to answer every question about subsets of the same marked set.

## 4. Upper proof and a ZFC control

On the full word board on an ordinal, the preference lists are well-ordered best first. An infinite strictly improving sequence would have an infinite subsequence with constant pair type. Finite products of well-orders are well-quasi-ordered coordinatewise, giving an earlier candidate coordinatewise no later than a subsequent one. This contradicts improvement.

Stable matchings therefore exist at all dates. A direct proof lets any free applicant with a remaining option propose to its best untried place. Each place keeps the best proposal so far. At limit stages keep the best of all proposals received. A place that received a proposal has an eventual holder before any limit because there is no infinite sequence of strict improvements. No applicant can hold two places. Stop when no proposal is possible, which must happen since each step uses a new pair. A blocking applicant would already have proposed there and been rejected in favor of a better applicant. Choose such a matching independently at each date.

**Large-cardinal upper bound over ZFC.** For a given $n$ an $n$-ineffable cardinal suffices. Hence the uniform finite assertion follows from the existence of a $j$-subtle cardinal for each finite positive $j$, by [Friedman, Theorems 2.1–2.3](https://arxiv.org/pdf/math/9811187#page=14). In particular a measurable, and therefore a supercompact, suffices.

Here are details of the only partition step. On the full board on $\kappa$, for every increasing tuple of up to $n$ marks record its finite history in increasing numbering. Also record the actual ordinal at each numbered position. Use bits to say which finite pattern occurs, and for an ordinal parameter $z$ whether a given position is $z$. Include the same questions for tuples formed by putting any fixed finite prefix before the varying tuple. Code the questions, including all prefix parameters, below $\kappa$. A club of ordinals $\delta$ is closed under coding questions with parameters below $\delta$.

For each increasing $n$-tuple $t$ record below $\min t$ the codes of true questions on the appropriate initial segments of $t$. By $n$-ineffability take a stationary set on which these records agree below the smaller minimum. Intersect with the club. Pad shorter tuples on the right from the stationary set. To compare two sublists, use their common initial part as prefix parameters and compare the remaining suffixes. The smaller suffix minimum is the first difference. The finite patterns agree and every position below the cut in either list has the same literal letter in the other. This proves the required agreement. Take any $n$ marks from this set and keep their finite history by §3.

**Remove the fixed initial segment.** ZFC proves the result. Color each increasing $n$-tuple by the finitely many numbered histories of its initial segments. There are countably many colors. On a sufficiently large ordinal the [Erdős–Rado theorem](https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/09-combinatorial_set_theory.pdf#page=5) gives an infinite homogeneous set. Pad to the right and apply §3. Thus the actual identity of earlier letters is the only obstacle to this proof.

**One further control.** If the full board on $\omega^\omega\cdot\omega$ has a stable assignment first-order definable in the pure order without parameters, this method works in ZFC even with the fixed initial segment. Take the positive multiples $\omega^\omega j$ for finite $j$. Each specific finite history can be described in the order with the marked letters named. Specify its generation in finitely many steps and the fact that its final finite list is closed. Literal values below the cut can also be named. Corresponding open intervals after the low parameters are nonzero multiples of $\omega^\omega$, hence elementarily equivalent. For the latter claim, nonzero multiples of $\omega^q$ agree for $q$ comparison moves. Induct on $q$, matching a point's remainder modulo $\omega^{q-1}$ and whether its quotient is zero. The left intervals then have equivalent initial blocks and identical remainders, while right intervals are still nonzero multiples. Apply this separately in each gap.

**Why that control misses some rules.** A forced market on four-letter words can compare $x\cdot2$ with $h$. For each $x<h$ give the applicants
$$
 (h,x,y,x)\ (y<x),\quad (h,x,y,h)\ (y<x),\quad (h,x,x,x)
$$
one common list of places $(x,z,z,z)$ for $z<h$, increasing in $z$. Rank applicants in the three displayed blocks, then by increasing $y$. Separate $x$ fibers have separate places. The last applicant wins precisely when $x\cdot2<h$, by zipping the well-orders. With $x=\omega^\omega$ the answer differs at $h=x\cdot2$ and $h=x\cdot3$, even though the two marked pairs have the same first-order order type in the preceding infinite order. Thus the obvious first-order construction cannot apply to all markets. This example alone could be handled by wider spacing.

## 5. A stable matching that detects supercompactness

Here is a stronger version of the experiment I first tried. The important feature is that **all the choices exist at finite sizes**, and the rules do not depend on which choice we want.

For each index $p$ in a well-order $I$ take a separate market. Suppress $p$ in the notation. There is a principal $P$, ordinary applicants $A_i$, and places $B_i$ for $i\in I$.

* $P$ wants all places in increasing order.
* $A_i$ wants $B_i$ first, then the places $B_j$ with $j<i$ in increasing order.
* $B_j$ wants applicants $A_i$ with $i>j$ in increasing order, then $P$, then $A_j$.

Other pairs are unacceptable. At a date $h$ above $I$, these are exactly the three-letter words $(h,p,h),(h,p,i),(p,j,j)$ with the indicated acceptabilities. The rule in §1 applies.

**For any nonempty finite row of $m$ places there are exactly $m$ stable outcomes.** With three places they are as follows.

| Principal takes | Occupant of $B_0$ | Occupant of $B_1$ | Occupant of $B_2$ |
|---|---|---|---|
| 0 | $P$ | $A_1$ | $A_2$ |
| 1 | $A_1$ | $P$ | $A_2$ |
| 2 | $A_1$ | $A_2$ | $P$ |

In general, choose any $j$. Give $P$ place $B_j$. For $t<j$ give $B_t$ its first choice $A_{t+1}$. For $t>j$ give $B_t$ to its own applicant. This works on **every well-order**, including at limit $j$. Leave unused applicants single. Earlier places get their first choices, later applicants get theirs, and no later applicant wants to displace the principal. An applicant displaced at its own place is ranked last there. These observations check all possible blocks, including displaced limit applicants.

In the nonempty finite case $P$ has to match since the last place would take it over its own applicant. If $P$ takes $B_j$, later applicants must be home by downward induction. For $t<j$, $B_t$ must have someone preferred to $P$. The $j$ earlier positions must therefore be filled by the $j$ applicants $A_1,\ldots,A_j$, each going strictly left, forcing exactly the displayed shift. This proves uniqueness for fixed $j$.

**Proposition in ZFC.** Let $\kappa$ be regular uncountable. The following property of this fixed rule is equivalent to supercompactness of $\kappa$.

> For every well-order $I$ of size at least $\kappa$, specify any stable outcome on each submarket indexed by a nonempty $s\subseteq I$ of size below $\kappa$, using $s$ for both the market indices and the row positions. There is a stable outcome on $I$ such that every collection of fewer than $\kappa$ participants has exactly its global partners, including single status, in some one specified submarket containing them.

**Forward.** Take a normal fine $\kappa$-complete measure on the small samples. Each given participant is present almost everywhere. Almost everywhere it is either single or matched. In the latter case every coordinate of its varying partner belongs to the sample and so is constant almost everywhere by normality. Partner symmetry and absence of blocking pairs follow by simultaneous agreement for the participants involved. Completeness gives the requested larger agreements. Fineness by itself would only put the partner in an internal cover. Normality makes it an actual partner in $I$.

**Reverse.** Given functions $f_s:s\to s$, use the displacement construction at place $f_s(p)$ for each principal. The asserted outcome gives $F:I\to I$ such that for any fewer than $\kappa$ inputs there is a single $s$ containing them on which the corresponding $f_s$ values equal $F$. This is the functional-list cofinal branch condition. Here is a direct verification of its strength, so no assumption about the size of the underlying well-order is hidden.

Fix $\lambda\ge\kappa$ and put $Q=P_\kappa\lambda$. Take as indices the data $\alpha<\lambda$, a disjoint copy of $\kappa$ for cell names, one index for each partition of $Q$ into $<\kappa$ cells, and one for each selector $r(a)\in a$ on nonempty $a\in Q$. Well-order this set. At $s$ put $a=s\cap\lambda$. A partition index chooses the name of the cell containing $a$ whenever present. Use distinct names from the copy of $\kappa$ within each partition. A selector index chooses $r(a)$ when possible. Default to self and let unused indices choose themselves.

A global partition answer names a genuine cell, by requesting agreement also on all its possible names. Likewise a selector answer is genuine by including a data index. Any fewer than $\kappa$ selected cells meet, by simultaneous agreement including the necessary cell names. The binary decisions determine a $\kappa$-complete ultrafilter. Indeed complementary sets are decided, upward closure follows from pairwise intersection, and the complement of an intersection of fewer than $\kappa$ chosen sets cannot also be chosen. Each cone is selected by requesting its data index together with the appropriate binary decision and names. For each selector, comparison with the binary decision on the fiber of its global answer forces that fiber to be selected. Thus the ultrafilter is fine and normal. This works at all $\lambda$, as required. $\square$

**Stronger forward direction.** In fact almost every sample has the whole prescribed matching equal to the global one on all participants it contains, with no partner escaping. Otherwise, on a measure-positive set of failures, pick a failing participant. Fix its role and then each of its at most two sample indices by normality. This contradicts almost-everywhere agreement for that fixed participant. Thus the proposition remains equivalent if one asks for exact whole submarkets cofinal under inclusion. In the reverse direction cofinality covers every prescribed small set of participants.

### What the finite choice does and does not force

On a full alphabet of $m$ letters the single-date market has $m^m$ stable outcomes, one per function from the letters to themselves. The set of possible principal partners is visible already at finite sizes. The following contrast concerns the same rule applied at **every** date of a word board.

* **If we choose the outcomes**, let every principal take the first place on its list. On a full board reserve the first letter as an unmarked letter and take all the others as marks. A history adds only places $(p,0,0)$ for marked indices $p$ below some chosen date. In their own application roles these words are the unmatched ordinary applicant of index zero in market zero. All other retained pairs are home pairs or the principal pairs just described. This gives the required comparisons.
* **If outcomes are chosen against us**, give every principal the last earlier place. On a full finite board no triple $a<b<c$ can work. In the history of $a,b$, the principal $(b,a,b)$ has partner $(a,b-1,b-1)$. The comparison with $a,c$ fixes $b-1$, yet the corresponding principal has partner $(a,c-1,c-1)$.
* **Even a universal demand on outcomes can collapse on sparse boards.** Use two extra letters $0,1$ before all marks, take the marked cube, and add only the places $(p,0,0),(p,1,1)$ for each mark $p$. At any marked date $h$ and marked index $p<h$ this supplies two extra early places without their ordinary applicants. Every ordinary place must be filled since its own applicant ranks it first. At most one extra place can be filled. Thus $P$ cannot take an ordinary place, since both extras would need better occupants. If $P$ takes an extra, all ordinary applicants are home by downward induction and $P$ must take the first extra. The added words when applying have no acceptable places on the board. This forces the preceding good solution in every market. With just one extra place the original shifts can instead start at that extra, using the first ordinary applicant there. The checker verifies the counts $m,m+1,1$ with zero, one and two extras through $m=7$.

The issue is therefore much more precise than the lack of enough finite choices. Arbitrarily much local freedom survives. What is lost is the need to reconcile choices made independently on many overlapping samples.

### A failed first version

Initially I gave each principal rows $i$ of places $B_{i,t}$. The applicant at $t$ wants later places in the same row in increasing order, then its own. Each place wants its own applicant, then the principal, then eligible earlier applicants in increasing order. The principal orders places lexicographically. On an infinite row move the first $\omega$ applicants one step right and put the principal first. This is stable. In a finite row displacing any applicant would require an infinite increasing chain, so only the all-home outcome survives. See the work on [lone wolves in infinite matching markets](https://www.sciencedirect.com/science/article/abs/pii/S0899825618300460) for the general change-of-status phenomenon. The three-letter construction above resolves that particular defect by shifting an initial segment to the left.

## 6. A bound on what a generic thinning argument can do

There is a second, closer test of the gap. Suppose one wanted a proof by choosing a sufficiently long ordinal, taking **any** stable outcomes on its full board and finding the required marks in a tail beyond $\omega$. That intermediate assertion already has large-cardinal strength as the word length varies.

For $r\ge2$ index the principals of §5 at each date $h$ by increasing $(r-1)$-tuples $p$ below $h$. In the displayed three-letter coding replace the single $p$ by that tuple, so word length is $r+1$. Allow only these types. For any regressive function $f$ of increasing $r$-tuples of ordinals, at each date with eligible principals use the stable outcome putting the principal at place $f(p,h)$ for positive minima, with the first place as default. A marked $r$-tuple now displays its value as an actual letter in its history. Compare the first and last $r$ marks of a set of $r+1$ marks beyond $\omega$. The first value lies below the first mark and is fixed by the comparison. Hence
$$
               f(a_1,\ldots,a_r)=f(a_2,\ldots,a_{r+1}).
$$
In particular an ordinal with this universal property is $r$-large in the sense of [Friedman, Theorem 2.9](https://arxiv.org/pdf/math/9811187#page=17), so an $(r-1)$-subtle cardinal exists. Functions on increasing tuples suffice by restriction of his functions. Conversely the upper proof in §4 worked for arbitrary preselected stable outcomes.

This is a lower bound **on a proof strategy**. The finite assertion lets us choose the outcome. The example of §5 shows exactly why exchanging those quantifiers is unsound. The argument also gives a test for a future lower bound. It must make earlier partners hard to avoid through competition on the finite board, including the option of choosing a sparse board. Hard-to-avoid choices supplied externally would miss the point.

## 7. Prior work and decision

* [Fuchs and Minden, §§3.29–3.33](https://www.math.csi.cuny.edu/~fuchs/Split.pdf#page=20) give the functional-list framework and its relation to supercompactness. The project note `supercompact-pair-agreement.md` used local assignments with a different agreement condition. The reversal of §5 is an implementation of that known branch phenomenon. I do not count it as a new strength.
* [Lone wolves in infinite, discrete matching markets](https://www.sciencedirect.com/science/article/abs/pii/S0899825618300460) treats changes in single status in infinite stable markets. [Gonczarowski, Kominers and Shorrer](https://saet.uiowa.edu/wp-content/uploads/sites/18/gravity_forms/10-ef1b993daa6ea9882adf7607338a5bb9/2022/05/GonczarowskiKominersShorrer2020.pdf) study ordinary compactness for matching markets. Our problem asks for exact agreement with preselected outcomes or for the repeated histories of finite markets.
* [Friedman's finite functions](https://annals.math.princeton.edu/articles/13028) are the closest independence benchmark. Regressive agreement and the upper partition argument remain closely related. In the earlier `replay-after-stabilization.md` an input operator could test several recursively calculated values and return a minimum. Here the ranking compares two prospective partners using only letter order. Each market is solved independently of the outcomes at earlier dates. Competition is real. Adding a higher-priority bidder can make an old bidder lose a place even at the same date. In contrast, adding another opportunity can help it. Neither observation rules out a reduction by gadgets. I found no equivalence to the finite-functions theorem, or prior statement of the same finite question, in the sources and project searches checked. Priority remains open.
* No finite witness supplies predicates, maps for copying a universe or closure certificates. After erasing the history condition one has ordinary finite stable matching. The upper bound lies far below the rank-into-rank hypotheses used for Laver tables. One-letter words give one applicant per date. If acceptable it takes the earliest place, so marks above the first letter suffice. A single date's partner relation is an involution with singles fixed. Downward paths strictly decrease in date. These tests reveal no hidden Laver period. There is no formal strictness or separation theorem here.

**Most informative next implication.** Can ZFC produce the marked histories by choosing the outcomes, even if arbitrary preselected outcomes defeat that method? A first case would be common priorities on each side, so that the only operation is pairing two independently ordered lists. The ordinal comparison in §4 rules out one cheap argument. The exact bound in §2 warns how much a sparse board can change. A consistency lower bound for the finite assertion remains entirely open in this work.

**Decision — redirect the supercompactness search.** Keep the finite matching question as a secondary problem. The exact supercompactness feature is agreement with independently prescribed local outcomes. It drops out of the present finite upper proof, even though the finite markets retain every possible principal choice. Strengthening the matching test by supplying arbitrary prescribed outputs would reintroduce the earlier functional-list problem.
