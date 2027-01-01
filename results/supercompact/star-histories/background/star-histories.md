> **Provenance.** Imported 2026-12-31. Source: branch cardinals/star-histories, commit 5d222c142e0f, path jobs/2026-12-26-star-histories/background/star-histories.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped, a few working words changed. Not peer reviewed.

# When a later match depends on an earlier loss

> **Earlier draft.** The general question is still open. The strict case now has a finite construction. See the [current proof](../free-patterns-general.md) and [summary](../README.md).

Supercompactness project · 26 December 2026 · Research draft

[Project criteria](../../../../method/criteria.md) · [Previous investigation](../../finite-operations/README.md) · [Original matching question](../../finite-operations/matching-histories.md)

The last draft, *What ordered matching can force*, ended with a problem. Two later markets may use the same earlier word, but its own outcome has no effect on their choices. Here I change one rule. **Only an applicant that found no place may host later arrivals.** A later match can now require that every acceptable place at an earlier date have been taken. Several later arrivals may need exactly the same earlier loss.

The input rule can be as simple as a list of acceptable pairs of word patterns. The main results follow.

* For every fixed word length $k\ge3$, some rules force $\Theta_k(n^{2k-1})$ words in any successful finite board with $n$ marks. This is the largest possible exponent. For an explicit family I get the leading coefficient too. The crowded dates in the lower bound are unmarked. Two different later markets have to agree on the same word at each such date.
* For any rule, a solution for **$6k$ marks suffices for every number of marks**. The uniform assertion reduces over PA to an explicit $\Pi^0_1$ sentence. The consistency of ZFC with separate axioms for finite orders of subtlety suffices for it. No lower bound against ZFC is established.
* For comparison, with the original eligibility rule even two-letter words can force an alphabet of exactly $2^{n-1}-1$ letters. The extra condition changes the shape of the finite problem. It eliminates long paths but makes the earlier outcome compulsory.

I would keep the uniform question as a finite consistency problem. The calculations rule out a few easy shortcuts. They give little reason to expect the strength of supercompactness itself.

## 1. A finite question about stars

Take a finite ordered alphabet and any board $D$ of length-$k$ words on it. A word's date is its largest letter. Fix a set $R$ of joint order types of two words, including ties. It specifies which earlier words each new word can join. Use one fixed order on words throughout. Sort by date, put the constant word first at each date, and sort the others lexicographically.

Visit the words in order. Each word joins the first acceptable earlier **center** that has received nobody at this date. If there is none, it becomes a center. Earlier means strictly earlier in date. Each center has one new vacancy at each later date. A word that joins a center is a leaf forever.

This is just a greedy construction of stars. A center and all its leaves have different dates. For example, with one-letter words and every earlier word acceptable, the first word is the center and all others join it. Taking one extra letter before the marks makes all histories of the same size agree.

For $S^k\subseteq D$ take the **history of $S$** by starting with $S^k$. Include the center of each of these words, counting a center as its own center. At every date now represented by a word include the leaf, if any, received at that date by each included center. This finishes the history. No new center or date can arise in the last step. Keep the words, stars, order of letters and the marks $S$. In particular a date does not become active merely by occurring below the maximum inside a word.

Two histories must agree under increasing renaming, with their marks corresponding in order. For different sets of marks, the used letters strictly below $\min(S\triangle T)$ must be the same and fixed individually. This is the **pinning** condition.

> **Star histories.** For every $k,n\ge1$ and every $R$, is there a finite board containing the full cube on some $n$ marks for which equally large nonempty subsets of those marks have agreeing histories?

An example with three-letter words that uses both competition and earlier losses is in §3. The only inputs other than word length and mark count are the acceptable pair patterns. There are no input labels, scores, advice about outcomes, or moves supplied by the witness. Given the alphabet, board and marks, everything is determined.

**Restriction lemma.** Keeping any history as the board gives exactly the old outcomes on its words. Indeed every retained leaf keeps its original center. A vacancy earlier in its preference list that had already been filled at its turn is still filled by the same leaf. The same argument applies to each retained center at its own turn. Induct in the order of play. The histories of smaller seed sets are unchanged. In particular an isomorphism of two histories respects their subhistories on corresponding subsets.

### A bound for every rule

Once a solution exists one with at most
$$
 B(k,n)=2n^k+2n^k\bigl(n+(n+1)^k-n^k\bigr)
$$
words exists. Keep the history of all the marks. Its initial words and their centers number at most $2n^k$. For dates outside the marks, take a marked word that joined a center and replace each occurrence of its maximum by a blank. Two words with this same pattern and different maxima must have the very same center. Compare their two support sets of marks. The earlier maximum is the cut, and all entries of the center are strictly below it. There are at most $(n+1)^k-n^k$ patterns containing a blank. Thus the number of active dates is at most $n+(n+1)^k-n^k$. Multiply by the number of centers for the last step.

This gives $O_k(n^{2k-1})$ words and at most $kB(k,n)$ letters after renumbering. The numerical bound is deliberately loose. Section 3 shows its exponent for words cannot be lowered.

## 2. One test suffices for each rule

**Extension theorem.** If there is a solution on $6k$ marks, then there is one on $n$ marks for every positive $n$.

The idea is to name every visible word using at most two marked words. Comparisons among three names then involve at most $6k$ marks. Here are details because this implication would be false for many processes with longer chains.

For a seed word $w$ let $c(w)$ be its center or itself. Name the following objects, with seed words allowed to use arbitrary marks.

1. $w$ and $c(w)$.
2. The leaf of $c(w)$ at the date of $v$ or at the date of $c(v)$, if present, for any seed word $v$. Record absence too.

These name all words of the history. A name in the second line uses at most $2k$ marks, including those used only to specify a date. Its center is already named by the first line. Each letter of a word is named by its coordinate.

For any set of at most $6k$ marks take the ordered copy of the corresponding subhistory in the given solution. Actual numerical values above cuts do not matter. All questions about names, including whether two names coincide and how their coordinates compare, are independent of the chosen copy by agreement of histories. They are compatible under restriction by the restriction lemma.

Now take as many new marks as desired. Decide existence, equality and comparison for names by consulting their joint support in the old solution. Put the coordinate names in order and identify equals. This is a linear order because any failure of consistency or transitivity involves at most three coordinate names. Include the marks via the constant seed words. Give each word its indicated center. Two names for the same word give the same answer, and a center cannot have two leaves at the same date. These checks involve at most two word names and their already specified centers. A lookup recorded absent cannot become present, since a purported new leaf and the lookup could be compared together. Consequently the named words on any subset of marks are exactly the history generated by that subset, once the assignments are verified.

**Checking greediness.** Every proposed edge is eligible. If some word should have chosen another center, take the word and that center together. Their joint support also specifies the inverse lookup at the word's date. In detail, the center is named as $c(w)$ and the word's date is that of a seed or its center by the two lines above. The test for whether this place had already been filled by a higher priority applicant therefore gives the same answer in the small subhistory. This contradicts greediness there. The same check excludes a word wrongly designated as a center. Induction verifies the whole assignment.

Finally the positionwise correspondence between equal-sized subsets preserves all comparisons by construction. To check a letter below their first difference, take one name for it and the corresponding name on the other side. Their two supports use at most $4k$ marks and are identical or have first difference at least the original cut. Pinning on that small union fixes the letter. This works from either side. No universal bound on the number of marked subsets is needed. $\square$

**Arithmetic consequence.** Over PA, star histories are equivalent to the statement that for every $k$ and rule the test at $6k$ succeeds on at most $kB(k,6k)$ letters. For small $n$ restrict the given history directly. The finite constructions just used require only finite sequences, comparisons and bounded enumeration. The test can enumerate all subsets of the bounded cube and all sets of marks. The rules themselves have elementary bounds by coding the order patterns on $2k$ positions. Thus the uniform question has an explicit $\Pi^0_1$ form. The theorem also gives an elementary procedure to build larger solutions from a successful test.

**Removing the pin.** PA proves the resulting assertion. Start with the full board on sufficiently many letters. For each $s\le n$ color the $s$-subsets by their histories in increasing numbering. Even without pins a history has at most $2s^k+(2s^k)^2$ words, since the initial words and centers give at most $2s^k$ dates. This bounds the colors without reference to alphabet size. Apply ordinary finite Ramsey successively for the finitely many sizes and restrict to the resulting history. The usual primitive recursive Ramsey bounds and this finite iteration suffice.

## 3. A family where the earlier loss is compulsory

For every $k\ge3$ I give a fixed rule $R_k$. Write $W_k(n)$ for its fewest words on a successful board, and $A_k(n)$ for its fewest letters. As $n$ tends to infinity at fixed $k$,
$$
\begin{aligned}
 W_k(n)&=\frac{n^{2k-1}}{(2k-1)(k-2)!\,k!}+O_k(n^{2k-2}),\\
 A_k(n)&=\frac{n^k}{k!}+O_k(n^{k-1}).
\end{aligned}
$$
The word lower bound counts different applicants at unmarked dates. It still holds if arbitrary additional words can be inserted.

### The rule

Use the following patterns, with repetition denoted by exponents. Each letter used as a lower index is below the displayed date. A $P$ word can have any date.

| Word | Acceptable earlier centers |
|---|---|
| $P$, either constant or strictly increasing | None |
| $Q(x,h)=(x,h^{k-1})$ | All $P$ |
| $C(p,h)=(h,p^{k-1})$ | All $P$ of date strictly below $p$ |
| $D(p,\mathbf z,h)=(p,z_1,\ldots,z_{k-2},h)$ with $z_1<\cdots<z_{k-2}<p$ | All $C(p,s)$ with $p<s<h$ |
| $T(p,t,h)=(p,h,t,p^{k-3})$ with $p<t<h$ | The same $C(p,s)$ |

Other words have no edges. The names in the table abbreviate disjoint order types. The fixed priority in §1 puts $Q$ before $C$, and for fixed $p,h$ puts $D$ before $T$. For the latter two kinds of applicants the $C$ places are in increasing order of $s$.

**Small example.** At $k=3$ use marks $0,1,3,7,14$ as in the construction below. The marked applicants $D(1,(0),7)=(1,0,7)$ and $D(1,(0),14)=(1,0,14)$ both join $C(1,2)=(2,1,1)$. But at date 2 that word itself wants the earlier place $(0,0,0)$. The extra word $Q(0,2)=(0,2,2)$ takes it first. Removing this one word lets $(2,1,1)$ join $(0,0,0)$, so both later assignments disappear. The counting argument shows why other sparse boards cannot avoid the same kind of obligation.

### 3.1 Lower bound for arbitrary boards

Write the marks $e_0<\cdots<e_{n-1}$.

**Every marked $C(p,h)$ is a center.** Otherwise by two-mark agreement they all join a $P$ of date below $p$. With $p<p'<h$ marked, changing $p$ to $p'$ would fix that entire $P$ and give it two leaves at $h$. This violates the single vacancy.

Take $p=e_i$, $t=e_{i+1}$ and $t'=e_{i+2}$, with $h>t'$ marked. In the market at $h$ we have
$$
                        T(p,t,h)\ \longrightarrow\ C(p,t).
$$
Here is why. The center on the right cannot already have a leaf of type $D$ or a leaf $T(p,r,h)$ with $r<t$. In either case all entries of that leaf except $h$ are below $t$. Compare the histories on $\{p,t,h\}$ and $\{p,t',h\}$. The inverse match would give the very same leaf to two places, since $h$ is aligned and the lower entries are fixed. This proves availability at the turn of $T(p,t,h)$. Conversely, choosing $C(p,s)$ with $s<t$ would give the same place to two different leaves by the forward comparison. This proves the display.

In particular every earlier $D(p,\mathbf z,h)$ on the marks has joined a different $C(p,s)$ with
$$
                                p<s<t .
$$
At its turn $C(p,t)$ was available and no earlier applicant took it. There are $\binom{i}{k-2}$ distinct new dates in this one gap. Moreover for $i\le n-5$ we can use two different later $h$ above $t'$. Compare the histories on the marks of a given $D$ with the two different final dates. The first cut is above $s$, so it is **the same** $C(p,s)$ in both markets.

For this word to be a center, at its own date $s$ every $P$ with date below $p$ must have been taken before its turn. The marked $P$ alone require
$$
                              i+\binom{i}{k}
$$
distinct earlier applicants at date $s$. They need not be $Q$ words. Every such applicant is extra because its maximum $s$ is unmarked. Different $s$ require disjoint applicants. Thus
$$
 W_k(n)\ \ge\ n^k+
       \sum_{i=0}^{n-5}\binom{i}{k-2}\left(i+\binom{i}{k}\right).
$$
This is the step that uses earlier eligibility. It would fail if every word could host.

**Letters.** Take $p=e_{n-3}$, $p'=e_{n-2}$, $h=e_{n-1}$. The $P$ word constant at $p$ cannot be taken at $h$ by any $Q(x,h)$ with $x<p$, by comparing $p$ with $p'$ while keeping $h$ fixed. All $C$ at $h$ go after all $Q$. So the constant at $p$ is available when $Q(p,h)$ acts, and this word cannot choose an earlier $P$ by the same comparison in the forward direction. All marked $P$ strictly below $p$ must have gone to $Q$ with distinct $x<p$. This requires at least $\binom{n-3}{k}+n-3$ letters just in that prefix. The bound uses no assumptions about which other applicants were added.

### 3.2 An explicit board

Begin with the marked cube and insert two groups of symbols after each mark $w$ except the last. Each group uses lexicographic order on its displayed indices.

1. For every strictly increasing marked $k$-tuple $P$ ending at $w$, insert $q(P)$. For constant $P$ at $w$ use $q(P)=w$ without inserting anything.
2. For every increasing marked $(k-2)$-tuple $\mathbf z$ below $w$, insert $d(w,\mathbf z)$.

For each marked date $h$, include $Q(q(P),h)$ for every marked $P$ of date below $h$. These take the $P$ words exactly in order. All marked $C$ remain centers.

For each new date $s=d(p,\mathbf z)$ add $C(p,s)$ and the words $Q(q(P),s)$ for all marked $P$ of date below $p$. They take those places first, leaving $C(p,s)$ a center. These are the only words at such a date. At a marked $h$, for each marked $p<h$ the $D$ words take the $C(p,d(p,\mathbf z))$ in order. The $T$ words then take $C(p,t)$ for their respective $t$. No other words are required.

A subset of the marks has precisely this history with the induced list of indices. The extra $Q$ words at a marked date are obtained by looking back from marked $P$ words. Each selected $D$ adds its $C$ and activates the date $d(p,\mathbf z)$. At that date the selected earlier $P$ words bring in their own $Q$ words. There are no further additions. This proves agreement including exact pinning, since all inserted symbols lie just after their largest defining mark.

The letter and word counts in this construction are respectively
$$
 n+\binom{n-1}k+\binom{n-1}{k-1},
$$
$$
 n^k+\binom n{k+1}+\binom{n-1}{k-1}
    +\sum_{i=0}^{n-2}\binom i{k-2}\left(i+\binom i k\right).
$$
The extra $Q$ words at marked dates account for $\binom n{k+1}$. The summands in the lower and upper bounds have leading term $i^{2k-2}/((k-2)!\,k!)$. Changing finitely many last summands affects only the error term. This proves both asymptotics using elementary counting.

### 3.3 Control with the very same edges

Allow every word to host in later markets, as in the original question. Omit all the $Q$ words at the new dates. Insert one letter $b$ before the marks, add its constant word, and at each marked $h$ add $Q(b,h)$. The new $C(p,s)$ words now all join the one earlier constant at their respective dates, yet they remain available to the later $D$ words. At marked dates $Q(b,h)$ takes the extra constant, so all previous marked-date assignments stay valid.

On any selected marks the extra constant and its selected $Q$ words appear just when at least one $d(p,\mathbf z)$ is activated. Indeed the only way into this extra group from the marked part is through a new $C$ word. This condition depends only on the size of the selection. The extra letter is fixed whenever present. Thus ordinary reuse admits $O_k(n^{k+1})$ words for the same rule. For $k=3$ the comparison is a quartic upper bound versus a sharp quintic cost. The original eligibility rule needs the extra early letter in this particular construction to avoid exposing whether the least mark of the board was among the selected marks.

## 4. What was lost by ruling out chains

The original problem permits a word to host even if it joined someone. This is a second control with a different rule. It resolves an elementary special case and also shows why the support proof above cannot be used unchanged.

Use two-letter words. At date $h$, applicants $(x,h)$ for $x<h$ in order of $x$ want all earlier $(y,g)$ with $y\le g<h$. Rank the places by date $g$, with the double first, then increasing $y$. Doubles do not apply. Other words are inert. Pair the two lists in order. Histories now require iterating both directions to closure, as in the [original question](../../finite-operations/matching-histories.md).

**Proposition.** For $n\ge3$ the least alphabet size for this rule is exactly $2^{n-1}-1$.

At every marked pair $g<h$, $(g,h)$ must take $(g,g)$. An applicant of this form winning a place strictly below $g$ would, on comparing two possible smaller marks at a common larger mark, give that same place two winners. Likewise the double at $g$ cannot be taken by an applicant indexed below $g$, by inverse lookup. Use two-mark agreement to make each prohibited pattern common to all pairs before comparing the two smaller marks. Thus the double is available and the applicant cannot do better. In particular every place whose date is strictly below $g$ receives an applicant at $h$.

Given a nonempty subset $A$ of the marks start with the double on its minimum and look up its winner at the next date in $A$, then that word's winner at the following date, and so on. For $|A|\le n-1$ the whole path exists. Induct on the size, arranging one spare mark strictly between the last two dates. Every earlier place below the spare mark has a winner at the last date, and agreement transfers this path to all subsets of that size. The terminal word determines its whole path by following its unique earlier partners back to the initial double. In particular different subsets ending at the last mark give different words. There are $2^{n-1}-1$ such proper subsets, all with second coordinate that last mark. Their first coordinates are distinct, including the last mark itself for its double.

For the matching upper bound use alphabet $1,\ldots,M$ with $M=2^{n-1}-1$. The marks are $1,2,4,\ldots,2^{n-2}$ and $M$. Take the marked square and at each marked $h$ add all $(s,h)$ for $1\le s<h$. Before $h$ the places in the group starting with $(g,g)$ at a power of two $g$ have one-based ranks $g,\ldots,2g-1$, since the preceding groups have sizes $1,2,4,\ldots,g/2$. The word at rank $s$ in this group is the double for $s=g$, and $(s-g,g)$ otherwise. Applicant $(s,h)$ receives rank $s$.

Thus a path ending at $h$ with at least one previous mark has first coordinate the sum of the powers of two for its previous marks. The only missing path is the one using all marks, since its sum before the last date would equal $M$ itself. For a proper subset of marks the history consists exactly of its marked square and the words for all paths through its nonempty sublists. Indeed these include all the successive inverse lookups, and following a match downward just deletes the last date. The order of the sums is decided by the largest differing summand. The last mark $M$, when used as a mark, exceeds all proper-subset sums that occur. Every sum below a first difference uses only common earlier marks. This proves agreement and pinning. In particular there is no need for an additional letter beyond $M$.

This example has a ZFC proof and was set aside as a target. It shows that merely sharing the same earlier word across many dates can create exponentially many paths while leaving its earlier outcome irrelevant to eligibility.

## 5. Strength and the distinction from supercompactness

Let $T$ be ZFC with a separate axiom asserting the existence of a $j$-subtle cardinal for each standard positive integer $j$.

**Upper bound.** For fixed $k$ use an $m$-ineffable cardinal $\kappa$, where $m=6k$. An $(m+1)$-subtle cardinal suffices by [Baumgartner's hierarchy as stated in Friedman, Theorem 2.2](https://arxiv.org/pdf/math/9811187#page=15). Play the rule on all $k$-tuples below $\kappa$. The order is a well-order, so the greedy process exists by ordinary transfinite recursion. Every finite seed has a finite history by the two steps of §1.

For clarity, code the following questions by ordinals below $\kappa$. Ask for the numbered pattern of the history of a list of at most $m$ marks, or whether a particular position in that pattern is a particular ordinal $z$. Allow a fixed prefix of marks as parameters and take the remaining arguments from an initial segment of the varying input tuple. There is a club of ordinals closed under coding questions with parameters below them. At an increasing $m$-tuple record the set of codes of true questions below its minimum. Ineffability gives a stationary set on which these records agree below the smaller minimum. Intersect with the club and pad shorter inputs on the right. For two lists use their common prefix as parameters and compare their suffixes. The numbered patterns agree, and testing all $z$ below the smaller suffix minimum gives literal equality below the first difference. Restrict to the history of $m$ marks and use §2.

Thus ZFC with the single uniform assertion that there are $j$-subtle cardinals for every positive integer $j$ proves the uniform finite statement. There is also an arithmetic upper bound
$$
                   \mathsf{PA}+\operatorname{Con}(T)
                   \ \vdash\ \text{star histories}.
$$
Here is the syntactic argument. Use the explicit bounded test of §2. The preceding set-theoretic proof is uniform in $k$, with the hypothesis about $(6k+1)$-subtlety. PA can generate a $T$-proof of the bounded test at each numeral $k$ by instantiating this fixed derivation and invoking the corresponding scheme axiom. A failed bounded test yields a formal proof of its negation by finite evaluation. Combining the proofs contradicts consistency. This is a proof argument, not a machine formalization. No converse, arithmetic soundness claim or formal strictness relative to the Laver period benchmark is asserted.

**An obstruction to a supercompactness reversal.** Suppose one tries to use the same rule on overlapping samples from a single board on a well-order $I$. For regular uncountable $\kappa$, consider all samples $s\subseteq I$ of size below $\kappa$, with board $D\cap s^k$. Even if the board itself is arbitrary, ZFC gives a club of samples whose entire outcomes agree with restriction of the global outcome, with matches kept in both directions at the sampled dates.

To see this, take the global computation. Close a sample under the coordinates of the center of each present word and under the coordinates of each inverse lookup at a sampled date. Use projections as defaults. These are finitely many finitary operations on $I$. The closed samples are cofinal by countable iteration and closed under increasing unions of length below $\kappa$ when the union remains small. The restriction lemma works by well-ordered induction on each such sample. No measure was used.

This directly locates the problem with obtaining supercompactness by exact agreement. For independently prescribed local outcomes, normality can turn a varying partner in each sample into a fixed actual partner. That is the functional-list phenomenon of [Fuchs and Minden, §§3.29–3.33](https://www.math.csi.cuny.edu/~fuchs/Split.pdf#page=20) used in the earlier matching note. For a single fixed board the global choices already exist, and closing under them suffices. This argument does not solve the finite question. Closing a sample neither makes its histories homogeneous nor fixes values below a varying cut.

### What a reversal would have to do

There is a precise comparison with graph methods. On a given board put a vertex for each allowable edge $x\to y$ with $y$ earlier. Process edges by the order of $x$ and then $y$. Two edges conflict if they have the same source, have the same target and source date, or have the target of one equal to the source of the other. The greedy independent set in this graph is exactly the selected star edges. An earlier selected edge ending at $x$ cannot arise before $x$ acts, and a selected edge out of $y$ precludes hosting at $y$. The three conflict types give exactly the other exclusions. Thus a failed edge has a selected earlier neighbor.

This resembles [Friedman's order-invariant free-set and reduction statements, §§1–3](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf). His comparisons allow an arbitrary order-invariant conflict graph and ask for reduction on successively generated domains. Here the conflict graph is restricted to three incidence tests. Only the potential edges are variable, the selection is deterministic, and the comparison is on histories. In particular, a pair of centers can be acceptable to one another if an earlier leaf has already taken the vacancy. Treating the centers themselves as a free set fails at this step. In the three-letter example, $C(1,2)$ and the constant at zero are both centers despite their allowed edge.

There is a useful further constraint on any attempt to simulate an arbitrary conflict graph by direct edge substitution. For a potential edge $x\to y$, its earlier neighbors are covered by **two cliques**. The first consists of the other earlier choices out of $x$. The second combines earlier edges to $y$ at the same source date with all choices out of $y$. Members of the two parts of this second clique conflict with one another because one uses $y$ as a host and the other as an applicant. An earlier edge cannot target $x$ by the date inequality. Thus no three pairwise nonconflicting earlier choices can all veto a single edge directly. This bound applies even before homogeneity. It leaves open simulations by several edges. A reduction which merely grants a general predicate on earlier matchings would change the problem.

The nearest algorithmic comparisons are [common master lists](https://doi.org/10.1016/j.dam.2008.01.002) and [lexicographically first maximal matching and comparator circuits](https://www.cs.toronto.edu/~yuvalf/lfmm.pdf). The earlier-loss condition creates an extra incidence conflict across dates. I checked the project summary and archive, work on stable and repeated matching, greedy graph selection, and finite independence by order-invariant graphs. I found no exact previous formulation of this pinned star question. Priority is open. The graph comparison is a reason to investigate a possible consistency lower bound, not evidence establishing one.

### A test of the circuit approach

There is a particularly simple way to see how much freedom remains in the board. **One fixed two-letter star rule evaluates arbitrary layered NAND circuits on prescribed boards, yet its minimum alphabet for the history question is exactly $n+1$ for $n\ge3$.** This is a separate star rule from the ordinary-reuse example in §4.

* A double is always a center.
* The increasing word $(v,h)$ wants a decreasing center of date $v$, or a double at any date strictly between $v$ and $h$. The standard order puts the first option earlier.
* The decreasing word $(h,d)$ accepts only the double at $d$.

Use one date $h$ per gate and signal by a single decreasing word at that date. Center means true. For the inputs include the double at 1 but omit the double at 0, using $(h,0)$ for true and $(h,1)$ for false at distinct dates above 1. For each new layer put a single double at a fresh date $d$ after all preceding signals and before the new gate dates. At a gate with preceding-layer input dates $v,w$ put $(v,h),(w,h)$ and $(h,d)$. Repeated inputs give one increasing word.

The increasing words act first. Each true input supplies its own available center. For a false input the only acceptable double is the one at $d$, and the first such input takes it. Thus $(h,d)$ becomes a center exactly when at least one input was false. A signal may be used at any number of subsequent gate dates in the next layer because vacancies reset. Ordinary Boolean circuits can also be put in this form by carrying both a signal and its complement. In one layer each can be copied by negating the other. To add a new NAND and its complement, compute it once, then negate that result and recompute the NAND from the copied inputs in the next layer. This is an explicit construction, not an assumption about access to a general logical test in the rule.

For the history question take marks $1,\ldots,n$, their square and the extra words $(v,0)$ at marked dates, with no double at zero. Each extra word is a center. Every marked increasing word $(v,h)$ joins $(v,0)$. Every marked decreasing word $(h,d)$ joins the double at $d$. A subhistory adds only $(v,0)$ for the marks in it other than its last. This works with literal pinning. On just $n$ letters the board would be full. Numbering them from zero, $(0,1)$ is a center but $(0,2)$ joins the double at 1. Two-mark agreement fails.

The familiar reduction from circuit evaluation to greedy independent set is a useful comparison, for example [Greenlaw, Hoover and Ruzzo, §7.1](https://ldhulipala.github.io/readings/limits.pdf#page=105). The point of this test is the difference between prescribing the board and forcing the computation to survive arbitrary extra words. The small alphabet construction rules out this rule as an independence target.

## 6. Finite checks and next steps

Run `python3 -I check-star-histories.py` with assertions enabled. The program constructs the full marked cubes, plays from the order types and checks all pairs of equally large nonempty subhistories. It separately tests the original eligibility control with its extra early letter. The following counts are for the construction, not optimized boards.

| $k$ | $n$ | Letters | Words | Extra applicants at unmarked dates | Comparisons per version |
|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 15 | 153 | 17 | 110 |
| 3 | 6 | 26 | 290 | 49 | 430 |
| 3 | 7 | 42 | 517 | 124 | 1,652 |
| 3 | 8 | 64 | 883 | 280 | 6,307 |
| 4 | 6 | 21 | 1,353 | 41 | 430 |
| 4 | 7 | 42 | 2,583 | 141 | 1,652 |
| 5 | 6 | 12 | 7,801 | 19 | 430 |

All 11,011 comparisons in each version passed. The binary construction passed 32,586 comparisons for three through nine marks. For the two-letter NAND rule the program checked 4,100 input and gate signals across 100 seeded circuit examples and 8,532 additional history comparisons. These finite checks do not prove the lower bounds, extension theorem, or consistency implication.

**Decision.** Redirect the search for supercompactness away from taking induced samples of one deterministically solved board. Keep the uniform star question as a separate possible finite consistency problem below the Laver benchmark. Its strength is unresolved. There is no universe or closure certificate in the witness. Each connected component has depth one, so no single path supplies an iterated Laver operation. The examples in §§3–4 and the NAND example have elementary proofs and should not be treated as independence candidates.

**First unsettled implication.** Can ZFC prove existence of the $6k$-mark boards uniformly in $k$? A specific test is to try to combine the separate earlier applicants needed by several prospective centers at a common date. In §3 they all want nested prefixes of one list, and the same order of extra applicants works for them all. For general $R$ the neighborhoods can cross. A lower-bound argument would need to prevent extra applicants on a sparse board from occupying each critical vacancy independently. The two-clique restriction above is a test for proposed reductions. I have neither a ZFC construction for general $R$ nor a consistency lower bound for the finite assertion.

