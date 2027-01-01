> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/One-rank-expression.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# One rank expression

30 December 2026 · Exact and Cover after the [rank checkpoint](README.md)

I would use **Bids** for the short question and **Selectors** to work on reversals. Both use a single numerical recursion. In each, the distinction between Exact and Cover is whether an increasing sequence can skip elements of one set.

## 1. Bids · The whole question

On a finite ordinal $P$ use the zero-based rank
$$
 r_S(p)=\begin{cases}|S\cap[0,p)|&p\in S,\\-1&p\notin S.\end{cases}
$$
A row is an $n$-tuple of nonempty subsets of $P$. Its height $h$ is the largest point occurring in it. Identify points with singleton entries.

A **rank expression** starts with $0,1$, the maxima of displayed entries and the displayed scores. It may repeatedly take the rank of a number in a displayed entry or in a pair of computed numbers. Pairs are sets, so ties collapse. Computed numbers may include $-1$.

**For every $n\ge2$ and one rank expression $E$ on $n+1$ rows with scores on the last $n$, find the following.**

* A finite ordinal $P$ and a row family $D$. From any row, choosing each entry independently from its entries or their maxima must give a row in $D$.
* A set $H$ of $2n+1$ marked points with middle $a$ and last $b$, a set $T\subseteq P$, and an increasing sequence $x_0,\ldots,x_b$ in $T$ with $x_i=i$ below $a$ and $x_a\ge |T|$. In **Exact** the sequence exhausts $T$. In **Cover** it may skip elements.
* All rows over the following alphabet must occur, allowing arbitrary mixing and repetition.
  $$
  H\cup x[H]\cup\{T\cap[0,x_p]:p\in H,\ p\ge a\}.
  $$

In order of increasing height, score $u$ by
$$
 s(u)=\min\Big(\{h(u)\}\cup
 \{h(v_1): h(v_i)<h(u)\ \text{for all }i,\quad E(u,v_1,s(v_1),\ldots,v_n,s(v_n))=1\}\Big),
$$
where the $v_i$ range independently over $D$.

Require two properties.

1. In every row $u$ through height $b$ all entries have size at most $a$. Applying $x$ pointwise gives a row $xu$ with $s(xu)=x_{s(u)}$.
2. On rows of marks ending in $a$, the score if below the minimum, otherwise a blank, depends only on the order type, with ties.

The only free computational input is the expression. No tables of predicates or auxiliary colorings are part of the instance.

**Example.** Write $[p<q]$ for $r_{\{p,q\}}(q)$. It is exactly 0 or 1. At $n=2$, let $E$ ask if the maximum of the first entry of $v_1$ is below the maximum of the first entry of $u$. On all plain pairs over $0,1,2$, the row $(2,1)$ scores 0 and $(0,2)$ scores 2. This illustrates the calculation alone.

### A qualification about simplicity

This is a genuine reduction in the kinds of objects to be specified. The expression still has substantial computational freedom. For bits $i,j$,
$$
 \neg i=[i<1],\qquad i\wedge j=[(\neg i)<j].
$$
Thus arbitrary finite order tests can still be compiled into the expression. This is a useful normal form. It leaves open the more demanding problem of finding a single fixed low-complexity expression with interesting strength.

## 2. What has been proved

Write $O$ for the original return-map question, $R$ for the [rank question](Rank-Exact-Cover.md) and $B$ for Bids. Write $S$ for the selectors defined below. All arrows here are paper reductions formalizable in PA, separately in Exact and Cover.
$$
 R\ \Longrightarrow\ S\ \Longrightarrow\ B\ \Longrightarrow\ O.
$$
In particular the existing paper bounds of one strongly compact cardinal for Cover and one supercompact cardinal for Exact suffice. The earlier lower argument using the plain Friedman fragment transfers. The arrows do not give a compactness-level lower bound.

A further formulation **does** have a two-way proof. Call a nonempty subset $U$ **separated** if
$$
 U\cap[0,|U|)\text{ is an initial segment of }P.
$$
Equivalently, every member moved by its rank is at least $|U|$. Require this of every vertex in $R$ or every occurring entry in $S$, writing a subscript $*$.
$$
 R_*\quad\Longleftrightarrow\quad S_*\text{ for a single selector}
 \quad\Longleftrightarrow\quad S_*\text{ for all selectors simultaneously}.
$$
The last statement asks for one and the same board. It has a finite check by §6. The rank checkpoint already constructs separated sets. Thus this whole line has the same sufficient hypotheses. I do not know whether $R$ implies $R_*$.

## 2A. A superficially stronger Bids question, exactly equivalent

One may instead give just $n$ and demand a **single board for all rank expressions of depth at most $n$**. Score separately with each expression. The depth of an input is zero and each rank takes one plus the greatest depth of its arguments. This removes the free expression from the input, at the cost of checking the finite closure to depth $n$.

First, Bids for one expression gives a common board for any finite list at the same arity $r$. Use the low-anchor encoding in §3. On a current code require the first $r$ lower rows to be codes for the same index, ignoring the extra lower rows. Apply the relevant expression to their payloads. Code heights are payload heights, so this gives the same bid and hence the same score. On a plain high comparison probe require the second lower row to code the plain payload for that index and the first to be constant plain at the second's score. That score is an attained row height. Both required rows are strictly below the probe. All checks are finite Boolean combinations of comparisons, with singleton status visible by top rank zero. In particular no comparison of arbitrary sets is needed. The Boolean identities in §1 implement the combined test by one rank expression. The same low and high reservations, terminal probes, and trimming as in §3 give the simultaneous conclusion, including the old size restriction. Apply this to the finite list of all expressions of depth at most $r$.

Conversely, suppose the depth-bounded statement and fix an expression at arity $r$ with arbitrary depth. In a much larger arity $N$ read just the first $r$ slots of the first $r$ lower rows and of the top row. In each of the first $r$ lower rows require every extra entry maximum to be at most the maximum of its first $r$ entries. This is a conjunction of $r(N-r)$ conditions, each a disjunction of $r$ comparisons. A balanced tree of Boolean operations has depth at most $C_r+C\lceil\log_2 N\rceil$ for fixed $r$, since each gate takes bounded rank depth. The original expression contributes a fixed depth. Take $N$ large enough that the total depth is at most $N$.

Project the domain to its first $r$ coordinates. Every projected row can be padded by repeating its last entry, by reselection. For **any** padding in the domain that does not raise height, induction gives exactly the projected score. The extra guard prevents incorrect bids or incorrect lower scores, and every desired lower list can be padded, with additional list members supplied by repetition. Copy and size follow by canonical padding. Marked rows ending in $a$ still end in $a$ after padding and their minimum is unchanged. Keep the middle and $r$ marks on each side, trimming $T$ and $x$ as usual. This proves the reverse reduction.

Both arguments work also if every occurring set is required to be separated. Neither argument swaps two unbounded quantifiers on a fixed board.

## 3. Selectors and simultaneous play

Use exactly the Bids board and conditions, with two changes. Drop the requirement that old entries have size at most $a$. Replace the calculation by the following slightly more general one.

A **selector** takes a row $u$ and up to $n$ lower rows with their scores, including the option of an empty list. It can start from 0, entry maxima and lower scores, apply ranks in displayed entries, compare the resulting numbers including $-1$, and compare entries for equality. A finite decision tree on these data returns one of those computed points or passes. A return of $-1$ is a pass. Take the least return over all lists, defaulting to the current height, which is always a candidate. The decision tree can distinguish list lengths. There is no other numerical constant and no pair operation needed in this definition.

**Lemma.** Requiring one selector at a time is equivalent over PA to requiring any prescribed finite list of selectors on a common board. The result holds with and without separation.

Fix a finite list at row length $r$. In a much larger instance of length $N$ a code consists of the $r$ entries of a payload $u$, a plain point $z$ strictly below all its maxima, then bits identifying the selector written using the plain points $z$ and $\max u_1$, and deterministic repeats of $z$ to fill the row. Keep $u$ if any such code is present. Reselection makes every selector available at the same anchor. One may use different anchors for different rows. The retained rows admit all reselections and copy with their anchors.

On a code use lower lists of at most $r$ codes of the same selector, with independent anchors. Apply that selector to the decoded data. Induction on height gives the exact intended scores on all codes, independently of anchor. This already gives simultaneous copying. Equality tests allow one to check the code, and a singleton is recognized by its zero top rank.

There is an issue with regularity. The low anchor changed the minimum. Reserve the lowest and highest marks for auxiliary use, retaining $r$ marks on each side and $a$. The lowest mark works as an anchor for every mixed row on the retained grid. Use a separate probe case of the same selector. For a plain payload ending in $a$, put the reserved high point $Q$ in the anchor slot, use $Q$ and the first payload point for the bits, and put the last payload point in the final slot. Require only that the anchor slot be above the payload and the last slot agree with the last payload point. No test needs to name $a$ or $Q$. A single lower code with the matching plain payload and index offers its score. This is a disjoint case from the low codes. Those probes end in $a$, preserve the minimum and have the same order type for a fixed index and payload type. They give exactly the simultaneous regularity needed. Choose $N$ initially with enough bits, spare marks and a final slot.

Trim $x$ and $T$ through the new last mark and its image. This preserves the sequence requirements and all required initial sections. An initial section of a separated set is separated. Nothing about the padding has changed the individual sets.

## 4. From Rank to Selectors

For clarity, $R$ uses a simplicial complex on nonempty subsets of a finite ordinal. For a nonempty face $F$ let $h(F)=\max\bigcup F$. A local color at $F$ is bounded from above under rank-preserving relabelings by the use of at most $|F|$ lower witness faces with their colors. More precisely one chooses such witnesses so that any partial relabeling carrying all these faces to faces and preserving the witness colors has $c(eF)\le e(c(F))$ with the right side defined. It injectively renames vertices and points preserving order, 0, maxima and ranks including undefinedness, on a point domain closed under these ranks. The mixed alphabet is one face and the old faces copy preserving all local colors. For every local coloring and size $d$ there are at most $d$ distinct colors below the minimum on plain marked $d$-faces containing $a$.

The table lemma in the checkpoint is convenient here. A top face with a list of lower colored faces determines a diagram of their shared vertices and the ordered points generated by 0, all maxima and lower colors under all displayed ranks. The top color is hidden. For each such diagram one may offer any of its generated points. Taking the minimum of the height and all offers from lists of at most $|F|$ lower faces produces exactly the local colorings as the tables vary. For one direction use an attaining offer as support. In the other direction the identity on the generated points forces the color to be generated, and the support inequality makes the offers from chosen supports safe at every occurrence.

Fix a selector of arity $n$. We give the reduction since the unordered faces, arbitrary repetitions and shared entries matter here.

1. For each surjection $\pi$ from the $n$ slots onto an ordered list of $s$ distinct entries choose a different total size $m_\pi>2n+2$. Put $M=\max m_\pi$. Take a Rank instance with sufficiently many marks as detailed below.
2. Keep rows for which at most one nonsingleton per maximum occurs, and whose distinct entries occur in a face together with their singleton maxima and $M$ lower singleton points strictly below every entry maximum. This gives coordinate closure and copying. Canonically order the distinct entries by maximum, singleton first at a tie.
3. Code a row as the $s$ entries of its support together with $m_\pi-s$ low singletons from such a face. Total size tells us the surjection and hence how many initial singletons to remove. The code has the payload height. In a table calculation at a code, each lower row is represented by a lower code **and** a second face verifying the full condition in step 2. The same entries occur in both faces. Their equality is visible. All the needed verifying faces exist by downward closure. This avoids erroneously reading rows that have a few low singletons but lack the full allocation of $M$.
4. There are at most $2n$ witnesses. Every point computed by the selector, if defined, is generated in the diagram and all branches can be read there. Offer its output. Induction gives the intended scores at every valid code. Unverified lower codes cannot enter. Color preservation on those faces gives score preservation on the corresponding rows.
5. Reserve the lowest $M$ marks and the greatest mark $Q$. For each order type of a plain row $u$ ending in $a$, take a separate extension of the same code calculation. On the plain face consisting of the $d$ distinct entries of $u$ and $Q$ above them, use the prescribed order type to recover $u$ from the first $d$ entries. Require a lower code for $u$ and its verifying face. Offer that code's color. There is room for the two witnesses even if $d=1$. These comparison faces are smaller in cardinality than any code, so the calculations on valid codes do not change.

The probes contain $a$ and have minimum $\min u$. For each fixed type at most $d+1$ different small values occur, plus a blank. Finite product Ramsey on the low and high choices, successively for the finitely many order types, yields $n$ retained marks on either side of $a$ with the required agreement. For a single split homogenize the high choices by their full tables over finitely many low choices and then homogenize the low choices. Choose the sizes backwards before applying $R$. Using the reserved low marks gives all rows on the mixed alphabet. Trimming preserves the stated requirements. The proof preserves separation when present.

## 5. From Selectors to Bids and on to the original

### $S\Rightarrow B$

We must deal with a detail. A rank expression may use the literal number 1 as an input of a displayed set. An order-invariant selector need not recognize the point 1.

Give the selector board two new fixed points at the bottom. Translate every old point $p$ to $2+p$. Translate each singleton to the corresponding singleton, and a nonsingleton $U$ to
$$
 U^+=\{0,1\}\cup\{2+p:p\in U\}.
$$
Translate rows entrywise. Extend $x$ by fixing both new points. Put both new points in the translated $T$, and translate $H$. The new threshold is $a+2$. Required cuts are translated nonsingletons since $a\ge2$. Reselection and copying are preserved.

The selector can simulate the expression before the translation. Keep four possible kinds of result, namely $-1,0,1$ and a shifted original point. Ranks in computed pairs are $-1$, 0 or 1. Their values and all comparisons are determined. At a shifted input a nonsingleton returns the shifted rank or $-1$. At inputs 0 and 1 it returns that input. A translated singleton returns 0 only at its own maximum and $-1$ otherwise. Every entry returns $-1$ at $-1$. Induction on the expression compiles its output test into a finite decision tree. On lists of length $n$ return the first lower height when it passes. Otherwise pass without an offer. Thus scores in Bids are exactly the translated scores.

Use §3 to require simultaneously the selector returning $\rho_{U_i}(\max U_i)$ on the empty list for each position $i$ of the current row. Each value $|U_i|-1$ then has to be fixed by $x$, because copying preserves cardinality. This gives $|U_i|\le a$ before translation and $|U_i^+|\le a+2$ afterwards. Hence the Bids size condition follows. Adding the common initial block to nonsingletons also preserves separation.

### $B\Rightarrow O$

Fix the input of the [original question](Return-maps.md), with word length $r$, $t$ lower words, $k$ marks per side and test $B_0$. Choose $n\ge\max(r+2,t+1,k+1)$. A singleton is a plain point. A nonsingleton is interpreted as its zero-based rank map, which is increasing and at most the identity. One can use the sets as labels. The plain case is detected by top rank zero. Since old sets have size at most $a$, their ranks are fixed, so rank maps commute with copying on copied inputs. Through the last retained image, the rank of $T$ is exactly the required inverse or cover.

Pad an $r$-word $u$ to $P(u)$ of length $n$ by repeating the plain height of its first entry. Use the domain of $u$ for which $P(u)$ occurs. Reselection and copying hold. The following two cases of **one expression** suffice.

* On a padded row require lower rows $2,\ldots,t+1$ to be padded, and apply the old order test to the decoded payloads and their scores. Require the first lower row to be constant plain at the first entry height of the second lower row. That constant exists by reselection. The bid is now exactly the old bid. Ignore any further slots. Induction proves score agreement.
* On a plain payload followed by a point $Q$ greater than all its entries, further copies of $Q$ up to the penultimate slot and any last plain point, require the second lower row to be $P(u)$ and the first to be constant plain at its score. The constant exists because every score is an attained row height. The two required rows fit below $Q$. The score of the probe is the score of the payload.

The cases are disjoint. All tests are Boolean combinations of comparisons of the allowed numbers, including tests for missing ranks via $z<0$. The displayed pair-rank identities in §1 give literally one expression.

Use the highest mark as $Q$, take $a$ in the final probe slot, and retain $k$ marks on each side of $a$. On probes of the same old order type relative to $a$, order type is constant and the minimum is $\min(a,\min u)$. Thus the terminal condition of Bids gives the complete original regularity. The mixed cube survives by padding. Restrict the copy and return to the new endpoints. This proves the implication in PA.

## 6. Why separation gives a full converse

For a separated set of size $s$, any strictly moved input is at least $s$, and its output is below $s$. No descending path under a family of $m$ such operations can use any one of them strictly twice. Therefore the closure of $l$ points under $m$ operations has a bound depending only on $m,l$. For instance $l(1+m+\cdots+m^m)$ suffices for $m>0$. Undefined evaluations add no points. This is a concrete payoff from the additional assumption on the sets.

In an $n$-slot selector calculation a list displays at most $n(n+1)$ sets. The number of starting points is bounded too. Thus there are only finitely many possible ordered diagrams with all rank values, definedness, equality of entries, slot data and lower scores. Every selector has an equivalent finite table on them. Conversely every choice of an output point or pass on each diagram is implementable by a selector. Enumerate all rank paths of length at most the number of displayed sets, ignoring paths once undefined, and compare their results, including equalities and their definedness. This identifies the entire diagram since one additional application either fixes a point, hits an existing point or is undefined. A selected point is one of the enumerated terms. Thus the finite-list lemma gives one board serving **all** selectors at that arity.

### From one separated selector statement to the separated rank question

Fix a desired Rank instance with $k$ marks each side. Use at most $q=4k+3$ vertices per face. This covers the entire required mixed face. Each Rank diagram for this size bound uses at most $q(q+1)$ vertices and hence has a uniform finite bound by the previous argument. The number of tables for the local coloring calculation in §4 is therefore bounded before any board is chosen.

Take the simultaneous separated selector version at $N$ much larger than $q$, with room for a list of $q$ distinct entries, a repeated first entry marking its end, and more padding. Keep any $k$ marks on either side and $a$, and trim the copy and $T$. Declare a face to be any nonempty set of at most $q$ distinct entries occurring together in a row. This is a complex. Its required mixed face occurs. To copy an old face first reselect a row using just that face, and copy the row.

For every Rank table implement the following selector. A code is an enumeration of the distinct vertices of a face followed only by repetitions of the first vertex. The first repeat locates the end of the distinct list. Only face sizes at most $q$ are permitted. These codes are available in every order and recognizable by entry equality. On code faces accept lists of at most the decoded face size of lower codes and compute their generated diagram. Shared vertices are recognized by equality across codes. The selector may return the least allowed point on that diagram or pass. It ignores the enumeration order. By induction all codes of the same face have the intended color, and the selector copy law therefore preserves it.

For each $d\le 2k+1$ with $d\ge2$ and slot $j$ of $a$, add a disjoint probe case to the selector, using a separate selector for each case. Read the first $d$ distinct increasing points of a plain row as the face $A$. Fill the next positions through the penultimate slot with a single higher spare mark $Q$ and the last with the $j$th point of $A$. Choose $N\ge q+4$ and leave the highest mark spare. These are not codes since the first repeat is of $Q$, not the first entry. Require a single lower code enumerating $A$, and return its score. This gives exactly $c(A)$ on the marked probes. Those ending in $a$ have one order type and minimum $\min A$ for fixed $j$. Thus there is at most one small value per slot of $a$, hence at most $d$ overall. At $d=1$ there is just one face to check. The same selected board works for every table and every probe.

This proves $S_*\Rightarrow R_*$. All coding, finite enumeration and height inductions are primitive recursive or available in PA. Conversely §4 and the finite-list lemma give $R_*\Rightarrow S_*$ even with all selectors simultaneously.

### Where the upper proof gets separation

In [§§4–5 of the checkpoint](Rank-Exact-Cover.md) the strict outputs of each matching all precede its first strict input. The set realizing the matching consists of an initial block and a tail starting at that first input. Its size is one plus the last output. The fillers for missing ranks are placed in the tail. Consequently the entire tail starts at or above the size, exactly separation. Singleton vertices satisfy it too. This proves the stronger upper bounds without an additional large cardinal. It does not turn an arbitrary $R$ witness into a separated one.

## 7. A limitation and an alternate game

If the Bids expression ignores ranks in displayed sets (it can still take pair ranks of the numerical data), **one measurable suffices for either version**. In the rank checkpoint's final control, all vertices are singleton points, marks are chosen in the image of a normal-measure homogeneous set, and a finite cut preserves the scores. One can also see this directly. Compute the Bids score on all tuples of ordinals below a measurable $\kappa$. It uses only maxima, lower scores, 0 and 1. Homogenize the regressive score or blank for each order type on a measure-one set using normality, then choose the marks in its image under the normal ultrapower with $a=\kappa$ and $b<j\kappa$. The ordinal calculation is absolute on each prefix, so $j$ preserves it. Retain the mixed heights and close the plain rows under reselection and one attaining list for every decrease. Add all copies of old rows. This is finite by descending heights, and copied attaining lists suffice for those added rows. Retain 0 and 1 as well as all the required point images. Take $T$ equal to the range of the finite copy. Add the required high prefixes as alternative entries at the same heights on the mixed grid. Since the test sees only maxima, projecting those rows to plain rows leaves every score unchanged. This gives even Exact. Thus the role of the displayed sets is worth testing separately from the power of Boolean comparisons.

For a same-board equivalence rather than this chain of reductions, the companion note *rank-games.md* gives a finite price audit. In particular the audit can use any fixed priority order for challenging the posted prices. It stops after at most twice the number of faces. A separate note, *team-prices.md*, pursues an alternative using pairwise compatibility of offers and indexed obstructions without a copying map.

### Finite checks

On the 255 nonempty subsets of $\{0,\ldots,7\}$ I checked the translation in §5 for each input from $-1$ to 9, a total of 2,805 cases. I also checked the equivalence of the two separation conditions on those sets, preservation by the translation and by taking initial sections on the 87 separated sets, the Boolean identities and the nine plain-pair scores in §1. This tests small parts of the proof only.

## What remains open

* Can the comparison freedom be cut down to a single fixed bounded-depth operation while retaining a genuine large-cardinal lower bound?
* Does either $B$ or $O$ imply its Rank counterpart? Does requiring separation cost strength for Rank?
* Can the interaction of taking ranks in a covering set with copying be used in a lower bound beyond the old plain fragment?

These statements and reductions are paper arguments. No formal verification or new compactness-level lower bound is claimed.

