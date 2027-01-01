> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/crossed-matchings.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# When the copying map enters the competition

Research draft. The two questions have direct upper proofs from local forms of strong compactness and supercompactness. The common lower bound comes entirely from Friedman's finite functions. Whether copying adds any consistency strength is open.

## The finite questions

Given positive integers $k,r,t$ and two finite tests, build the following board. A word has $r$ letters from a finite chain $X$, and height $h(u)=\max u$. A family of words is closed if it contains every word made by reselecting the coordinates of any one member, allowing repetitions. Use a closed family $D$. A matching is a strictly increasing partial map $m:X\rightharpoonup X$. Supply a finite list including the empty matching. Each entry has its own closed family $E_m\supseteq D$. Repeated maps with different families are permitted.

Both scores below use the same rule. For a word $u$, try all ordered lists $v_1,\ldots,v_t$ of words of strictly smaller height in the relevant family. A successful list nominates the first letter of $v_1$. Take the least nomination, defaulting to $h(u)$. The tests are arbitrary Boolean combinations of order comparisons on displayed letters and graph incidences $m(p)=q$ on displayed letters. An undefined value makes that incidence false.

1. For each $m$ compute $f_m$ on $E_m$. The first test sees $u$, the $v_i$, and $f_m(v_i)$.
2. Compute $g$ on $D$. For each list also try every $m$ with $\operatorname{dom}m\subseteq\{p:p<u_1\}$, where $u_1$ is the first letter of $u$. The second test sees $u$, the $v_i$, $g(v_i)$, $f_m(u)$ and $f_m(v_i)$.

Choose $2k+1$ marks $H\subseteq X$ with middle mark $a$. Require $H^r\subseteq D$. For each weak order type of words in $H^r$, either all scores $g(u)$ are at least $\min u$, or all are the same and strictly below $\min u$ for each such word.

Now take a finite chain $Y$ containing $X$ as a suborder and a strictly increasing $x:X\to Y$ fixing everything below $a$, with $x(a)>\max X$. Form a new board on $Y$ with outer family $xD$, using coordinatewise images. Copy each matching by taking exactly the pairs $(x(p),x(q))$ for $(p,q)\in m$, with family $xE_m$. Add **one** extra matching $y$ with a closed family containing
$$
 (\operatorname{fld}D\cup x[\operatorname{fld}D])^r,
$$
where the field is the set of letters appearing in the words. Recompute with the original tests. Require
$$
             g'(xu)=x(g(u))\quad (u\in D).
$$

* **Cover** requires $a\in\operatorname{dom}y\subseteq\{z:z<x(a)\}$, $y$ fixes the members of $X$ below $a$, and $x[X]\subseteq\operatorname{ran}y$.
* **Exact** requires $y=x$ with domain exactly $X$.

Each assertion quantifies over all inputs. Checking a witness is primitive recursive. Exact implies Cover over PA. Neither question asks for an ambient structure or the solution of a theory. Mixed words matter. On $xD$ alone the graph of $x$ looks like a copied partial identity below $a$. The extra matching is instead scored on words combining both alphabets, where the missing edges and the new ones can affect which lists win.

**Example.** Take $k=r=t=1$, $X=D=\{0,1,2,3\}$, $H=\{1,2,3\}$ and $a=2$. Use full local families. The local test is $m(v)=u$ and the outer test is $f_m(u)<u$. With only the empty matching the source score is the identity and the marks are regular. Use $Y=\{0,1,2,3,4,5\}$ and $x=(0,1,4,5)$ in input order. Merely copying preserves the score. Adding $x$ with its full local family gives $f_x(4)=2$ using the old input $2$, and $x$ is eligible there. The outer list $v=0$ now wins, so $g'(4)=0$ instead of $4$.

To repair the witness include in the source all three singleton matchings $0\mapsto i$ for $1\le i\le3$. The scores on the marks are constantly $0$ and their copies already attain the least possible answer. Adding $x$ cannot change it. The remaining source score $g(0)=0$ is preserved as well.

## Upper bounds

Put $\lambda=2^\kappa$. For Cover it suffices that there be a fine $\kappa$-complete ultrafilter on $P_\kappa\lambda$. For Exact take it normal as well. Here $\kappa$ is uncountable. The proof is in ZFC with the stated assumption, uniform in the finite inputs. The standard ultrapower gives an embedding $j:V\to M$ with critical point $\kappa$. In the first case $M$ has a cover of $j''\lambda$ of internal size $<j\kappa$. In the second it contains $j''\lambda$ itself and is closed under $\lambda$-sequences. Both yield a normal measure $U$ on $\kappa$.

A full board on an ordinal consists of all words and all increasing partial maps with all their local domains full. This is a set. Replace both finite recursions by well-founded recursion on height, taking the least successful nomination. Full-board scores up to height $h$ are unchanged on truncating the alphabet to $h+1$. In the local calculation only pairs in $(h+1)^2$ can be queried, since every value is bounded by its word height. In the outer calculation truncate an eligible matching to these pairs, which keeps it eligible. Conversely a truncated matching already qualifies unchanged in the larger alphabet. Induction on word height gives the claim.

### Why the middle mark can move

Let $i:V\to N$ be the ultrapower by $U$. In $V$ take a set $A\in U$ on which the outer score of the full board on $\kappa$ is regressively regular. For each order type, first homogenize whether the value lies below the minimum, then in the regressive case make it constant. For completeness, a regressive function of an increasing tuple is constant on a measure-one set of tuples of the form $[A]^s$. For each fixed nonempty prefix decide the last-coordinate value on a $U$-large tail by completeness, then use diagonal intersection over prefixes grouped by their maxima. Apply induction on arity, starting with normality for one variable. The same argument applies to the two-color test after discarding the first two ordinals. There are finitely many types.

In $N$, $i(A)$ is homogeneous in this sense for the full board on $i\kappa$. It contains $\kappa$ by normality and has arbitrarily many points on both sides of $\kappa$. Select $2k+1$ of them with middle $a=\kappa$, put $\theta=\max H$, and take the full board $B$ **as computed in $N$** on $I=\theta+1$. The truncation observation gives the required regularity. In $V$ keep exactly this set of matchings. The computations with a given board are absolute by well-founded recursion. We never assert $N$ contains all partial maps seen by $V$.

### Why the extra matching can compete

We have $\theta<i\kappa$ and $|i\kappa|\le\kappa^\kappa=\lambda$ in $V$ by counting ordinal representatives. In particular $|I|\le\lambda$. Write $J=j\upharpoonright I$. In the cover case, transport the cover of $j''\lambda$ by the image of a surjection $\lambda\to I$, obtaining $Z\subseteq j(I)$ in $M$, of internal size $<j\kappa$, covering $J[I]$. In the exact case take $Z=J[I]$ using closure, or the image of the exact seed. Its increasing enumeration $b$ has length $<j\kappa$ in $M$, since $j\kappa$ is a cardinal there and $Z$ has internal size $<j\kappa$. In particular $\theta<j\kappa$. The enumeration fixes every ordinal below $\kappa$ and is defined at $\kappa$. In the exact case $b=J$.

By elementarity $j(B)$ is the full board on $j(I)$ **as computed in** $N'=\operatorname{Ult}(M,j(U))$ inside $M$. This assertion uses the set-coded first-order definition of the original normal ultrapower. By normality of $j(U)$, $N'$ is closed in $M$ under $j\kappa$-sequences of its members, and contains every ordinal. Indeed a sequence of representatives of length $j\kappa$ yields the desired list by evaluating its ultrapower image at the usual seed and restricting indices to $j\kappa$. Therefore $b\in N'$. This is why the extra matching is a real competitor in the board where elementarity gives
$$
                 g_{j(B)}(Ju)=J(g_B(u)).
$$
For Cover no claim that $J\in M$ is needed.

### Finite extraction

The following order of selection prevents new obligations when extra letters enter either alphabet.

1. Start $D$ with $H^r$. At each retained word with a nondefault $g_B$ choose one attaining list and matching, then include those lower words. Bundle each word with all coordinate reselections before descending. Bundle heights strictly decrease along witness edges and branching is finite. Thus $D$ is finite. Keep the selected matchings and the empty one.
2. For each kept $m$ close $D$ under witnesses for $f_m$ in $B$, again bundling reselections. This gives a finite $E_m$. In $j(B)$ do the same for the one matching $b$, starting with $(\operatorname{fld}D\cup J[\operatorname{fld}D])^r$. Denote this finite family by $E_b$. Its scores are calculated at **all** these mixed words.
3. Start $X\subseteq I$ with all source letters just used. For each retained $m$ that was ineligible for some $u\in D$, choose such a $u$ of largest first letter and include both endpoints of one edge $p\mapsto q$ of $m$ with $p\ge u_1$. Thus restriction of $m$ to pairs in $X^2$ preserves every eligibility decision on $D$. In the exact case include $I\cap\operatorname{fld}E_b$ in $X$. No new words are required at the new letters. Now put $x=J\upharpoonright X$.
4. Take $Y$ containing $X$, $x[X]$, the letters of $E_b$ and, in Cover, both endpoints of the edge of $b$ at $a$, its edges fixing $X$ below $a$, and the edges covering $x[X]$. In Cover retain these edges and every graph pair of $b$ in $(\operatorname{fld}E_b)^2$. In Exact retain precisely $y=x$. In either case incidence on every pair of letters of $E_b$ is correct, including negative incidences. For Exact this follows from $I\cap\operatorname{fld}E_b\subseteq X$. Eligibility of $y$ at $xu$ is equivalent to $u_1\ge a$, exactly as for $b$, since the edge at $a$ remains and the domain lies below $J(a)$.

For each local calculation on the selected supports, induction on height proves exactness. Every successful list is valid in the original board and an attaining list is present for each nondefault answer. All scores are letters of the relevant support. This proves exactness for $f_y$ on mixed words too. For copied matchings the finite local computation is simply transported by the order isomorphism. Although the finite pairs may be far fewer than those of $j(m)$, elementarity at each original word gives the same local value there, and the retained disqualifying edge guarantees the same eligibility. Graph atoms on transported displayed letters agree with $j(m)$ by elementarity. The same witness argument gives exact source $g$. Induct now on the height of copied words. Attaining lists transport. No smaller nomination can appear, since every one from a copied matching or the new matching is valid in $j(B)$, with all tested scores already correct. This completes the upper proof.

## Controls and lower bound

* **Finite graph tests alone.** Delete the local-score inputs from the outer test, retaining arbitrary positive and negative graph incidences. One measurable suffices for Exact. Take $j=i$ above, so $\theta<j\kappa$. Extract the outer source witnesses as before. At any copied word where the extra matching is eligible, its answers on the finitely many displayed pairs can be realized by just the true graph pairs among them. This finite increasing partial map belongs to $\operatorname{Ult}(N,i(U))$ and is eligible there. False incidences remain false. Therefore every possible improvement via the extra matching would already improve the full target computation. No closure through $\theta$ is used. With local scores available, a finite trace need not have the same minima on all earlier words, so this argument stops. This is an obstruction to a proof method, not a lower bound.
* **Move the last mark only.** With no marks required above $a$, one normal measure suffices for the full version. Take $\theta=\kappa$ so the graph on $I$ is simply identity below $\kappa$ together with $(\kappa,i\kappa)$, present in the internal second ultrapower. Even a fixed finite number of additional letters above $a$ without joint regularity can be treated using finitely many successor pairs.
* **Lower bound over ZFC.** Let the outer test ignore matchings and local values. The empty matching is always eligible. Given a bounded existential rule in Friedman's Lemma 5.3, reserve $v_1$ to nominate a letter $z$ and use the remaining lower words and their outer scores as its witnesses. Every $z\in\operatorname{fld}D$ below the current height can be nominated, by closure under coordinate reselection. Thus $g$ is exactly his $\mathrm{Df}(B;D)$ after increasing renumbering. Take enough marks for the requested cube. This supplies Lemma 5.3, whose downstream argument in §5 through Lemmas 5.84, 5.90 and Theorem 5.91 yields consistency of ZFC with a separate existence axiom for each standard finite degree of subtlety. This imports Friedman's published proof. No PA formalization or stronger lower bound is claimed.

**Assessment.** The questions are arithmetic and use a single greedy construction twice. They have a real lower bound, but it currently ignores the copying rule. The closest project comparison is [replay of a single greedy rule](../finite-operations/replay-friedman-comparison.md). Here the copy itself enters the recomputation and receives its own score on the union of old and new letters. A literature search by increasing matchings, finite functions, supercompactness and order-invariant graphs found no exact identification. Priority is open. First try to simulate the local scores of the added matching using one measurable, or even finite-order subtlety. The reverse of Exact implies Cover is also open.

**References.** H. Friedman, [Finite functions and the necessary use of large cardinals](https://arxiv.org/pdf/math/9811187), Annals of Mathematics 148 (1998), 803–893, especially pp. 839–840 and 892. For standard ultrapower background see T. Jech, [Very large cardinals](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/20-very_large_cardinals.pdf), Chapter 20.

## Decisive weaker upper bound for the version above

The displayed version already follows from a measurable. Use the full board on a measurable $\kappa$. Skolemize the structure with ordinal points, matching tokens, graph membership, both score functions, and a well-order for choosing witnesses. A normal measure supplies indiscernible ordinals with all lower ordinal parameters, by diagonal intersection of homogeneous sets for the countably many formulas and the parameter tuples below each ordinal. Choose the marks there, also homogenizing regressivity as before. Replace the middle mark and its suffix by fresh indiscernibles above the supremum of the countable Skolem hull of all the marks. The induced hull isomorphism restricts to a strictly increasing map $J$ on its ordinal part $T$. It fixes every hull point below $a$, by applying indiscernibility to the equation naming that point as a term, and it sends $a$ past all of $T$.

Every outer and local witness for the finite source extraction can be chosen in the hull, including disqualifying edges and matching values. The map $J$ itself, with sparse domain $T$, is an eligible competitor in the full board at $Ju$ exactly when $u_1\ge a$. Close the extra local family under its actual witnesses there, then add only $T\cap\operatorname{fld}E_J$ to the finite source letters. This suffices for graph tests on the retained words. The previous proof of transfer now works by the hull isomorphism. No requirement put mixed witness letters outside $T$ into the source. Thus the two large-cardinal upper proofs alone give no adequate evidence of the desired strength.
