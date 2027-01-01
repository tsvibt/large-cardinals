> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/greedy-dictionaries.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A finite dictionary that works for every repetition test

**Research note · 23 December 2026**

The claim here is a reduction to and from parts of Harvey Friedman's *Finite functions and the necessary use of large cardinals* (1998). The reductions are my proposed arguments. I have not had them independently checked. I use Friedman's set-theoretic results, and do not claim a new large-cardinal hierarchy or an exact reflection equivalence.

## 1. A finite experiment

Fix a positive integer $d$. A dictionary $W$ is any subset of $[N]^d$, where $[N]=\{1,\ldots,N\}$. Scan the words in increasing lexicographic order. Each word gets one answer, a letter of $[N]$. A record is a word followed by its answer.

A **pattern** is a partition of the positions in a list of $s$ records, $1\le s\le d$. Two positions must contain the same letter exactly when they belong to the same part. A **test** $P$ is any set of such patterns. In particular, tests can't specify numerical constants or ask directly which of two letters is larger.

At word $x=(x_1,\ldots,x_d)$, try each letter $j$. Take any subsequence of up to $d-1$ earlier records and append the proposed record $(x,j)$. If some such list has a pattern in $P$, the letter qualifies. Write

$$
f_P(x)=\min\big(\{x_1\}\cup\{j:j\text{ qualifies}\}\big).
$$

Earlier records always use the answers of this very same test. Start afresh for each test. There is no choice of strategy.

For example, at width two take the pattern $(u,u,u),(v,w,u)$ with $u,v,w$ all different. Then an earlier record $(2,2,2)$ makes $2$ a candidate at $(5,7)$. A record $(2,2,1)$ would not do so.

For a finite set $S$, write $D(S)$ for its elements written in decreasing order. Below, $H^d\subseteq W$ requires all words on $H$, including words with repetitions.

### The simpler statement, A

For every $d$ there are $N,W$ and $H\subseteq[N]$ with $|H|=2d$ and $H^d\subseteq W$ such that **for every test** $P$, either

- every $d$-element subset $S$ of $H$ has $f_P(D(S))\ge\min S$, or
- those answers are all the same letter below $\min H$.

The choice of $W,H$ precedes the choice of $P$. At each $d$ there are only finitely many tests. So A is a single arithmetical $\Pi^0_2$ sentence, with a primitive recursive check of a proposed witness.

### A more local statement, B

For every $d$ there are $N,W$ and $H=\{h_0<\cdots<h_d\}$ with $H^d\subseteq W$ such that the following holds for every test. Put

$$
a_i=f_P(D(H\setminus\{h_i\})).
$$

For every $i<d$ require

$$
a_{i+1}<h_i\quad\Longrightarrow\quad a_i=a_{i+1}.
$$

The two words differ at just one position. Raise that letter from $h_i$ to $h_{i+1}$. If the old answer was below the old letter, it must stay the same.

## 2. Strength

Let $T$ be ZFC with a separate axiom asserting the existence of a $k$-subtle cardinal for each positive standard integer $k$. Let $T^+$ be ZFC with the single assertion $\forall k\ge1\;\exists\kappa\,(\kappa\text{ is }k\text{-subtle})$.

The proposed bounds for **each** of A and B are

$$
T^+\vdash P,\qquad \mathrm{ZFC}\vdash P\longrightarrow\mathrm{Con}(T).
$$

Consequently, if $T$ is consistent, it proves neither principle. Here “neither” concerns the two positive assertions. No claim about refutations follows from consistency alone.

The lower bound uses the argument from Lemma 5.3 onward in [F]. This requires checking where the lemma enters the subsequent proof. The upper bound uses the lexicographic case of Proposition B of [F]. Both reductions are given below. They leave open whether one can extract the stronger arithmetic reflection result suggested by the Laver-table comparison.

## 3. Two ways to locate the difficulty

### Erasing the answers makes the problem easy

Suppose patterns may inspect the current proposed answer, but must ignore the answer positions of previous records. Both principles then have an elementary spacing proof.

Use the full dictionary $[N]^d$. Set $L=d(d+1)+1$, take $H$ to be the first $2d$ positive multiples of $L$, and take $N=(2d+1)L$. For B one can keep just $d+1$ of these letters.

Fix a decreasing word on $H$. The evidence for a qualifying answer uses at most $d(d+1)$ positions. Refine a pattern into all possible total order types with equality for its visible letters. Whether the earlier words are distinct and in the necessary lexicographic order is determined by this refinement. Every consistent refinement with the correct order on the current word is realizable, since each gap and both ends have enough room.

Within a refinement the least possible answer is either a specified letter of the word or the $s$-th letter after the preceding specified letter, counting up from zero in the bottom gap. Here $s<L$. Minimize over refinements and include the default. The winning relative position is independent of the decreasing word. Below its minimum the answer is therefore a fixed constant. For the adjacent comparison in B, any winning position below the changed letter is determined entirely by the common smaller letters and an offset. This proves both assertions simultaneously for every allowed test.

### With feedback, no full dictionary works

For $d\ge4$, consider a test with the following two kinds of matches. Unspecified equalities are implemented by taking the union of all exact partitions consistent with the requirements. Earlier answers are ignored unless mentioned.

1. At $(g,b,\ldots,b)$ with $g\ne b$, accept $c$ when the earlier constant words $b^d,c^d$ occur in that order and $c\ne g$. Here $b^d$ denotes a constant word.
2. At a word with all entries distinct and a specified letter $a$ in position $s$ from the right, $s=1$ or $2$ (fix $s$ in advance), accept $b$ if the following three earlier words occur in order, with the last of them carrying answer $a$,
   $$
   b^d,\quad a^d,\quad (g,b,\ldots,b),\qquad g\ne a,\quad g\ne b.
   $$

On a full dictionary, the first kind of match at a word with $b<g$ gives answer $b+1$, including the case $b+1=g$ by default. In the second kind, the order of the records forces $b<a<g$. Thus a decreasing word with $a>1$ in that position has answer $a-1$. To see existence, use its second letter for $g$. When $a=1$ the default, the first letter, wins.

Use $s=2$ for B. For $i=1$, the two answers are $a_2=h_1-1$ and $a_1=h_2-1$. Thus the old answer is below $h_1$ and changes anyway. Use $s=1$ for A and compare two decreasing words with distinct minima, both above 1. For each variant the same test works for all alphabet sizes at that width. In particular the freedom to omit words outside the required box matters. The upper bound is a theorem about designing the dictionary, not just choosing well-spaced letters in a complete one.

## 4. Upper bound, including the simultaneous quantifier

Here is the input from [F]. For fixed positive $K,p$ and sufficiently large $n$, suppose every $A\subseteq[n]^K$ is assigned a function $U_A:A\to A$. Suppose adding a point $z$ either preserves all old outputs or makes some old output decrease lexicographically at a point lexicographically after $z$. Then there is an $A$ containing $F^K$ with $|F|=p$ such that on each order type of tuples in $F^K$ either all outputs are nonregressive, or they are all identical and regressive. “Regressive” means that the largest coordinate of the output is strictly below the smallest coordinate of the input. Order type includes all ties.

Indeed the lexicographic Proposition B of [F] first gives at most $K^K$ distinct regressive outputs on an arbitrarily large box. Color by the exact output when regressive and by a single dummy color otherwise. Apply ordinary finite Ramsey successively to the finitely many tuple order types. This gives the form just stated. The proof of Proposition B uses $T^+$.

### 4.1 Running every test on the same dictionary

For fixed $d$, the tests form a finite list, independent of $n$. Allocate a different tag to each test. We work in a sufficiently large but fixed tuple width $K$. All storage locations are just elements of $[n]^K$, ordered lexicographically.

Use the diagonal point $\delta_j=(j,\ldots,j)$ to represent the letter $j$. For every $b\le n$ use as alphabet

$$
I_b=\{j<b:\delta_j\in A\}.
$$

For each $x\in[b-1]^d$ and test $P$, use a location beginning with $(b,x_1,\ldots,x_d)$, then the tag for $P$ in binary using $x_1,b$ as the two digits. Pad to length $K$ with $b$. All tags have the same length. These locations are distinct, and for a fixed $b$ the groups occur in word order.

The dictionary $W_b$ contains exactly the words on $I_b$ whose locations for **all** tests are present in $A$. At a present location for $(b,x,P)$ whose word is on $I_b$, return $\delta_j$, with $j$ the answer found by running $P$ on the words of $W_b$ strictly before $x$ and then on $x$. Do this even if the group for $x$ is incomplete. If the word is not on $I_b$, return the location itself. Diagonals and unused locations also return themselves.

To check the insertion condition, take the first old location whose output changes. Adding a point can only enlarge the alphabet and the dictionary. A previously available word remains available. All old records used at that location are unchanged, since their locations are earlier. The old evidence for any accepted letter is still a subsequence, with the same equality pattern. The default remains available. Hence the first change is a strict decrease. A change from an unready location to a diagonal also decreases, since the diagonal begins with a letter smaller than $b$. Every possible cause precedes the changed location. In particular a missing tag of the *current* word is never needed to compute its answer. This is why the definition uses a possibly incomplete last group.

Apply the quoted result with $p=2d+1$. Set $b=\max F$ and $H=F\setminus\{b\}$. All of $H^d$ is in $W_b$. For fixed $P$, the locations of decreasing words on $H$ have one order type, and their smallest coordinate is the smallest letter of the word. Regressive regularity is exactly A, after renumbering the alphabet $I_b$ in order if necessary.

### 4.2 A stronger extraction for the adjacent comparison

For B we augment that same assignment before applying the theorem. This part explains how to force equality even when arbitrary common smaller letters are present.

For each test $P$ and $1\le q\le d$, take two increasing $q$-tuples $U<V$ in $I_b$, where the inequality means every letter of $U$ precedes every letter of $V$. Look for an increasing tuple $L$ of $d-q$ letters and a letter $j$, all in $I_b$ and strictly below $\min U$, satisfying

$$
D(L\cup U),D(L\cup V)\in W_b,\qquad
f_P(D(L\cup U))=j\ne f_P(D(L\cup V)).
$$

Here tuples stand for their sets of entries. We will record the lexicographically least such $(L,j)$ one coordinate at a time.

Allocate query locations beginning $(b,b)$, which puts them after all the word locations for $b$. After $(b,b)$ put $\min U$, a fixed-length binary code for $q$ using $\min U,b$, then $U,V$, then fixed-length codes for the test and coordinate using the same two digits. Use increasing codes for successive coordinates, and pad with $b$. Its minimum coordinate is $\min U$. Increase $K$ in advance to accommodate everything.

If $U,V$ are not on $I_b$, or an earlier coordinate location of this query is absent or returned itself, return the current location itself. Otherwise restrict to witnesses agreeing with the already returned prefix, and return the diagonal of the smallest possible next coordinate. If there is no such witness, return the location itself.

The first-change argument still works. At a first changed query, all previously complete word records and previously used coordinate outputs are unchanged. An old witness still works, including its inequality, because both of the old answers remain exactly the same. Thus an old diagonal answer can only decrease. Any change from the location itself goes to a smaller diagonal. All dependencies are earlier.

Take $F$ arbitrarily large from the quoted result, and again $b=\max F$. For $U<V$ from $F\setminus\{b\}$, provided a further $q$-block $Z>V$ is still available there, **no witness can exist**. In fact if there is one, the query for $(U,V)$ returns its coordinates as regressive diagonals. For each coordinate the query locations for $(U,V)$ and $(V,Z)$ have identical order type. Hence both queries return the identical witness $(L,j)$. This would make the answer on $D(L\cup V)$ both different from $j$ and equal to $j$.

Reserve the top $2d$ letters below $b$. On the rest, thin by ordinary finite Ramsey to $d+1$ letters $H$ so that on decreasing $d$-words the truth of “the answer is below the letter in position $s$” is constant for each test and position. There are finitely many bits to homogenize.

For adjacent omissions the two words have a common lower part $L$ of length $i$, and two upper parts of length $q=d-i$. If the old answer lies below its changed letter, both answers lie below their respective changed letters by the thinning. Compare each upper part separately to the same $q$-block from the reserve, with another $q$-block above it. The no-witness result forces each answer to equal the answer on the common comparison word. This proves B.

## 5. Lower bound for either principle

### 5.1 The particular finite result needed

Here is [F], Lemma 5.3, in the notation used below. Fix positive $r,p,t$ and a Boolean combination $Q$ of order comparisons and equalities. Seek a finite domain $C$ of $r$-tuples closed under reusing coordinates. That means that if $x\in C$ then every $r$-tuple of letters from $x$ belongs to $C$. Write $I$ for the letters occurring in $C$, and $M(x)=\max_i x_i$.

Compute $g$ by increasing maximum. At $x$ set $g(x)$ equal to the least $j\in I$ such that either $j=M(x)$ or there are $y_1,\ldots,y_t\in C$ with all $M(y_i)<M(x)$ and

$$
Q(x,j,y_1,\ldots,y_t,g(y_1),\ldots,g(y_t)).
$$

The goal is that $C$ contain $E^r$ for some $|E|=p$ and that $g$ be regressively regular there. For each order type of $x\in E^r$, either every answer is at least $\min x$, or every answer is the same value below $\min E$.

This is the bounded existential recursion of [F]. For $j<M(x)$ its bound on the witness tuples is exactly the one above. Values larger than $M(x)$ cannot affect the minimum.

### 5.2 Recovering the recursion using equality alone

Choose $d$ large, with its required bounds specified below. A witness dictionary for A or B supplies a single domain for every test that follows.

Represent an $r$-tuple $x$ by the word

$$
w_x=(M(x),x_1,\ldots,x_r,M(x),\ldots,M(x))
$$

of length $d\ge r+2$. Keep $x$ in $C$ exactly if **every** $w_z$ with $z$ made of letters from $x$ is present. This yields a closed domain containing $H^r$. A letter $j$ belongs to $I$ exactly when $j^d$ is present.

We specify one part of a test that acts on these padded words. It only needs to accept candidates $j<m=M(x)$. For each of the $t$ witnesses require earlier records for $w_{y_i}$ and for **all** $w_z$ built from the letters of $y_i$. Use the recorded answer at $w_{y_i}$ as the corresponding argument of $Q$. Require earlier diagonal records $c^d$ for every letter below $m$ used in the comparison, including the candidate $j$. In particular require all coordinates of the $y_i$ to be below $m$. Repeated demands for the same record are merged.

Here is why these are legal equality patterns. Enumerate the joint possible order types of the variables in the display, keeping those satisfying the comparisons and $Q$. For each, put the required earlier words in their resulting lexicographic order and specify their letters, the relevant answer slots, and the current record up to equality. Ignore irrelevant earlier answers by including every consistent completion of their equality patterns. All named values other than $m$ have their constant words in the selected subsequence. These constant words occur in numerical order. Moreover any earlier constant word distinct from $m^d$ must have its letter below $m$, since the current word begins with $m$. Thus on the intended inputs the observed equality pattern forces the guessed order. There is no order oracle in a test.

At most $t r^r$ previous padded words are needed for closure, and at most $r+1+tr+t$ previous constant words for the compared letters. Including the current record, it suffices that

$$
d\ge t r^r+r+tr+t+2.
$$

The padding introduces no new letters. On a kept input $x$, all its lower letters have constant words present. All required lower witness words occur earlier, by their leading maxima. By induction on $m$, the answers at kept witness words already equal $g(y_i)$, and these answers lie in $I$ and below $m$. Hence true witnesses give matches. Conversely the closure records ensure that all matched $y_i$ are in $C$, and the diagonal records validate the order comparisons and membership of $j$ in $I$. This proves that on $C$ the recorded answer is exactly $g(x)$. No assertion is needed about padded words outside $C$.

### 5.3 Reading the computation at a decreasing word

Add a second part to this same test, applicable only to words whose letters are all distinct. This part cannot apply to a padded word. Conversely the first part always requires a repetition in the current word, so it cannot apply to an all-distinct word.

Fix an order type of $r$-tuples with $s$ different letters. At an all-distinct word $z$, select $s$ positions other than the first. For a decreasing $z$, these determine an $x$ of the specified order type. Accept the answer already recorded at $w_x$ by matching that one earlier record with the current one. Its address is obtained just by repeating the selected positions as needed. Since $M(x)<z_1$, this really reads the value $g(x)$ whenever $x\in C$. Different choices of positions give different tests. They agree on all kept padded words, as the induction above uses only kept padded words and ignores other answers.

**Using A.** Take $d\ge p$, and let $E$ be the bottom $p$ letters of $H$. For each order type use the last $s$ positions of $z$ and fill the first $d-s$ positions with fixed larger letters from the top half of $H$. The minimum of $z$ equals $\min x$. A now gives the desired regressive regularity for that order type, with the same $C,E$ for all types.

**Using B.** First choose $q\ge p,r$ large enough for the following ordinary finite Ramsey thinning. On any $q$ letters one can find $p$ letters where the bit $g(x)<\min x$ is constant separately for every order type of $r$-tuples. This follows by successively coloring subsets of each size $s\le r$ with the finite vector of bits for all types of that size. Choose $d\ge q$ in addition to the earlier bounds. Let $J$ be the bottom $q$ letters of $H$.

For a fixed order type, start with any $x\in J^r$ satisfying $g(x)<\min x$. Raise one of its distinct letters from $h_i$ to $h_{i+1}$ where the latter is in $J$ and unused, retaining multiplicities. In the two decreasing words omitting $h_{i+1}$ and $h_i$, the old and new letters occur at the same position. All other letters of $x$ occur at common unchanged positions. The first position in both words is $h_d$ and is unused. So a single choice of observation positions reads the old and new values. Since the old answer is below $h_i$, B implies that these values agree. It stays below the minimum as letters are raised.

Every such $x$ can be moved up to the tuple of its type using the largest $s$ letters of $J$, by moving the largest letter first, then the second largest, and so on. Thus all regressive answers of the type coincide. Thin $J$ to $E$ using the bit coloring above. If the bit is true for that type on $E$, take a tuple using $\min E$ to see that the common answer is below $\min E$. This finishes the reduction to [F], Lemma 5.3.

### 5.4 What is imported

In [F], Lemma 5.3 is used to obtain Lemma 5.5, which allows extra coordinates to select least witnesses. The rest of §5.1 gives strong indiscernibles for the recursive definitions. Sections 5.2–5.8 turn these into structures with comprehension and least elements, then a model of set theory satisfying each of the specified large-cardinal axioms. The consistency conclusion is Theorem 5.91. The use here is to enter that proof at Lemma 5.3. I have checked the interface and the dependency through the next construction, not independently reconstructed all the later model theory.

The reduction above doesn't show that the least dictionary size dominates all computable functions proved total by $T$. That would take an additional argument for extracting actual bounded witnesses. It also leaves open how much of the family of tests can be eliminated. The family is independent of the set theory and finite at each width, but still very large.

## 6. Small checks

I checked the predecessor calculation on full alphabets of sizes $d+1$ through $8$ for widths $4,5$ and both observed positions. I also tested 1,000 single insertions in a small implementation of the upper construction with a fixed block, five potential letters, width two, three tests, and the auxiliary queries. Of those insertions 122 changed an old output. Every first change was a decrease after the inserted point. These checks exercise examples only.

## References

- [F] Harvey M. Friedman, [*Finite functions and the necessary use of large cardinals*](https://annals.math.princeton.edu/articles/13028), *Annals of Mathematics* 148 (1998), 803–893. [Full text](https://www.maths.tcd.ie/EMIS/journals/Annals/148_3/friedman.pdf). See pp. 808–809, §§3–4, pp. 836–842 and Theorem 5.91.
- For related greedy constructions, see Friedman's [*Finite trees and the necessary use of large cardinals*](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/FinTreNec98-1ia73bv.pdf), March 1998, especially §§A2 and D. The tree formulation is not needed for the two bounds here.

