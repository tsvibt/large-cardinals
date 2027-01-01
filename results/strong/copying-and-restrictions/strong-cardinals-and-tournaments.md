> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/strong-cardinals-and-tournaments.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped, the sentence stating the goal reworded. Not peer reviewed.

# Strong cardinals, two repeated moves, and tournaments

Research note · 26 December 2026 · [Strong-cardinal question in the agenda](../../program/questions-by-cardinal/README.md#strong)

**The target.** Let $T$ be ZFC together with the assertion that a strong cardinal exists. This note looks for a brief finite statement $F$ which, over PA, lies near $\mathrm{Con}(T)$ or near uniform $\Sigma^0_1$ reflection for $T$.

**Result so far.** I get an infinite characterization with two quite small operations. There is a local reason that comparing two repeated moves forces *all* mixed compositions. A tournament then separates two different tasks, combining any two points and realizing arbitrary sets of points. The former suffices for measurability. Adding the latter gives strongness. The direct finite versions are either provable in PA or impossible. The arithmetic target remains open.

These are proof drafts, with no claim of priority or independent verification. The accompanying program checks finite claims. It does not check any large-cardinal argument.

## 1. The question about two moves

A row on an ordinal $\eta$ is a map $f:\eta\to\eta$ with $f(x)\le x$. No monotonicity is required. Write $D_\eta$ for the set of rows. Think of a row as a list of backward pointers, with self-loops allowed and $0$ a stop.

For $\kappa<\lambda$ extend every old row $f$ in a specified family to a row $\widehat f$ on $\lambda$. Fix all extensions before testing. For any positive $x<\lambda$ and any two rows $f,g$, the list

$$
 0,\quad x,\quad \widehat f(x),\quad \widehat f^2(x),\quad
 \widehat g(x),\quad \widehat g^2(x)
 \tag{1}
$$

must have the same weak order, including ties, as the corresponding list at **one** positive $t<\kappa$ with the original rows. A square means two applications. Neither mixed composition is inspected.

Two distinguished rows $p,q$ list the results of matches. Each positive time $t$ is blank, with both entries zero, or records the win $p(t)\to q(t)$ between two distinct positive numbers strictly below $t$. Require each unordered pair of positive numbers to play exactly once. This is a **tournament** with a time assigned to each edge. Require this on both the original and extended lists.

Call such a list **rich** if, for every $\beta<\eta$ and every $A\subseteq(0,\beta)$, there is a $w>\beta$ below $\eta$ with

$$
 0<i<\beta\quad\Longrightarrow\quad (i\to w\ \longleftrightarrow\ i\in A).
 \tag{2}
$$

Thus a single new player can have any prescribed record against a bounded initial segment. This is much stronger than realizing every finite record.

### Proposed ZFC theorem

Fix an inaccessible $\kappa$. In each line ask for one rich original list $p,q$ on $\kappa$ that admits the indicated extensions to arbitrarily large cardinals $\lambda$ of uncountable cofinality. In the last line the extensions and $\lambda$ may depend on the family.

| Rows extended simultaneously | Requirement on extended tournament | Equivalent property of $\kappa$ |
|---|---|---|
| All of $D_\kappa$ | All pairs play | Measurable |
| All of $D_\kappa$ | All pairs play and (2) | Strong |
| Every family of size $\le\kappa$ containing $p,q$, one family at a time | All pairs play and (2) | Strongly unfoldable |

The first row keeps the original list rich on purpose. The difference between the first two rows is entirely in the extended list. The third row explains why closing a few generators under finitary operations, even with $\kappa$ parameters, deserves skepticism as a route to the full strength. This observation concerns this particular infinite extension argument.

**Map of the proof.** Section 2 recovers composition. Section 3 turns any two points into a common support and checks that the actual ordinals are present with no additional predecessors. Section 4 uses (2) twice, to rule out ill-foundedness and to recover the required rank. Section 5 gives all forward constructions. Sections 6–8 investigate deletions and finite questions. Section 9 compares prior work. Section 10 tests a way of generating the rows from their own orbits.

## 2. Why two squares force every mixed composition

Here take the full family $D_\kappa$. The argument works also with the rows in a transitive model as specified in §5. It uses no tournament.

**Lemma.** Condition (1) forces
$$
 \widehat{f\circ g}=\widehat f\circ\widehat g.
 \tag{3}
$$
Moreover, at one starting point the order of the results of *any finite list of words in the rows* occurs at some old starting point. Here a word is a composition, and the empty word is the identity.

### Extracting decisions

Put $I=(0,\kappa)$. For $A\subseteq I$ let $e_A(t)=t$ on $A$, zero elsewhere. The test shows $\widehat e_A(x)$ is zero or $x$. For $x>0$ put
$$
 U_x=\{A:\widehat e_A(x)=x\}.
$$
For old $x>0$ this is the principal ultrafilter at $x$.

For any row $r$, exactly one of $r(t)=0$, $0<r(t)<t$, $r(t)=t$ holds at a positive argument. Compare $r$ with the marker of each of these three sets. The set of the case seen at $x$ belongs to $U_x$, and the other two do not. Every partition of $I$ into three labeled pieces can be realized this way after assigning the middle case to a piece omitting $1$. Use the value $1$ on that piece. Empty pieces are allowed. Thus exactly one cell of each partition into at most three pieces is selected. In particular complements are decided, and comparing the partitions $A,B,I\setminus(A\cup B)$ and $A\cup B,I\setminus(A\cup B)$ gives finite additivity on disjoint sets. Hence $U_x$ is an ultrafilter.

### Agreement and order

Pointwise inequalities are preserved by (1). Suppose $f=g$ on $A\in U_x$. Bound both by rows $l,u$ that agree with them on $A$ and are respectively zero and the identity outside $A$. The two bounds have the same one of the three cases at $x$, by the preceding paragraph. But in the old list their only possible disagreement is the pair $(0,t)$ at $t>0$. The pair test forces $\widehat l(x)=\widehat u(x)$, so $\widehat f(x)=\widehat g(x)$.

If $f<g$ on $A\in U_x$, change the two rows off $A$ to zero and the identity. Their lifted values at $x$ are unchanged, and the modified pair is strictly ordered everywhere positive. This proves
$$
 \widehat f(x)\mathrel{\square}\widehat g(x)
 \quad\Longleftrightarrow\quad
 \{t\in I:f(t)\mathrel{\square}g(t)\}\in U_x
 \qquad(\square\in\{<,=,>\}).
 \tag{4}
$$
In particular a finite list of comparisons is realized jointly by intersecting finitely many members of $U_x$.

### The step that produces a mixed route

Comparing $h$ with the row $h^2$ already gives $\widehat{h^2}=\widehat h^2$. Fix $y=\widehat g(x)$. If $y=x$ or $y=0$, (4) gives (3) at $x$ by agreement on a large set. Assume $0<y<x$.

Every descending orbit of $g$ reaches a fixed point after finitely many steps. Color each point by the parity of that number of steps. Pick the color in $U_x$ and intersect it with $\{t:0<g(t)<t\}$. Call the resulting set $A$. Then $A\in U_x$ and $g[A]\cap A=\varnothing$.

Take $h=g$ on $A$ and zero elsewhere. Its square is identically zero. Since $\widehat h(x)=y$, we have $\widehat h(y)=0$. The support of $h$ is exactly $A$, so $A\notin U_y$. We have separated the two points using a set derived from the first move.

Now put $k=g$ on $A$ and $k=f$ elsewhere. Its first move at $x$ is $y$, its move at $y$ is $\widehat f(y)$, and $k^2=f\circ g$ on $A$. Consequently
$$
 \widehat{f\circ g}(x)=\widehat{k^2}(x)=\widehat k^2(x)
 =\widehat f(\widehat g(x)).
$$
The case $x=0$ is automatic. Induction on word length followed by (4) proves the lemma.

**What was used.** Each comparison inspected only two rows. The proof chose different pairs from a large common supply, including restrictions of a row to one parity class of its own orbit and a row switching from $g$ to $f$ there. Agreement between independently chosen extensions would not justify the last display. No pairing or arbitrary tuple coding is needed for this calculation.

## 3. From a tournament to ordinals in an ultrapower

This section uses only the fact that every pair plays. The ultrapower arguments are included to distinguish exactly what is obtained before using richness.

Say $b$ represents $a$ if $a,b$ are positive and $\widehat r(b)=a$ for some row $r$. Representation is reflexive and transitive by (3). Any two distinct points have a common representative, the time of their match, using $p,q$ in the appropriate order. By iteration the same holds for any finite set of points.

For $a=\widehat r(b)>0$, (3) applied to $e_A\circ r$, followed by (4), gives
$$
 A\in U_a\quad\Longleftrightarrow\quad\{t\in I:r(t)\in A\}\in U_b.
 \tag{5}
$$
In particular $r(t)>0$ almost everywhere for $U_b$. Two rows representing the same $a$ at $b$ agree almost everywhere there by (4).

Take the directed limit of the ultrapowers by $U_a$. Explicitly the maps from $a$ to $b$ send $[F]_{U_a}$ to $[F\circ r]_{U_b}$, assigning any default where $r=0$. Equations (4) and (5) make these maps independent of the chosen row. Łoś's theorem makes them elementary and (3) gives commutation. Equivalently one compares terms at any common representative. Denote the direct limit by $N$ and the constant map by $j$. It is elementary even before proving well-foundedness. This follows by moving the finitely many parameters of any formula to a common stage, and moving an additional witness to a further common stage in the existential step.

The class construction is set-like. Below a given term with representative $F$, move a proposed predecessor to a common stage with it. There the predecessor can be changed off a large set to range in $\bigcup\operatorname{ran}(F)\cup\{\varnothing\}$. There are set many choices of stage and such functions. One may use least-rank representatives for the equivalence classes. All systems of ultrafilters and transition rows here have set codes.

Let $s_a$ be the identity term at $a$ for $a>0$ and $s_0=j(0)$. Equation (4) at a common stage shows that $s_a<s_b$ in the sense of $N$ exactly when $a<b$. Also $s_a=j(a)$ for old $a$, and $s_a<j(\kappa)$ for every $a<\lambda$.

**No missing predecessors.** Suppose a term is below $s_a$. Bring both to a common stage $b$, with representatives $F$ and $r$ and $\widehat r(b)=a$. Replace $F(t)$ by zero wherever it is not an ordinal below $r(t)$. The result, completed by zero at zero, is a downward row $h$ representing the same term. Put $c=\widehat h(b)$. By (4), $c<a$. The term is $s_c$ by the transition map if $c>0$, and by agreement with zero otherwise. Thus the predecessors of $s_a$ are exactly the $s_c$ for $c<a$.

In particular $U_\kappa$ is nonprincipal, since concentration on an old point $a$ would give $s_\kappa=j(a)$. Every function from $I$ into $\gamma<\kappa$ is constant modulo $U_\kappa$ because its term lies below $j(\gamma)=s_\gamma$. This gives $\kappa$-completeness by the partition characterization. We already have measurability, with no global well-foundedness assumption.

## 4. What the tournament's extra patterns buy

Let $E$ be the tournament relation defined from $p,q$ by existence of a match time. Every actual match between $a,b$ lifts to a match between $s_a,s_b$ at the seed of its time, by (3)–(5) or directly by the transition maps. The opposite orientation cannot occur in $N$ by elementarity. Thus for positive $a,b$ below $\lambda$,
$$
 N\models j(E)(s_a,s_b)\quad\Longleftrightarrow\quad E^*(a,b),
$$
where $E^*$ is the extended tournament. This is the reason the list records orientations. Common supports alone would give no information about which sets the target contains.

For any $A\subseteq(0,\beta)$ with $\beta<\lambda$, choose $w$ by (2). Inside $N$ form the positive predecessors of $s_\beta$ that beat $s_w$. The previous paragraph and the no-missing-predecessors argument say its members are exactly $s_i$ for $i\in A$. Zero can be added separately. We have internal representatives of **every bounded subset of $\lambda$**, with precisely the right members.

**First use, well-foundedness.** Suppose there is an external descending membership chain of terms represented by $F_n$ at positive indices $a_n$, $n<\omega$. For clarity, if the $a_n$ come in an arbitrary order, encode the whole sequence by the set of ordinals
$$
 \{\omega\cdot a_n+n:n<\omega\}.
$$
It is bounded below $\lambda$ since $\lambda$ is a cardinal of uncountable cofinality. The internal representative decodes in $N$ to the sequence of the $s_{a_n}$. Indeed $j(\omega)=s_\omega$ has the actual natural numbers as predecessors. Ordinal arithmetic on these initial segments is correct by external induction, using the description of all predecessors at limits. In particular the displayed codes, and their decompositions into a multiple of $\omega$ and a finite remainder, are correct there.

Apply $j(\langle F_n:n<\omega\rangle)$ at those arguments inside $N$. Its $n$th answer is exactly the $n$th term of the descending chain. Every internal natural number is standard, so this is an internal descending sequence, contradicting Foundation. Set-likeness and Choice now give the transitive collapse $M$.

**Second use, rank coverage.** After collapse $s_a=a$ by induction. All bounded subsets of $\lambda$ belong to $M$. Given $\theta$ choose $\lambda$ as in the assertion above $|V_\theta|$ and $\theta$. Each $x\in V_\theta$ can be coded by a pointed well-founded extensional relation on an ordinal of cardinality below $\lambda$. For instance use a bijection from a cardinal $\mu<\lambda$ onto the transitive closure of $\{x\}$, and code $(i,k)$ by $\mu\cdot i+k$ for $i,k<\mu$. The relation is available in $M$, which computes the same collapse. Thus $V_\theta\subseteq M$, $j(\kappa)\ge\lambda>\theta$, and the critical point is $\kappa$. This gives strongness.

It would be insufficient here to know only that each $U_a$ is countably complete. A directed limit needs its own well-foundedness argument.

## 5. Upper bounds and small families

**One original list.** On an inaccessible $\kappa$ one can arrange the following bounds.

* For each infinite cardinal $\mu<\kappa$, every prescribed record on $(0,\beta)$ with $|\beta|=\mu$ has a witness below $(2^\mu)^+$. Include finite $\beta$ with the countable group. Group requests by the common value $\nu=2^\mu$ using $\mu=\aleph_0$ also for the finite requests. There are at most $\nu$ requests in a group. Give each its own player in $[\nu,\nu^+)$. Each such player exceeds the corresponding $\beta$, so the prescriptions are consistent. Orient the remaining pairs arbitrarily.
* Schedule finite pairs injectively at finite times larger than both entries. Group the other pairs by the cardinality $\mu$ of the larger entry. Schedule each group injectively in $[\mu,\mu^+)$, at times above both entries. Recursion of length at most $\mu^+$ works since fewer than $\mu^+$ times have been used at each step. Put blanks elsewhere.

These bounds, rather than a particular definable enumeration, are what the upper arguments transfer.

**Measurable.** Iterate a normal measure far enough to obtain $j:V\to M$ with $j(\kappa)>\lambda$ for a chosen large cardinal $\lambda$ of uncountable cofinality. Use the well-foundedness theorem for ordinary linear iterations of a countably complete measure. Define $\widehat f=j(f)\restriction\lambda$. Downwardness keeps all answers in range. Every old point is fixed and the finite diagram (1) reflects by elementarity. Since $\lambda$ is a cardinal in $M$, the time bounds ensure that every pair below $\lambda$ plays below $\lambda$. The iteration need not supply all external subsets of each initial segment.

**Strong.** Choose $\lambda$ arbitrarily large strong limit of uncountable cofinality, for example a suitable beth number at a limit of cofinality $\omega_1$. Take $j$ strong past $\lambda+\omega$. The same restriction works. All requested subsets and the relevant bounded power sets are now in $M$. For $\mu<\lambda$ the bounds $(2^\mu)^+$ computed there are below $\lambda$. Consequently (2) holds for every external bounded request. A single strong cardinal works for all heights.

**Strongly unfoldable.** For the forward direction put the specified family of at most $\kappa$ rows, including all its individual members, and the original list into a transitive $\kappa$-model closed under sequences of length below $\kappa$. Obtain it by taking and collapsing a suitable elementary substructure of a large regular $H_\chi$, including $\kappa+1$ and the required transitive closures. The construction uses $\kappa^{<\kappa}=\kappa$. Take $\chi$ large enough for the two bounds above to hold. A strong unfoldability embedding of this model reaching past $\lambda+\omega$ works by the same proof. Only this family needs to extend together.

Conversely, given a model $B$ from [Lücke, Definition 1.1](https://arxiv.org/pdf/2107.12722), first take such a larger transitive model $H$ of size $\kappa$ containing $B$, $V_\kappa$ and the list as elements, with $B\subseteq H$. Use a hull with Choice, Collection and the usual power-set-free set theory. Apply the small-family hypothesis to $D_\kappa\cap H$. The ultrafilters in §2 are now on $\mathcal P(I)\cap H$. All finite modifications, parity classes and rows used there belong to $H$. In §§3–4 take the ultrapowers of $H$ using functions in $H$. The Łoś witnesses are available by Collection and Choice, and $\langle F_n:n<\omega\rangle\in H$ by closure. The external pattern requirement still covers every bounded subset, even those absent from $H$. The argument gives $j:H\to M$ with $V_\theta\subseteq M$ for an arbitrarily large chosen $\theta$ and $j(\kappa)>\theta$. Closure and inaccessibility imply $V_\kappa\subseteq B$. By elementarity $j(B)$ contains every member of $M$ of rank below $j(\kappa)$. Restricting $j$ to $B$ gives the required embedding into $j(B)$. This also handles $B$ without Choice.

These three comparisons use ZFC as metatheory. They do not assert that PA proves any equivalence for finite approximations.

## 6. What happens when a rule is removed?

Here are two controls with no large-cardinal cost beyond assuming the original inaccessible $\kappa$. In each, the target list can still be rich at arbitrarily large strong limit cardinals of uncountable cofinality.

**Independent copies.** For a single downward row the pattern of its first two moves is very restricted. For a schedule pointer it is a blank, a strict positive move followed by zero, or two strict positive moves. Arrange all three for each pointer in the original list. For instance make times 1 and 2 blank, then record $(1,2),(3,1),(2,3)$ at times 3, 4, 5. Complete the list as in §5 using fresh times and players. A rich continuation of this list exists directly. For all requests beyond the old cut choose fresh players beyond the cut and their bounds, and schedule new matches at unused later times above both endpoints. There are at most $\lambda$ requests and pairs, so recursion of length $\lambda$ suffices. For all other rows on new points copy the zero or self-loop behavior at 1. This passes independent tests.

**One step with shared copies.** Omit the two squares in (1). Start instead with $(1,2)$ at time 3 and $(3,1)$ at time 4, with 1 and 2 blank. At each new time choose a small old time $t$ and a strictly increasing map $b:[0,t]\to[0,x]$ fixing zero with $b(t)=x$. Give *every* row the value $b(f(t))$ at $x$. This passes all one-step comparisons. To get the desired list choose $t=1$ at blanks. When the lower endpoint wins use $t=3$ and send 1 and 2 to the endpoints in increasing order. Otherwise use $t=4$ and send 1 and 3 to the endpoints in increasing order. The larger endpoint is at least $\kappa$ since all old pairs already played. If the two new endpoints are consecutive, the last prescription may lack an intermediate point. The following small adjustment handles this case.

For a completely explicit construction, orient consecutive **new** pairs with the lower endpoint winning and require the same for the pair straddling the cut if there is one. In choosing a player to meet a bounded request always leave a gap of at least two above its bound. No forced orientation interferes with (2). Then every edge with the higher endpoint winning has room for the image of 2, as required. No relation connects the independently chosen maps $b$ at successive times. The squares in (1) force that relation.

## 7. Finite experiments

### A standalone puzzle

Write a list at positions $1,\ldots,N$. A position $t$ is blank or lists two distinct positive numbers less than $t$, winner first. No unordered pair may be listed twice. Write the two entries as $p(t),q(t)$, with $(0,0)$ at blanks and at 0.

Choose a cut $1\le n<N$. For each subset $A$ of $[n]=\{1,\ldots,n\}$ require a **blank** position $w>n$ with a recorded match against every $i\le n$, where $i$ wins exactly when $i\in A$. The matches themselves occur after $w$. Every position after the cut must have a copy at some positive position at or before the cut. Which numbers must appear in the same order, including ties, is specified below.

The blank condition is a deliberate choice for a clean finite extremal problem. It gives every witness the same behavior when followed backwards. The infinite upper constructions can also reserve blank witnesses by reserving disjoint sets of times for matches and players. The finite list is a partial tournament. Requiring all $N$ positions to play each other would be impossible because the last position cannot yet have played.

**How small can $n$ be?** For each line the assertion that a passing list exists is a finite search with a primitive recursive check. The witnesses below even give an explicit bound $N=n+(n+1)2^n$.

| Information copied at $x$ (always include $0,x$) | Minimum $n$ |
|---|---:|
| $p(x),q(x)$ together | 4 |
| $p(x),p^2(x)$ and $q(x),q^2(x)$ with separate copies | 5 |
| $p(x),p^2(x),q(x),q^2(x)$ with one copy | 8 |
| All paths of length at most 2, including both mixed paths, together | 10 |

For each construction append one blank for each bit string, followed by the $n$ edges with that player in order. All new nonblank positions therefore point to one old position and a larger blank. It suffices to check these two types of extension, blanks and single edges. Conversely both orientations must occur for each old position in the matches against later blanks.

Write $B$ for a blank. The first three optimal prefixes are

1. $B,B,(1,2),(3,1)$.
2. $B,B,(1,2),(3,1),(2,3)$.
3. $B,B,(1,2),B,(4,1),B,(3,4),(6,3)$.

For example in list 3 the old nonblank positions are 3, 5, 7, 8. Suppose the new player is 9, and a match records $(9,5)$ at time 14. The observation is $(0,14,9,0,5,1)$, copied at time 8 by $(0,8,6,0,3,2)$. Their weak orders agree. The other three match types are supplied by positions 3, 5 and 7.

**Lower bounds.** Times 1 and 2 must be blank, and both orientations must occur. For separate copies each of the two pointers must sometimes lead to an active position, meaning a nonblank one. With only four positions this would require both pointers at 4 to go to 3. For a shared copy both orders of a blank versus a blank are needed, as are both orders of an active smaller endpoint versus a blank larger one. The second step on each pointer detects whether its endpoint is blank. Hence at least three blanks and four active entries are necessary. With seven positions there could be only three blanks. All four active entries would have to serve the four types above, so each has a blank larger endpoint. Before the third blank at most one active entry can then occur, the match between the first two blanks. This leaves only one active-smaller/blank-larger pair, which cannot be recorded in both directions. Eight is necessary.

### Following all paths

Allow every word of length at most $d$ in $p,q$, including the empty word, and copy the order and ties of all results together with zero. Write $n_d$ for the minimum old length. I get $n_1=4$, $n_2=10$ and, for $d\ge2$,

$$
 2^{d+1}+2d-3\ \le\ n_d\ \le\ 2^{d+1}+2d-2.
$$

This is enough for a PA upper proof uniformly in $d$. The one-position gap for general $d$ has little bearing on the main question.

**Reading a string.** From an active position go to the smaller endpoint. Write 0 if it won and 1 if it lost. Repeat until reaching a blank or reading $d$ bits. At each step of the constructions below the larger endpoint is a blank, above everything reachable from the smaller one. Thus the resulting string determines the full weak order of all paths of length at most $d$. Every offshoot is a single blank followed by zeros. Attaching a new larger blank prepends one bit and drops any bit beyond the depth limit.

For $d=2$ use the ten positions

$$
 B,B,(1,2),B,(4,1),(4,3),B,(3,7),(5,7),(7,6).
$$

The active strings in time order are $0,1,10,00,01,11$. Position 6 can do double duty. It supplies $10$ and, when reached with one step left, looks like the single bit $1$. This saves one position compared with adding two fresh blanks at each layer.

**General lower bound.** For $1\le r<d$ require each string of length $r$ to end in a blank, with a blank as the larger endpoint at every step. For length $d$ require only the bits and blanks at the first $d-1$ larger endpoints. These conditions are visible to depth $d$ and distinguish all the strings. They are forced by induction. Both one-bit strings come from matching an old blank with later blanks in both orientations and copying back. Given an old occurrence of a shorter string, match it with later blanks in both orientations and copy the new roots. Every required fact about the longer strings is visible within the budget. This gives at least $\sum_{r=1}^d 2^r=2^{d+1}-2$ distinct active positions.

Designate the first occurrence of each required string. For $1\le r<d$ let $M_r$ be the latest designated time among length-$r$ strings. At least three blanks occur before $M_1$, since two different matches between blanks are needed. For each $1\le r\le d-2$, consider the string whose first occurrence is $M_r$. Its two one-bit extensions on the left have designated times no later than $M_{r+1}$. In both cases the smaller endpoint represents that very string, including its terminal blank. Hence it is at least $M_r$. The larger endpoint is a blank strictly between $M_r$ and $M_{r+1}$. If the two larger endpoints are distinct we have two extra positions there. If they coincide, the smaller endpoints must differ, since a pair cannot play twice. At least one smaller endpoint is then a nondesignated repetition in the same open interval. Again this gives two extra positions. The intervals are disjoint. Including the first three blanks gives $3+2(d-2)=2d-1$ positions beyond the designated ones.

At $d=2$ equality in this lower bound would mean exactly six active entries and three blanks. Every active entry would have a blank larger endpoint. The same argument as in the shared case above leaves at most one possible pair with active smaller endpoint and blank larger endpoint. That already fails the shared test. Thus $n_2=10$.

**General construction.** Begin with a single positive blank. Up to length $d-2$ build one position for each string of the given length. At each layer introduce two fresh blanks. For each previous position attach the first blank with bit 0 and the second with bit 1. Attaching means appending an active entry whose smaller endpoint is that position, with the indicated orientation against the new blank.

It remains to produce lengths $d-1$ and $d$ with just three additional blanks. Index the last completed layer by strings $s$ of length $d-2$, including the empty string when $d=2$.

1. Introduce a blank. For each $s$ attach it with the last bit of $s$, taking 0 for the empty string. Call this new position $a_s$. The length-$(d-2)$ prefixes of the strings of the $a_s$ run through all $s$ once, by cyclic rotation.
2. Introduce a second blank. Attach it to each original $s$ with the opposite bit, giving $b_s$. Also attach it to the unique $a$ with prefix $s$, using the first bit of $b_s$. Call this last result $c_s$. Its first $d-1$ bits agree with $b_s$. Every $a$ has now supplied one of the two length-$d$ strings extending it on the left.
3. Introduce the last blank. Attach it to each $a$ with the other bit. Attach it to $b_s$ with 0 and to $c_s$ with 1. These last two supply both length-$d$ strings extending $b_s$.

Each pair is used at most once. This gives exactly $2^{d+1}-2$ active positions and $1+2(d-2)+3=2d$ blanks. Append the later players and matches as before. All operations are bounded finite recursions and the proof uses ordinary induction.

**Checks.** The accompanying Python program enumerates all shorter prefixes for the minima 4, 5 and 8, rejecting 5, 22 and 73,747 lists respectively. It constructs and checks the entire extended lists at depths 1 and 2, of lengths 84 and 11,274. At depths 3 through 8 it checks both orientations of every possible old-to-new edge against a fresh blank, which suffices for the constructed suffix. It also enumerates every one-point lift under (1) of the full families of 2, 6, 24 and 120 rows on $[0,n]$ for $1\le n\le4$, checking (3). The counts of lifts are 1, 2, 3 and 4.

## 8. Why the obvious ways of adding rows fail

**Every row, even on a partial tournament.** For finite $I=[n]$ the decision $U_x$ in §2 has a unique point $a(x)\in I$. For a fixed new $x$ the order of *all* rows is copied at $a(x)$ by (4). Thus there is an increasing injection
$$
 b_x:[0,a(x)]\longrightarrow [0,x],\qquad
 \widehat f(x)=b_x(f(a(x))).
$$
All values in the domain are attained by rows, and zero and the top are sent to zero and $x$. If $y=b_x(i)>0$, (3) implies $\widehat f(y)=b_x(f(i))$ for every $f$ by taking a row that reaches $i$ at $a(x)$. Applying this to the markers gives $a(y)=i$. Therefore a match at $x$ cannot have $n$ as an endpoint. Its endpoint indices at $a(x)$ are strictly below $a(x)\le n$, whereas $a(n)=n$. Even one required match against the last old player is impossible. Already adjoining the single marker $e_{\{n\}}$ and asking to copy its value on both endpoints as part of a common diagram would expose this obstruction.

**Any bounded catalog of observations.** More generally, fix $k$ and any way of assigning each position one of at most $C(k)$ types. For example record all joint order patterns of a fixed finite family of walks. Suppose a copy only has to match the type at one old position and the types are fixed across candidate cuts. Build an initial list and then $C(k)+1$ successive extensions, each realizing all records on the entire preceding prefix. If desired, also schedule every still missing pair *within* that prefix. Each pair is scheduled only once. Giving a new vertex a fresh match time for each old opponent guarantees the records.

In the final list, some two successive prefixes have exactly the same types, since at most $C(k)$ strict increases are possible. Take their boundary as the cut and stop at the second prefix. For types computed from the past this is an actual witness. For types computed from the final list one must also require that truncation leaves the types unchanged, or use a formulation permitting an ambient list beyond the tested prefix. If $C$ is primitive recursive and the types are elementary to compute, the past-dependent version has a uniform PA proof by finite iteration. The observation also handles a bounded number of starting positions tested together by counting tuple types when both the demands and copies range over tuples in the respective prefixes.

**All depths at once.** With only $p,q$, requiring every finite depth for one finite cut also fails. Choose an old position of maximum length of a strict path to a positive blank. An edge from that position to a new blank has a strictly longer such path, visible at sufficient depth. Thus merely postponing the fixed depth until the end changes the finite question from easy to impossible.

## 9. Prior work and alternatives

The literature search covered finite incompleteness and independence under “strong cardinal,” product reflection, bounded projections, extensions of transformation monoids, tournaments, regressive functions, and gluing of ultrafilters. I found no satisfactory published finite equivalence to $C(T)$ or $R(T)$ in that search. This is a search result, not a priority claim. The following distinctions matter.

* [Bagaria and Lücke, *Patterns of Structural Reflection*, Definition 1.21 and Theorems 1.22, 1.28, 1.30](https://arxiv.org/pdf/2210.07120). For each $\Sigma_2$-definable class $\mathcal C$ of structures with parameters in $V_\kappa$, require a nonempty $\mathcal C\cap V_\kappa$ and a homomorphism from its product into each member of $\mathcal C$. In ZFC this characterizes strong cardinals or limits of strong cardinals, reporting earlier work of Bagaria and Wilson. Restrict the source to any substructure of size at most $\kappa$ and the answer is strongly unfoldable cardinals or limits of strong cardinals. Localizing the full product principle to all sets of structures inside $V_\delta$ gives Woodinness. These are infinite equivalences. The local versus simultaneous distinction motivates the third line of §1.
* [Wilson, *The large cardinal strength of Weak Vopěnka's Principle*, Definition 2.2 and Lemmas 2.5–2.6](https://arxiv.org/pdf/1907.00284). On relations of finite arities over a transitive set, use Boolean operations, pullbacks along coordinate maps, the operation replacing the last entry by an existential search through its elements, and a predicate for well-foundedness. Elementary embeddings give such homomorphisms and each such homomorphism is derived from an elementary embedding. Here the order on the rows gives ordinal predecessors, and tournament records give sets of those ordinals. The proof of well-foundedness is separate.
* [Forti, *A simple algebraic characterization of nonstandard extensions*, Theorems 2.1 and 3.3](https://arxiv.org/pdf/1101.0548). This is the closest algebraic precedent. For all unary functions, composition and a test of equality together with common representability give a limit ultrapower and extension of multivariable operations. The calculation in §2 derives composition and the comparison tests from the two repeated paths on downward maps. The need for directedness and the ultrapower method have clear precedents.
* [Friedman, FOM 406, Proposition 3.1 and Theorem 3.2](https://www.fomarchive.ugent.be/2010-March/014488.html). A finite relation is used to demand a tower of sets of tuples with specified sections acting as partial self-embeddings. The announcement places this between consistency of a Ramsey and consistency of a measurable over SEFA, with a proof claimed from a measurable. I did not verify a full proof. Neither bound identifies one strong cardinal.
* [Hayut and Poveda, *The Gluing Property*, §§6–7](https://arxiv.org/pdf/2212.03333) and [their subsequent work on Rudin–Keisler directedness](https://arxiv.org/pdf/2601.10614). Gluing a countable sequence of $\kappa$-complete ultrafilters on $\kappa$ into one extender has the consistency strength of a measurable with $o(\kappa)=\omega_1$. The authors discuss Gitik's inner-model lower bound for gluing at all cardinal lengths. This is a separate potential route. It warns against attributing strongness to common representation without a mechanism recovering arbitrary sets.
* For the small-model convention see [Lücke, Definition 1.1](https://arxiv.org/pdf/2107.12722). For iteration see [Gitman, “Iterated ultrapowers,” p. 6](https://victoriagitman.github.io/files/babymeasurableTalk.pdf). In the project compare [extender selectors §§2–6](../extender-selectors/extender-selectors.md), [the finite-hit obstruction §3](../three-points/three-points-and-directed-families.md) and [the warning about building model fragments into the puzzle](../../../method/criteria.md).

## 10. Can the orbit itself generate the rows?

The composition proof suggests a specific operation. On the finite match list start with $p,q$ and the zero row. Write $c_g(t)$ for the parity of the number of steps to zero under $g$. Every generated row moves strictly down on positive inputs. For $b=0,1$ allow
$$
 S_b(g,f)(t)=
 \begin{cases}
 g(t)& c_g(t)=b,\\
 f(t)& c_g(t)\ne b.
 \end{cases}
$$
At every point the only possible outputs are still $0,p(t),q(t)$. What grows is the information available for choosing among them.

**Negative result.** On every finite list with the witness requirement of §7, some term in these two switches vanishes throughout the old prefix and is positive somewhere later. Thus even preserving whether each individual generated row ever gives a positive answer is impossible. This uses no closure under composition. In fact one later blank that loses to every old player suffices.

**Proof.** Write $Z$ for the zero row. If $m^2=Z$, then $S_1(m,f)$ equals $f$ on the positive support of $m$ and vanishes elsewhere. Write this operation as $R(m,f)$. On that support $m$ takes two steps to zero, and off it every positive argument takes one. The rows $S_b(g,Z)$ have square zero, since a positive move reverses the parity of the remaining number of steps.

Let $G$ be the active positions where $c_q=0$. Split $G$ into $C_0,C_1$ according to $c_p$. We can produce the row $P_b$ equal to $p$ on $C_b$ and zero elsewhere.
$$
 P_b=R\big(S_0(q,Z), S_b(p,Z)\big).
$$
Here and below the zero input always gives zero. These rows have square zero. Let $L(t)$ be the number of consecutive positions in $G$ at the start of the $p$-orbit of $t$. Thus $L(t)=0$ off $G$ and $L(t)=1+L(p(t))$ on $G$.

We can generate $M_{b,r}$ equal to $p$ on $\{t\in C_b:L(t)>r\}$ and zero elsewhere. Start with $M_{b,0}=P_b$. Given both rows at level $r$, form
$$
 k=S_0\big(P_b,R(M_{1-b,r},q)\big),\qquad
 M_{b,r+1}=R\big(P_b,S_1(k,Z)\big).
$$
Indeed $k$ follows $p$ on $C_b$, follows $q$ on the marked part of $C_{1-b}$, and vanishes elsewhere. From $t\in C_b$ the first move reaches $y=p(t)>0$, outside $C_b$ by parity. If $y$ is unmarked, the orbit takes two steps to zero. If $y$ is marked, it moves to $q(y)>0$, which lies outside $G$ by $q$-parity, and takes three steps to zero. The odd test therefore detects exactly the required marked successor. The output is again a restriction of $P_b$, with square zero.

Take $h$ to be the maximum old $L$, attained at $i$. A later blank $w$ loses to $i$ at some new position $x$ with $(p(x),q(x))=(i,w)$. The $q$-orbit takes two steps there, so $x\in G$ and $L(x)=h+1$. Then $M_{c_p(x),h}$ separates the two prefixes. The recursion has term depth at most $2+4h$. The accompanying program verifies the row identities on the examples of depths 1–8 with just the all-losses witness appended.

### Decision for the next investigation

I would stop increasing the depth of this finite copy test. Its obstruction uses only one player who loses to every old player, while strongness in §4 requires *all* subsets. That is evidence that copying each newly created match time is the wrong place to demand agreement.

A more discriminating question is to require a copy for the **record of one player across many opponents**, with the opponents selected from earlier records, instead of copying the time of each individual match. Before attempting any consistency argument, test whether one uniform all-losses player still gives an obstruction, and whether bounding the number of inspected opponents makes the entire observation a fixed finite type as in §8. Only a version that needs genuinely different records and passes both checks looks worthwhile. The alternative line using ultrafilter gluing in §9 remains open independently.

**Arithmetic status.** No finite reversal for $T$ is claimed. The positive finite assertions here have proofs by finite induction formalizable in PA. The unrestricted variants fail. The proposed ZFC equivalences isolate a candidate relationship to preserve when searching for a different finite statement.

