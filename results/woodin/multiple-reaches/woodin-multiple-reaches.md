> **Provenance.** Imported 2026-12-31. Source: branch cardinals/woodin-multiple-reaches, commit ec225533b749, path jobs/2026-12-26-woodin-multiple-reaches/woodin-multiple-reaches.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Multiple reaches can be simulated in ZFC

26 December 2026 · Research note · [Previous definition, §§1 and 7](earlier/woodin-row-copies.md)

**Theorem.** $\mathsf{ZFC}\vdash W_{\mathrm{reach}}$. The construction even allows the keeper to retain every filled entry at every earlier address. The part generated from the requested initial segment still lies below the new head. Entries outside that part may lie above the head.

The old simulation failed because every earlier shift fixed every later start. The repair is to give a moved letter $x$ a new label $P(u,t,x)$ recording the shift address $u$, its reach $t$ and the original letter $x$. A longer shift can now move a later start. A finite change of labels strips off the outer $P$ on the image and sends the intervening old letters below the starting point. The important check is that this same change of labels preserves all earlier actions, including ones whose reach changes.

Sections 1–6 prove the theorem. Section 7 gives the further arithmetic bounds

$$
\mathsf{PA}\vdash D_5\ \longrightarrow\ W_{\mathrm{reach}}\ \longrightarrow\ D_3 ,
$$

where $D_d$ bounds linearly controlled descents of finite trees with a single $d$-ary constructor. These bounds leave the exact arithmetic strength open. The proofs are in mathematical prose. The accompanying program checks finite instances.

## 1. The game being proved

The alphabet is a finite linear order with least letter $0$. Addresses are triples ordered lexicographically. A registered address $u$ has a start $c_u>\max u$. At this address there are registered reaches $t\ge c_u$, each with a partially filled strictly increasing map $J_{u,t}$. It fixes inputs below $c_u$ and has a filled head $h_{u,t}=J_{u,t}(c_u)>t$. The other rules, whenever the entries are filled, are

$$
\begin{aligned}
s<t &\ \Longrightarrow\ h_{u,s}<h_{u,t},\qquad J_{u,s}(h_{u,t})=h_{u,t},\\
v<u,\ s<c_u &\ \Longrightarrow\ J_{v,s}(c_u)=c_u .
\end{aligned}
\tag{1}
$$

Start with $0$ alone. Each round has $n\ge1$ fills followed by a copy.

* **Fill.** Register every triple on the current alphabet, its shortest reach $c_u$, and all current letters $t\ge c_u$ as reaches. Fill every registered shift on current letters and its own start. Keep previous data. Insert only the letters required as starts and values, which become inputs at the next fill.
* **Copy.** The player chooses any registered $(u,t)$. The keeper completes $e=J_{u,t}$ on the current alphabet $X$, adding just its required outputs. The next alphabet is $X\cup e[X]$. The temporary completion is used to specify $e$. Make the following two prescriptions from the pre-completion table and keep their union. They must agree and obey the laws.
  * Begin with the letters $\le t$ and close under earlier addresses $v<u$. If the address coordinates are present, include the start. For each registered reach there that is present, include the values on present filled inputs. Require the resulting set $D$ below $e(c_u)$. Keep these earlier rows, reaches and entries on $D$ unchanged.
  * Copy the entire table along $e$, including all addresses, starts, reaches, inputs and outputs.
* **Continuation.** The first copy continues. A later copy continues precisely if the chosen start is below the previous head. The bound for the next round is the current head $e(c_u)$. The last copy must be legal even if it ends the game.

For each $n$, $W_{\mathrm{reach}}$ requires a finite winning tree with a response to every player choice. The strategy below is implemented by assigning well-ordered labels to the finite alphabet. Changing these labels by a strictly increasing map leaves the finite order and every incidence between its positions unchanged.

## 2. Labels and their order

Use $0$ and three kinds of terms. Each nonzero term has a root address $v$, a triple of terms. The keys and the actual arguments are as follows.

| Term | Key | Arguments |
|---|---|---|
| $M(v,i)$, $i\in\mathbb N$ | $(v,0,i)$ | the three coordinates of $v$ |
| $C(v)$ | $(v,1)$ | the three coordinates of $v$ |
| $P(v,r,y)$ | $(v,2,r,y)$ | the three coordinates of $v$, then $r,y$ |

The marks $i$ are auxiliary labels in the proof. They have no role in the game. Keys compare lexicographically, address first. A term is above all its arguments. For terms $x,y$ with the key of $x$ earlier than the key of $y$, require

$$
x<y\quad\Longleftrightarrow\quad
\text{all arguments of }x\text{ are below }y.
\tag{2}
$$

If an argument of $x$ is at least $y$, then $x>y$. This computes comparisons by recursion on combined term size. Equal keys give the same term.

Here is a ZFC justification of the well-order, before restricting the allowed terms. Use countable ordinals as all argument slots in keys, keeping $i$ natural. Recurse on this well-ordered set of keys. Assign to a key $a$ the least countable ordinal $B(a)$ above its arguments such that

$$
b<a,\quad\text{all arguments of } b < B(a)
\quad\Longrightarrow\quad B(b)<B(a).
$$

To see existence, start strictly above the arguments and repeatedly take a strictly larger countable upper bound on the values already assigned at earlier keys whose arguments lie below the current bound. There are only countably many such keys. The supremum after $\omega$ steps works by finite arity. Earlier keys have smaller values exactly in the case of (2), and larger values otherwise. Thus distinct keys have distinct values. Evaluating terms recursively with these ordinal values gives the claimed well-order with $0$ first.

### Which terms may be formed

Take $c_u=C(u)$. Always allow $M$ and $C$ on allowed arguments. Only allow $P(u,t,x)$ on allowed arguments when $t\ge c_u$ and $x$ satisfies all of

$$
\begin{gathered}
x>0,\qquad \operatorname{root}(x)\ge u,\qquad c_u\le x,\\
x\le t \quad\text{or}\quad x=P(u,r,y)\text{ with }r\le t .
\end{gathered}
\tag{3}
$$

Call such an $x$ active for $(u,t)$. The test can be performed on the raw terms using (2). The final alternative permits repeated application at the same reach. Without it the shift would run into its own outputs.

## 3. A block of terms at one address

Fix $u,t$ with $c=C(u)\le t$. In this section look only at the set $A$ of positive allowed terms with root address at least $u$. In particular $t$ itself may be outside $A$. Let

$$
h=P(u,t,c).
$$

Partition $A$ into the following four pieces.

| Piece | Members |
|---|---|
| $F$ | terms below $c$ |
| $L$ | active terms other than those of the form $P(u,t,x)$ |
| $I$ | all allowed terms $P(u,t,x)$ |
| $R$ | the rest |

**Block lemma.** The pieces occur in the displayed order. The first member of $L$ is $c$ and the first member of $I$ is $h$. The map $x\mapsto P(u,t,x)$ is an increasing bijection $L\cup I\to I$.

Indeed, every element of $I$ is active by (3), and its final argument is active by formation. For two different last arguments in increasing order the keys increase and the later term dominates every argument of the earlier term. This proves the bijection, its order assertion and the minimum assertion for $I$.

Every member of $L$ is below $h$. For root $>u$ this follows from $x\le t<h$. At root $u$ the start is below $h$ and the only other possibility is $P(u,r,y)$ with $r<t$. Its argument $y$ belongs to $L$ by (3) at reach $r$ and is below $h$ by induction on term size. Apply (2).

Finally any $z\in R$ either has root $>u$ and $z>t$, or has the form $P(u,r,y)$ with $r>t$. In both cases $z>t$. For fixed $z$ prove $x<z$ for all $x\in L\cup I$ by induction on the size of $x$. Terms with root $>u$ in that union are at most $t$. At root $u$ the key of $x$ is earlier than the key of $z$, and any final argument of a $P$ in the union belongs to the union and is below $z$ by induction. All remaining arguments are at most $t$. This proves the lemma.

**Space below the start.** Finite sets in $F$ can always be overtaken by fresh marks $M(u,i)<c$. For a term of $F$ rooted strictly later than $u$, some coordinate of $u$ must be at least that term by (2) applied to $C(u)$. Every $M(u,i)$ is above that coordinate. Terms of $F$ rooted at $u$ are just the marks there.

## 4. The shifts and their finite inverses

Here is the common extension rule for two different transformations. Start with a strictly increasing map on all or a finite part of $A$, taking values in $A$ and fixing $F$ wherever defined. Fix $0$. At roots $v<u$ extend it by acting on each argument, keeping the constructor and any natural mark. For example,

$$
T(P(v,r,y))=P(Tv,Tr,Ty).
\tag{4}
$$

Tuples transform coordinatewise. In the finite case use a support closed under subterms, containing the coordinates of $u$, and containing $C(v)$ for every root $v$ used. We can enlarge to such a support by finitely many additions. The map on $A$ is specified on its intersection with this support.

**Extension lemma.** This rule is strictly increasing, fixes all terms below $c$, and gives allowed terms as values. A root $v<u$ is sent to $Tv<u$.

First allow raw terms in the output. Terms below $c$ are fixed by induction on size, so the shared prefix and first differing coordinate of any $v<u$ are fixed. Consequently $Tv<u$. For strict increase compare $x<y$ by induction on combined size. Zero and the case of two members of $A$ are immediate. Otherwise the earlier of the two keys is rooted below $u$. The relative key order is preserved by induction on the compared arguments when both roots are below $u$, and by the separation at $u$ when just one is. If the key of $x$ is earlier, all its arguments are below $y$, so all their images are below $Ty$. If the key of $y$ is earlier, one of its arguments is at least $x$, so its image is at least $Tx$. In either case (2) yields $Tx<Ty$.

Now take $v<u$ and consider an input $x$ for a shift at $v$. The eligibility test (3) is invariant under replacing $(v,s,x)$ by $(Tv,Ts,Tx)$. The start $C(v)$ goes to $C(Tv)$. Numerical order comparisons are preserved. If the root of $x$ is below $u$, its comparison to $v$ is unchanged after transport, and the reach at a root equal to $v$ is transported by (4). If the root is at least $u$, it remains strictly later than $Tv$, so only the test $x\le s$ can apply in the last line of (3). This also covers an image whose root has changed to $u$. Zero is fixed. Induction on construction now proves validity of (4) at all lower roots. The outputs on $A$ were already allowed.

### The actual shift

On $A$ use

$$
J_{u,t}(x)=
\begin{cases}
P(u,t,x)&x\in L\cup I,\\
x&x\in F\cup R.
\end{cases}
\tag{5}
$$

The block lemma gives strict increase on $A$. Extend by (4). The resulting map has first moved point $c$ and head $h>t$. For $s<t$ the head $P(u,t,c)$ is in the last piece for reach $s$, so it is fixed by $J_{u,s}$. The heads increase by the block lemma or (2). A later start above $t$ is also in $R$ for $(u,t)$. This proves (1).

In particular for $v=(0,0,0)$, $p=C(v)$, $u=(p,0,0)$ and $q=C(u)$, the old obstruction has the explicit solution

$$
J_{v,p}(q)=q,\qquad J_{v,q}(q)=P(v,q,q)>q.
$$

Both shifts move $p$. No displacement of the root address is needed to choose a longer reach at $v$.

### The finite map used after a move

Complete the chosen shift $J=J_{u,t}$ on the current alphabet $X$. Take a finite support as in the extension lemma including $X$ and $J[X]$. On its part in $A$ define $g$ as follows.

* Fix $F$ and $R$.
* Send the members of $L$ in order to distinct fresh marks $M(u,i)$, taking consecutive indices above every index already used at $u$ on this support.
* Send $P(u,t,x)\in I$ to $x$.

The space below $c$ and the bijection in the block lemma give strict increase. In particular the images of $L$ lie below $c$ while the images of $I$ lie in $L\cup I$. Extend by (4). We get

$$
g(J(x))=x\quad(x\in X),\qquad g(h)=c,\qquad g(c)<c .
\tag{6}
$$

For the first equality, strip the added constructor on moved elements of $A$ and use the identity on the others. At a lower root, both transformations act on the arguments, since the first transformation leaves that root below $u$. This proves the equality by induction. The subterms needed in this induction are present on the support.

## 5. Preserving every earlier action

Here is the main compatibility check. For every old filled entry at $v<u$,

$$
g(C(v))=C(gv),\qquad
g(J_{v,s}(x))=J_{gv,gs}(gx).
\tag{7}
$$

All terms named on the left are on the support. There is **no requirement that $s$ be fixed**.

The first identity is (4). For the second use induction on $x$, with zero immediate.

* For root $w\ge v$ the eligibility test is invariant by the extension lemma. If inactive, the two relevant shifts fix their respective arguments. If active, the old output is $P(v,s,x)$, and $g$ acts on this output by (4), giving $P(gv,gs,gx)$. That is precisely the new output.
* For root $w<v$ the original shift acts on every argument and the new root $J_{v,s}(w)$ is still below $v$. Thus $g$ acts structurally on the result. In the other order $g(w)<g(v)$, so the new shift also acts structurally. Apply induction to each argument. The corresponding old outputs occur as subterms of the old result.

This verifies (7) even on inputs outside the generated part. The restriction $v<u$ matters. At the chosen address itself the inverse strips off a constructor.

### The old crossing after a copy

Return to $p=C(v)$ and $q=C(u)$ from §4, and copy at $(u,q)$. The previous label $q$ becomes a mark $m=M(u,i)$ while the head $P(u,q,q)$ now has label $q$. Here $p<m<q$. The long earlier shift at reach $q$ survives at reach $m$ in the new labels. In particular

$$
g(P(v,q,q))=P(v,m,m).
$$

At the same address $v$ its copied version has reach $q$. The two now act on the letter labeled $q$ as follows.

$$
J_{v,m}(q)=q,qquad J_{v,q}(q)=P(v,q,q)>q .
$$

Both still have first moved point $p$. The old and new positions are simultaneously available for the next choice. All that changed was the internal labeling of the finite order.

## 6. The finite strategy

Maintain an increasing labeling of the alphabet by allowed terms, with $0$ labeled zero and all recorded entries equal to restrictions of the canonical starts and shifts. During a fill compute the required canonical values and order the enlarged finite alphabet by those values. Coincident values use one letter.

For a copy at $(u,t)$ first note that the generated set $D$ is strictly below $h$. All initial letters of $D$ are at most $t<h$. When $v<u$ has its arguments below $h$, (2) puts $C(v)$ below $h$. For every $s<h$ available there, $J_{v,s}$ fixes $h$ by (5), because $h$ has later root $u$ and exceeds $s$. Strict increase keeps the outputs on lower inputs below $h$. This proves the bound by induction through the closure.

On $X\cup J[X]$ change the labels by $g$. This preserves the order and all identifications of old letters with copied ones. By (6) the copied letters have exactly the labels of the originals **before** the relabeling. Hence every copied entry is canonical. By (7) every old entry at an earlier address is canonical in the new labels. This proves that the two prescriptions agree wherever they overlap. Retain exactly the union required by the game. The same proof works if all earlier entries are retained.

The new head has label $g(h)=c$, the label held by the chosen start before the copy. If the previous head carried label $b$, the condition for continuing was $c<b$. Thus an infinite play would give a strictly descending sequence in the well-order of §2. The first unrestricted choice and the final check do not affect this argument. With the specified fresh marks the strategy is deterministic and its tree is finitely branching. It is therefore finite. This proves $W_{\mathrm{reach}}$ in ZFC.

**Scope.** The same construction works with addresses of any fixed finite positive arity, and the argument is uniform in that arity. For any such arity, the shared prefix and first differing coordinate of a lexicographically earlier address lie below the chosen start. This keeps the transformed address earlier. Requiring more earlier entries to survive, or permitting arbitrarily many reaches, does not defeat this construction.

## 7. A finite upper bound with no shifts

Let the trees be $0$ and $F(a_1,\ldots,a_d)$ for trees $a_i$. Zero is least. Compare by (2) with just the argument tuple as key. An equivalent direct recursion for $x=F(a)$ and $y=F(b)$ is

$$
x<y\quad\Longleftrightarrow\quad
(\exists j\, x\le b_j)\ \lor\
(a<_{\rm lex}b\ \land\ \forall i\,a_i<y).
\tag{8}
$$

Depth is zero at $0$ and one plus the largest child depth otherwise.

**$D_d$.** For every $k\ge1$ there is a bound on the length of strictly descending finite lists of nonzero trees whose tree at index $i$, starting at zero, has depth at most $k(i+1)$.

For fixed $d$ this is a finite $\Pi^0_2$ principle. To test a proposed bound one enumerates lists one longer at the given depth limits. The arithmetic claims below are reductions on finite codes. The ZFC proof above is independent of them.

### Elementary order facts

For use within PA one can work from (8) without ordinals. Every immediate child is strictly below its parent by the first clause. If $x<y$, every child of $x$ is below $y$. Indeed in the first clause use induction on combined size for $x<b_j$, or the immediate child fact for $x=b_j$, then the first clause again. The second clause gives the assertion directly.

Trichotomy follows by induction on combined size. A term cannot equal or lie below one of its children, since this would contradict the preceding facts at smaller size. For unequal keys $a<b$, either every $a_i<y$ or some $y\le a_i$, giving one direction or the other. For asymmetry, if $x\le b_j$ and $y<x$, the child property gives $b_j<x$, contradicting trichotomy on the smaller pair $(x,b_j)$. The case of $y\le a_i$ is symmetric. Two opposite comparisons via the lexicographic clause are impossible. This also gives (2). For transitivity induct on total size in $x<y<z$. If $y$ is at most a child of $z$, use induction there. Otherwise if $x$ is at most a child of $y$, that child is below $z$, and again use induction. In the remaining case compose the lexicographic comparisons on smaller terms and put every child of $x$ below $z$ by induction. The same arguments apply to the raw keys of §2, with the extra fixed tags and natural marks compared in their given orders.

### Lower side

$W_{\mathrm{reach}}$ implies $D_3$. At any choice node, for registered $v<u$ with $\max v<c_u$, consider the legal check of the shortest shift at $u$. It fixes the coordinates of $v$. Both prescriptions include the start there, so the shift must fix $c_v$. The retained part lies below the head, while every position at least $c_u$ moves to or above it. Therefore $c_v<c_u$. Conversely if $\max v\ge c_u$ then $c_v>c_u$. This is exactly (2) for the start operation.

Interpret a ternary tree by $F(v)=c_v$. After $k$ fills per round, at round $i$ all tree values of depth at most $k(i+1)$ exist. Every copy carries the previous calculations to the new table, and each fill adds another layer. Their comparisons agree with (8) by induction. Given a descending list, successively play the shortest shifts at the root addresses of its trees. Each previous tree value was transported to the preceding head. Every move therefore continues. The height of a winning tree bounds the list length.

### Upper side, encoding the labels

For $d=5$ write

$$
N_0=0,\quad N_{i+1}=F(0,0,0,0,N_i),\quad
K=F(0,0,0,N_1,0).
$$

The $N_i$ strictly increase and all lie below $K$, by induction using (8). Define $E(0)=0$ and, writing $Ev$ for three consecutive arguments,

$$
\begin{aligned}
E(M(v,i))&=F(Ev,N_i,0),\\
E(C(v))&=F(Ev,K,0),\\
E(P(v,t,x))&=F(Ev,E(t),E(x)).
\end{aligned}
\tag{9}
$$

This is an order embedding on allowed terms. Every encoded start exceeds $K$, and every encoded positive term is at least $N_1$. If $v$ has a positive coordinate, its encoded value as a root with any tag exceeds $K$ by (2), since the key of $K$ starts with three zeros and its arguments lie below the result. A valid reach $t\ge C(v)$ always has $E(t)>K$. Indeed it cannot be zero or a mark at the all-zero address, since even the least start exceeds all those marks. For a $P$ term this assertion follows recursively from its own reach. Equivalently one can prove by structural induction that every start, every $P$ and every term at a nonzero address has encoding above $K$.

The order of keys is therefore preserved by induction on combined size, including the transitions from marks to the start and from the start to $P$. For the argument test in (2), the only extra arguments are the codes of marks, $K$, and zeros. If addresses differ the later address is nonzero, so its result exceeds $K$. At the same address two successive mark codes compare in the order of their indices, and at a change of tag the later result exceeds $K$. Thus the extra arguments pass the test. All actual argument comparisons follow by induction. This proves the claim.

### Upper side, controlling depth

Here are explicit bounds to bridge the difference between strategy steps and linear depth control. Include all current labels in a finite support closed under subterms and the starts at their roots. Let $b$ bound its size and one plus every mark index, initially $b=2$. A fill or a copy allows the new bound $b^{32}$.

In detail, add all required starts to get at most $N=b+b^3$ terms. For every shift in the operation, its three address coordinates and its reach lie among these terms. Applying at most $N^4$ such shifts to this entire support adds at most $N^5$ terms. The result is closed as required. A newly wrapped term uses the address, reach and old input, already present. An earlier root transformed structurally has as arguments the images of its arguments, and as associated start the image of its start. The argument covers completion as well as fills.

A compression needs at most the union of this enlarged support and its image. Stripping a $P$ returns an old subterm. Fresh marks use the chosen address, whose coordinates are fixed. There are at most $N+N^5$ fresh indices above the old ones. Hence $2(N+N^5)\le b^{32}$ suffices throughout, using the first available fresh marks. By (9) the depth of an encoded label is at most the support size plus the largest mark depth plus three, so $4b$ suffices with the current bound.

For $n$ fills per round, let $Y_i$ be the encoding of the chosen start just before copy $i$. Omit a terminal noncontinuing choice. Section 6 gives a strictly descending sequence. At most $(n+1)(i+1)$ operations have occurred. With $a=5(n+1)+2$ we have

$$
\operatorname{depth}(Y_i)
\le 4\cdot 2^{32^{(n+1)(i+1)}}
\le 2^{2^{a(i+1)}}.
$$

To slow this descent, replace each $Y_i$ by a phase of terms

$$
F(Y_i,N_r,N_j,N_l,0).
$$

These compare lexicographically in $(Y_i,r,j,l)$ since all the $Y_i$ are positive and every $N_m$ is below any such wrapper by induction on $m$. At absolute position $s$ of the slowed list put $z=s+2a+4$. Start each phase at $(r,j,l)=(2,0,0)$. Decrease $l$ when positive. Otherwise, if $j>0$, decrease it and set $l=z$. Otherwise, if $r>0$, decrease it and set $j=z$. At all zeros move to the next phase. Each step decreases the term.

Starting with $z=v$, one decrease of $r$ and the subsequent countdown take $z$ to at least $2^v$, since every decrease of $j$ and its countdown at least doubles the current $z$. Thus one phase takes $z$ to at least $2^{2^v}$. At the start of phase $i$ we have $z\ge a(i+2)$ by induction. Consequently from phase one onward the depth of $Y_i$ is at most the current $z$. Phase zero has depth bound $2^{2^a}$ for $Y_0$. The counters never exceed $z$. The slowed list therefore has depths at most $k(s+1)$ for $k=2^{2^a}+2a+8$.

Each finite original list yields a slowed one of at least its length. The two nested countdown levels use only primitive recursion. Apply $D_5$ at this $k$ to bound all continuing choices and allow one additional terminal check. The strategy can now be expanded to that finite depth by recursion on finite codes. This constructs the required winning tree in PA from $D_5$ and completes the arithmetic bounds.

## 8. Checks and implications for the search

The [companion program](check-woodin-reach.py) implements the shifts and a compression that recognizes the gap by comparison with the head. It tests four successive compressions, the crossing with both choices of reach in the copied table, and a family of 171 shifts with 57 choices of copy. It checks 1,824 inverse equations and 112,736 transport equations. In 43,968 transport checks the reach changes, and in 4,140 all four of address, reach, input and output change. The independent five-ary comparison test checks 116,638 adjacent pairs in ordered finite supports. These finite checks cover selected entries. The unrestricted proof is in §§2–6.

A second test constructs actual tables. It computes the earlier closure, records starts separately from their addresses, checks agreement of the two prescriptions, then checks every resulting entry against the canonical table after relabeling. In particular, the address of the chosen shift is fixed while its start moves. Recomputing the start from the address before relabeling would check the wrong table. The test covers the full $n=1$ strategy tree (one initial copy and 65 terminal choices) and all 28 first moves at $n=2$.

**What failed as a route to large-cardinal strength.** The reach can be a live input, a later start can be moved, and the entire earlier table can survive. All three features are compatible with a well-founded term construction. The crucial freedom is that a copy at $u$ only has to transport the old actions structurally for addresses strictly earlier than $u$. That lets it treat a whole term at a later root as a single letter. The first place to look for a genuinely different constraint is an equation that requires transport inside such a term as well. The present proof gives no assurance that any particular additional equation would be consistent or follow from a Woodin cardinal.
