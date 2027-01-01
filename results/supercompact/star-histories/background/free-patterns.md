> **Provenance.** Imported 2026-12-31. Source: branch cardinals/star-histories, commit 5d222c142e0f, path jobs/2026-12-26-star-histories/background/free-patterns.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, one working word changed. Not peer reviewed.

# Free sets for decreasing tuple patterns

> **Earlier draft.** The new argument handles every arity and every finite number of labels. The old pass-count conjecture remains separate. See the [current proof](../free-patterns-general.md) and [summary](../README.md).

Research draft · 26 December 2026 · [Project criteria](../../../../method/criteria.md)

**Main result. Every one-label instance has a uniform elementary construction, at every arity.** This includes every union of joint order types with ties. The construction selects a single pattern by minimizing a binary number. The order in which one inserts the new points matters.

For multiple labels I get a different result in ZFC. It covers all arities up to three, all arities without ties between input and output, and many combinations of ties. At arity four just four of the 129 possible joint patterns from a quadruple to a quadruple escape this proof. They are easy by themselves. Mixtures are the issue.

A separate **computer-assisted proof covers every two-label rule through arity five**, including all mixtures of the four exceptional patterns. The computation has no parameter for the number of marks. It certifies patterns that work for every number of marks.

Solutions combine along the directed graph of labels. A remaining obstruction must therefore involve either at least three mutually reachable labels including an arity of at least four, or at least two mutually reachable labels including an arity of at least six. The full question remains open here.

## 1. The finite question

Give finitely many labels, each of a positive arity. Over any linear order, a vertex consists of a label and a strictly increasing tuple of that arity. Specify arrows $x\to y$ by the two labels and the joint order type of their tuples, including ties. Only allow arrows with $\max y<\max x$.

Given $n$, can one choose a finite ordered alphabet, $n$ marked letters, and a function $f$ on the vertices made of marks satisfying the following?

1. $f(x)=x$ or $x\to f(x)$. Outputs may use any letters.
2. The image is free, meaning that no arrow joins two outputs.
3. For equal-sized selections of marks, the assignments on all vertices over the selections agree under increasing renaming. This renaming carries marks to corresponding marks and preserves all labels and tuple positions. The sets of used letters below the first differing mark are identical and fixed pointwise.

The first difference of unequal selections $S,T$ is $\min(S\triangle T)$. Count the selected marks among the letters used. There is no condition to supply answers on newly formed tuples of auxiliary letters. If an empty vertex is allowed, it fixes itself. All labels pointing to it can be sent there and dropped along with it before solving the rest.

**Example.** For triples $a<b<c$ let the allowed answer patterns be $(a,u,b)$ with $a<u<b$, or $(z,a,b)$ with $z<a$. Choose one point $a^+$ just after each mark and send $(a,b,c)$ to $(a,a^+,b)$. Two such answers cannot have the first arrow pattern between them, since there is no point between the first two letters of the source. The second would need an answer with last letter $a^+$, which is unmarked. This illustrates the need to check *all* allowed arrows, including the patterns not used as answers.

In §5 of the preceding star-histories construction, this universal question was reduced in both directions over PA to the strict case of Star. That case allows a match $x[h]\to u[q]$ only when $p(u)<p(x)<q<h$, where $p$ is the largest non-date letter. The forward construction uses one private date per nonfixed marked row. The reverse construction orders coded rows by their largest lower letter first. In particular the results here concern the strict case. The general equality cases of Star remain separate.

## 2. One label, arbitrary arity

Fix arity $d$. For an arrow pattern $x\to y$ write
$$
r_i=|\{j:x_j\le y_i\}|,\qquad r_0=0,\qquad
w(x,y)=\sum_{\{i:r_i>r_{i-1}\}}2^{i-1}.
$$
The weight records the positions where a new positive value of $r$ starts. Its $i$-th bit is on if the interval $(y_{i-1},y_i]$ contains an input letter, with no lower bound for the first interval. It ranges from 0 to $2^d-2$ since $r_d<d$. The weight in the example is 5 for the first pattern and 6 for the second.

If no arrows are allowed, use the identity. Otherwise fix an allowed pattern $P$ of minimum weight. We realize it for every marked input as follows.

* Coordinates of rank 0 use a fixed initial list before all marks.
* Group the other output positions by their common rank $j>0$. The group is based at $x_j$. Its first entry is that mark if $P$ requires equality. All other entries of the group, including the first if untied, use distinct fresh points just after $x_j$, in increasing order.
* **At each mark reserve fresh points for the groups in reverse group order.** Thus if two different groups use the same mark in two different answers, every fresh point for the later group precedes every fresh point for the earlier group. Within one group the points still increase. Always reuse the same points for the same group at the same mark.

This realizes exactly $P$. The relative order of all letters in a selection uses only the selected marks and the fixed slot order. Below a first difference the private points used there depend only on their earlier base marks and group numbers. The positional correspondence therefore fixes them.

### Descent lemma

For two outputs $X,Y$ of this construction with $\max X>\max Y$,
$$
                              w(X,Y)<w(P).                 \tag{1}
$$

**Proof.** Write $s_1<\cdots<s_m$ for the starting positions of the positive groups of $P$. Denote the base marks for group $j$ in $X,Y$ by $A_j,B_j$. If there are no groups the answers are identical. Otherwise $A_m>B_m$, since the last group at the same base would give the same maximum.

Read the groups backwards, comparing the bits from most significant to least significant. Suppose $A_j>B_j$. Within group $j$ of $Y$ there is no $X$ letter in any interval $(Y_{i-1},Y_i]$ internal to that group. Indeed groups $j$ and later of $X$ start in later blocks. An earlier group of $X$ in the block of $B_j$ can contribute the mark itself, at or before the first letter of the group in $Y$, and its fresh letters are strictly after that group by reverse order. Other blocks cannot intervene.

Thus the internal bits are all zero, as in $P$. At $s_j$ the bit in $P$ is one. If the corresponding bit for $X,Y$ is zero, the strict decrease follows. If it is one, an earlier group of $X$ has contributed a point after the end of the previous group of $Y$ and at or below its next starting letter. This forces $A_{j-1}>B_{j-1}$ when $j>1$. For equality the two previous groups would end at the same point, and for a smaller base all earlier groups of $X$ would end too early. The common initial list cannot contribute such a point. At $j=1$ the one bit is therefore impossible. This proves (1). $\square$

An arrow between outputs would now be an allowed pattern of smaller weight. This contradicts the choice of $P$. No induction on a well-order or large-cardinal assumption is involved. The proof is uniform in PA.

**Sharpness of the descent.** For every nonzero-weight pattern, its own two outputs can realize weight exactly $w(P)-1$ on sufficiently many marks. Interleave their used bases as $B_1<A_1<B_2<A_2<\cdots<B_m<A_m$, inserting unused input positions as needed. The common initial coordinates turn on all lower bits. The bit at $s_1$ turns off, every later group start stays on, and every internal bit stays off. Every bit set other than the all-ones set occurs as the weight of a pattern, by using a new consecutive positive rank at each one. Thus the longest chain of patterns produced by this particular comparison procedure has $2^d-1$ vertices. This measures the procedure, not the strength of the assertion.

### Exact worst-case alphabet size for sufficiently many marks

For $d\ge2$ and $n\ge2d$, the maximum, over one-label rules, of the minimum number of letters is
$$
                           n+d(n-d+1).                     \tag{2}
$$
Each fresh coordinate based at $x_j$ needs a slot at only $n-d+1$ possible marks. A constant coordinate needs only one point. This gives the upper bound. For the lower bound use the single pattern
$$
                         x_1<y_1<\cdots<y_d<x_2.
$$
The identity fails since this pattern occurs on the marks. Agreement makes the decision whether to fix a tuple the same on all marked $d$-tuples. Therefore every one must move. Taking consecutive first and second marks forces $d$ extra points in each of the first $n-d+1$ gaps. For $d=1$, the worst case is $n+1$ for $n\ge2$, using a common point below all marks.

## 3. Several labels by choosing marks on a well-order

The next construction uses ZFC. Work on $\kappa=\omega_1$. Form the unique set $K$ by deciding vertices in order of increasing maximum. Include $x$ exactly when it has no arrow to a previously included vertex. Decisions at a common maximum do not interact. This is a kernel, a free set to which every excluded vertex has an arrow.

For a given finite collection of marks we would like to keep every marked member of $K$ and select an outgoing neighbor in $K$ for each other input. Freeness is automatic. The difficulty is to choose witnesses whose early coordinates stay literally unchanged as later marks vary.

We will use a club of countable limit ordinals closed under the finitely many witness choices and bounds below. The details are given because closure alone would give too much if it were used for arbitrary functions of two varying marks.

### 3.1 Two consequences of greedy play

For a tuple $v$ of all but the final entries of a vertex of a fixed label, membership of $(v,t)$ in $K$ can only change from yes to no as $t$ increases above $v$. A previously available neighbor has all its entries below the old $t$ and remains available. Call $v$ permanent if membership holds for all such $t$. Include in the closure functions the first failure when there is one. Consequently for a club mark $b$ and $v<b$ coordinatewise,
$$
           (v,t)\in K\quad\Longleftrightarrow\quad
           v\text{ is permanent}\qquad(t\ge b).             \tag{3}
$$

There is a second fact for a tuple born just above a mark. For $v<b$, membership of $(v,b,b+1)$ in $K$ is a fixed predicate of $v$ alone on the club. To prove this, examine the possible reasons for exclusion. An earlier neighbor with maximum below $b$ has a specified comparison with $v$ alone, since all its letters precede $b,b+1$. If any such tuple in $K$ exists with those comparisons to $v$ anywhere, a chosen witness lies below $b$ by closure. An earlier neighbor with maximum $b$ has a permanent prefix by (3). Again existence of such a prefix with the prescribed comparisons to $v$ is decided globally and a witness lies below $b$. This exhausts the possibilities. Include the corresponding witness functions when choosing the club.

### 3.2 Removing untied input letters

Fix one possible arrow pattern from $m$-tuples to $d$-tuples. The input letters will be club marks. Ask for an output $y$ of that pattern in $K$.

First use the following shortcuts whenever applicable.

* If there is an input mark in $(y_{d-1},y_d]$, then (3) replaces $K$ by the permanent-prefix predicate. For $d=1$ take the interval unbounded to the left. The final output is the tied mark or the successor of the last input mark below that output. There is room because the next input mark is a limit.
* Otherwise, if $y_{d-1}$ is an input mark $b$ and $y_d$ is in the gap immediately after $b$, choose $y_d=b+1$. This is possible whenever the pattern has an answer, by monotonicity. The second fact of §3.1 replaces the two entries by a fixed predicate on the remaining prefix.

The two shortcuts apply to the original kernel, once. Do not assume that the predicate left afterwards has the same properties.

Here is a general projection rule for any remaining fixed predicate $D$ on the output tuple. Process input marks from right to left until reaching a mark tied to a remaining output coordinate. At an untied cut $b$, write the remaining output as $(u,v)$ with $u<b<v$ entrywise. If $v$ is empty simply retain $D$ on $u$. Otherwise replace it by the fixed predicate
$$
       D'(u)\quad\Longleftrightarrow\quad
       \{\min v:D(u,v)\}\text{ is unbounded in }\kappa,
$$
where $v$ has the prescribed length and the full tuple is increasing.

For fixed $u$ include in the closure functions an upper bound on this set if bounded, and a chosen extension above a supplied threshold if unbounded. Thus for $u<b$ any actual extension above $b$ implies unboundedness. Conversely, once $u$ is chosen, a fixed extension above $b$ can be used. When restoring the cuts from left to right this extension lies below the next mark by closure. If $v$ was empty the restored earlier letters also lie below $b$, by the same closure or the choices in §3.3. This is how upper bounds from previously removed cuts are respected.

The predicates, bounds and choices here are defined before choosing marks. There are finitely many for a given rule. For example choose least tuples in lexicographic order, giving absent arguments a default. The countable ordinals closed under all of these functions contain a club by the usual countable iteration. Include the constant witnesses in that closure. No arbitrary regressive map of two marks has been made constant.

If no tie remains, reconstruction starts with the empty tuple and works for every feasible pattern. In particular this handles arbitrary arities for rules with no ties across the two tuples.

### 3.3 A test at the last surviving tie

Suppose the last remaining tie is at input $b=x_j$, in output position $\ell$. The remaining question, after incorporating all coordinates above that position into an existential quantifier, is membership of a lower tuple $u$ of length $\ell-1$ in a set $P_b$ of tuples below $b$. The set depends on $b$ but has no other input parameters. The earlier marks just prescribe the order type of $u$ relative to them. Once $u$ is fixed, use the preselected witness function with arguments $u,b$ for the upper coordinates. As above these stay below the next cut.

The following are sufficient cases. They may differ from pattern to pattern.

1. All entries of $u$ are below the first input mark, including the case $j=1$ and the empty tuple.
2. $u$ has length at most one.
3. Each entry of $u$ either equals an earlier mark of the input or lies in the gap immediately preceding $b$.

Here is a simultaneous choice proof. First shrink a stationary set of club marks for each request in case 1. If the sets $P_b$ are empty on a stationary subset, use that subset. Otherwise pick one tuple from each nonempty set and apply the pressing-down lemma coordinate by coordinate. We have a common tuple, and we discard the bounded part of the stationary set through its maximum.

Now build an infinite increasing sequence of marks with nested stationary sets of possible later choices. At each finite stage impose the following requirements for the just completed earlier prefixes. There are only finitely many requests per stage.

* In case 2 a tied entry needs no choice. For a singleton in a gap starting at a previously selected $a$, thin the tail so there is either no member of $P_b$ above $a$, or one fixed such member for all later $b$. This uses pressing down in $b$ after fixing $a$. Choose subsequent marks above the fixed member. It then lies below the next mark, even if there are intervening input marks before $b$. Make this choice at the stage when $a$ is selected, independently of any subsequent marks.
* In case 3, once the whole earlier input prefix through $x_{j-1}$ has been selected, require its tied entries and ask for the other entries above $x_{j-1}$. Thin the tail to uniform failure or a fixed witness tuple, by the same argument. Take the next mark beyond the new entries. Every freshly chosen position is above the entire prefix on which it depends.

Apply the first applicable case to avoid duplicating requests. In each use of pressing down take a stationary failure set if one exists, and otherwise work on a stationary success set. The construction never needs an intersection of countably many stationary sets. It produces an actual sequence by finite stages.

Finally color input tuples by whether they are in $K$ and, if outside, by the first feasible arrow pattern in a fixed enumeration. For equal-sized selections also record the order diagrams of all assignments on them, including the marks. For each selection size up to $n$ there are only finitely many such diagrams. Apply ordinary infinite Ramsey successively for these sizes and take $n$ marks.

To see the pin precisely, consider output letters in corresponding assignments below the first difference. Their pattern and position are identical by homogeneity. A constant initial choice is the same everywhere. A tied letter below the cut is a common input. Each new coordinate in a gap was chosen from the input prefix ending at the gap's left endpoint or earlier, and lies strictly above that endpoint. Deterministic reconstruction on the same prefix gives the same coordinate. The argument works in both directions. Restrict to the finitely many letters actually used.

This proves the free-set question uniformly in ZFC for every rule for which every allowed pattern passes the test.

### 3.4 What the test leaves in small arities

If the output has at most three entries, the last tie after §3.2 has at most one coordinate below it. In particular **every system of labels of arity at most three works**, with no restriction on cycles. More generally input arity is unrestricted when all targets have arity at most three.

For arities at most four the only patterns left by this test have input $(a,b,c,d)$ and output
$$
          (u,v,b,w),\qquad u<a,\qquad
          v=a\ \text{or}\ a<v<b,\qquad
          w=c\ \text{or}\ c<w<d.                           \tag{4}
$$
Indeed the unresolved tie must be in third position with at least one earlier input mark. The fourth entry must reach another input mark after that tie, or the birth shortcut would apply. This forces the tie to be at $b$ and the fourth entry at or above $c$. For the two entries below $b$, a pair below $a$ is case 1 and a pair at or above $a$ is case 3. The remaining possibilities are exactly (4).

Even all four together are easy in isolation. Put a common point below the marks for $u$, use $a$ or a fresh point immediately after $a$ for $v$, and use $c$ or a fresh point after it for $w$. If all labels have such an option and there are no other arrows, choose any one per label. All outputs have the same minimum and every arrow strictly lowers the minimum. The issue is compatibility with other patterns, including labels without such an option.

## 4. A test of the limitation at arity four

One cannot finish §3 by treating the permanent triples as an arbitrary relation. Here are two controls on $\omega_1$. They are deliberately **not** claimed to be greedy kernels. They have both the lifetime monotonicity and the uniform birth behavior used above.

Given any predicate $L(u,v,b)$ on triples, declare a quadruple $(u,v,b,w)$ available exactly when
$$
                     w=b+1\quad\text{or}\quad L(u,v,b).
$$
Every birth is available. A later copy is available precisely for permanent triples. Use infinite limit ordinals as the candidate marks. In (4) both options for the last entry are past birth.

* For the equality $v=a$, choose for each countable infinite $b$ an injection $e_b:b\to\omega$. Set $L(u,v,b)$ to $u=e_b(v)$ on increasing triples. Every marked input has a witness, but changing $a$ while keeping $b,c,d$ would have to fix the natural number $u$. Injectivity forbids this as soon as there are five marks.
* For the open gap $a<v<b$, choose for each countable infinite limit $b$ a strictly increasing cofinal sequence of successor ordinals starting at 1. Let $L(u,v,b)$ require $u,v$ consecutive in that sequence, in this order. Every earlier infinite limit $a$ lies strictly in one such interval. On marks $a_0<a_1<b<c<d$, compare inputs $(a_0,b,c,d)$ and $(a_1,b,c,d)$. Their pinned $u$ is the same, so the successor $v$ in the sequence is the same and exceeds $a_1$. But comparison of $(a_0,b,c,d)$ with $(a_0,a_1,c,d)$ requires that same $v$ to lie below $a_1$.

These examples show why more information about the actual greedy recursion would be needed for this thinning proof. A construction choosing its own sparse set could avoid both controls.

## 5. Combining groups of labels

Form the directed graph of labels, putting an edge whenever some allowed arrow exists. A strongly connected component is a maximal set of labels mutually reachable along directed paths.

**Combination theorem.** Suppose that within each strongly connected component the question has a positive answer for every number of marks, also after deleting any subset of its labels. Then the whole system has a positive answer. There is no hypothesis on the patterns between components.

Here are details of the construction, since independently placing the various systems' auxiliary points in the same gaps could introduce conflicts.

### 5.1 Passing to a dense order of marks

We can use a solution on the rational order of marks whose every finite selection agrees with every other of the same size, with pins. For a direct construction, let $D$ be the maximum arity and take a solution on $3D$ marks. Name each output coordinate by its input tuple, label and coordinate position. Name the marks themselves too. Read the comparison of any two names in the given solution on their joint support. This is independent of the copy used. On any three names it is consistent and transitive since their combined support uses at most $3D$ marks. Identify equal names. This produces a linear order and the required assignments on the rational marks. Freeness is checked on two inputs. For pins, a name and its corresponding name have supports either identical or with first difference at or above the cut. The small solution fixes its value below the cut in both directions. This argument also proves the $3D$ extension bound independently of the combination theorem.

Every named letter is either a mark, immediately after a mark in the following sense, or below all marks. A letter based at $a$ lies above $a$ and below every greater mark. Indeed consider the finite support of a name. Its value never exceeds the last supporting mark. In an open gap of the support it has the same relation to all other marks in that gap, by comparing lists enlarged by one mark. It cannot equal any of them. If it lay above all of them, move the next supporting mark down to such an intermediate mark. The corresponding value is now below that intermediate mark and must be fixed by pinning, a contradiction. The same proof applies in the initial gap. Thus the ordered alphabet consists of an initial part and a block at each mark, with the mark first. Restrict to the used letters and marks throughout.

### 5.2 Adding one more component

Process components with targets first. Let $F$ be a solution for the already treated labels on a dense order of marks, and consider a new component. No old label points into the new component.

Call a new label covered if *some* vertex of that label made of marks points to *some* old output of $F$. This is a finite pattern witnessed by the marked input and the finite support of that old output. It therefore works on every copy of their joint order pattern. Choose one such pattern for each covered label. The old output in that pattern will serve as its answer.

To implement the copies, start with any finite list of main marks. Include in the old system enough additional marks before the first and immediately after each main mark to copy the chosen witness supports. A support point strictly between two inputs goes into the group after its preceding input, in order. A point before the first input goes into the initial group, and one beyond the last goes after that input. A point equal to an input stays there. The choices use fixed slot numbers for each pattern. All old outputs used for the main and covered labels consequently belong to one free image.

Now solve the induced problem on the **uncovered** labels alone, using the main marks. Use §5.1 for this new solution as well. Place its fresh letters in a separate part at the end of each corresponding old group, after the old blocks of auxiliary marks. Put new initial letters after the old initial group. The main marks coincide in the two systems.

There cannot be a new arrow from an uncovered output to an old output. To see this, keep the old output and its finite support, and replace each fresh entry of the uncovered output by a distinct rational mark in the old system, preserving order and comparisons to that old output. There is room just beyond the finitely many retained old blocks in its gap and before the next main mark. Old output letters within such a block are below every later rational mark. Old initial letters are below all marks. Entries already at main marks stay there. This produces an entirely marked input of the supposedly uncovered label pointing to an old output. The opposite direction is excluded by component order.

Finally the construction respects every partial increasing correspondence on main marks. On each side include the whole initial group of old auxiliary marks and the whole fixed group at each selected main mark. Their lists correspond, and their cut is the same main mark as the original cut. The old comparison respects the prescribed copies. It also preserves the block of every used coordinate relative to this enlarged list, by §5.1. The new comparison is confined to the last parts of the corresponding groups. Hence their union preserves order, coincidences and all the pins. Restrict to letters actually used. This proves the induction.

**Consequence.** The single-label proof and the pattern test are hereditary under deletion of labels. They can be combined component by component. In particular, a graph with arbitrarily many labels and arbitrary arities works if there are no cycles through distinct labels. Self-loops are unrestricted. The earlier first-order argument for an acyclic graph of labels did not allow them.

## 6. Two labels through arity five

**Computer-assisted result.** For two labels, each of arity at most five, every rule has a solution for all $n$. The only computational part is the finite covering calculation below, independent of $n$. Within the cases checked, the answer uses one fixed pattern per input label with fixed slots at each mark.

**Padding.** It suffices to check two equal arities $d$. For a shorter label keep only the last coordinates of a padded tuple when interpreting arrows. This preserves the maximum. Prepend fixed extra marks below all main marks to form the padded inputs, then project their answers to their true arities. For comparisons append the same extra marks to both selections as a common initial segment. This preserves all pins, and a conflict of projected answers would lift to a conflict of padded ones.

If arrows between the two labels run only one way, §5 and §2 suffice. If both ways occur and one label has no arrows to itself, fix every input of that label. Send every input of the other label to it by any one allowed pattern, using §2's slots. All outputs then have the label with no internal arrows.

It remains to cover systems with a self arrow at each label. Denote the labels by 0 and 1. The following proof uses no assumption that the four exceptional patterns of §3.4 occur.

### 6.1 The finite calculation

For each label choose an enabled self pattern of minimum weight among its self patterns. Call these the two anchors. Both anchor constructions are free internally by §2. A solution may use one anchor and a different pattern for the other input label, including a pattern that changes its label.

A **shape** records the output's initial constant positions, its consecutive groups at distinct positive bases, and whether each group starts with the base itself. It forgets which unused input positions were skipped between bases. The shape determines the slot rule of §2. In a joint construction the two templates can merge their lists of constants in any order preserving each list, allowing equality across lists. Independently merge the two lists of fresh points the same way, using that one merge at every mark. One template never uses more than $d$ constants or more than $d$ fresh points per mark. Every placement gives increasing renaming and pinning, irrespective of the rule.

Compute two lists of possible conflicts.

* For each shape $s$, let $I(s)$ consist of the patterns from one copy to another copy of $s$ with smaller maximum. Enumerate all relative orders of the two increasing lists of used bases, allowing ties. The input positions that were skipped cannot create another comparison. Every listed order can be realized by inserting enough unused marks.
* For two shapes $s,t$ and one placement of their slots, let $C_{st},C_{ts}$ be all possible cross patterns in the indicated directions. Compute them by the same enumeration of base orders with this placement fixed. Patterns are recorded without labels until use. Discard a placement if another has a subset in each direction. It would suffice to retain any collection of actual placements that passes the covering test.

Suppose there were a rule defeating the construction. Maintain four sets $N_{ij}$ of patterns known absent from that rule for arrows from label $i$ to label $j$. Initially $N_{ii}$ contains every pattern of weight smaller than the anchor for label $i$, and the cross sets are empty.

Take the anchor of label $i$ with shape $s$. Try a pattern from the other input label $1-i$ to either output label $j$, of shape $t$. Whenever some placement satisfies
$$
 I(s)\subseteq N_{ii},\qquad I(t)\subseteq N_{jj},\qquad
 C_{st}\subseteq N_{ij},\qquad C_{ts}\subseteq N_{ji},
$$
put **every** pattern of shape $t$ into $N_{1-i,j}$. Indeed if any one were enabled, using it together with the anchor would give the promised free image. This implication also holds if the two outputs have the same label. Repeat until an anchor is excluded, a contradiction, or until there is no change. Each deletion is justified only by earlier deletions or minimum weights. The test can be run constructively on a given rule by returning the solution the first time a proposed exclusion hits an enabled pattern.

For each ordered anchor-shape pair the check reached a contradiction. The loop order is part of the pass count. It scans labels 0 then 1, tries output labels 0 then 1, and scans shapes in first appearance among patterns ordered by weight and then by their digit code. It uses new exclusions immediately. No branching over the remaining arrow bits was required.

| Common arity | Patterns | Shapes | Ordered pairs of patterns covered | Anchor-shape cases | Maximum passes |
|---:|---:|---:|---:|---:|---:|
| 2 | 5 | 5 | 25 | 25 | 2 |
| 3 | 25 | 19 | 625 | 361 | 3 |
| 4 | 129 | 65 | 16,641 | 4,225 | 4 |
| 5 | 681 | 211 | 463,761 | 44,521 | 5 |

The arity-five run used 172,569 undominated pairs of conflict sets over all ordered shape pairs. It took 89,230 passes in total. Each pattern pair in the table represents many rules. The proof uses just the membership of the two selected patterns and the absence of all lower-weight self patterns. In particular it covers arbitrary mixtures of other enabled patterns.

Run the standalone C++17 checker as follows, changing the arity to 2, 3 or 4 for the smaller runs.

~~~sh
g++ -std=c++17 -O3 -DARITY=5 check-two-labels.cpp -o check-two
./check-two
~~~

For arity four I also built a separate Boolean formulation in Z3, with a variable per allowed pattern bit and clauses saying every proposed placement is blocked. With all four ordered label pairs nonempty it returned unsatisfiable, using 440,042 cross-placement clauses before any trimming to minimal conflict sets. The C++ elimination check above is the reproducible argument. It has no solver dependency. I have not obtained a machine-checked formal proof.

**Conjecture.** The two-label elimination always succeeds. A sharper guess is that at most $d$ passes suffice for the displayed scan order. Only $2\le d\le5$ have been checked. An argument that handles all arities would be more informative than increasing this bound by another finite computation.

## 7. Verification, bounds and decision

The companion Python checker generates joint patterns independently of the rule. With source length $m$ it codes equality to the $i$-th input by $2i-1$, the gap after it by $2i$, and the initial gap by zero. For §2 it tests every simultaneous order type of two lists of used base marks with unequal maxima. It checks strict decrease and attainment of the predecessor weight for each nonzero pattern. It also runs the syntactic test from §3 on every pair of arities from one to four.

Run with Python 3.10 or later, assertions enabled.

~~~sh
python3 -I check-free-patterns.py 7
~~~

| Arity | Arrow patterns | Pair comparisons | Different weights |
|---:|---:|---:|---:|
| 1 | 1 | 0 | 1 |
| 2 | 5 | 4 | 3 |
| 3 | 25 | 72 | 7 |
| 4 | 129 | 1,184 | 15 |
| 5 | 681 | 19,560 | 31 |
| 6 | 3,653 | 328,612 | 63 |
| 7 | 19,825 | 5,612,320 | 127 |

The forward-order control fails at arity four. In the code above, pattern $(0,2,3,4)$ can induce $(1,2,2,4)$, raising the weight from 6 to 9. This tests the role of reversing the fresh groups. This Python computation verifies finite instances of the descent and the count of exceptions. It does not verify the infinitary proof or the combination theorem. The arguments are proof drafts without machine formalization.

**Arithmetic and project fit.** For any fixed maximum arity $D$, the extension argument reduces the marked-size test to $3D$. For one fixed rule the needed alphabet there has size at most
$$
      3D+\sum_{i}d_i\binom{3D}{d_i},
$$
using only marks and output coordinates for labels $i$ of arities $d_i$. The uniform statement is therefore equivalent over PA to an explicit $\Pi^0_1$ assertion. This by itself supplies no lower bound. The previous upper bound via strict Star still applies. The witness supplies only the choice of neighboring tuples, and the question never requires completing a diagram on the new letters.

The nearest comparison remains [H. Friedman, *Order Invariant Graphs and Finite Incompleteness*, §§1–3](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=3). His finite reductions apply successively to sets including entries of earlier choices. [*Finite functions and the necessary use of large cardinals*, Lemmas 5.33–5.34](https://arxiv.org/pdf/math/9811187#page=51) also uses enlarging domains at the relevant step. I do not see how to get those domains here. The project's kernel-shifts draft uses additional closure. The homogeneous choice on seed tuples above has a different requirement. The repeated thinning in §3.3 uses the ordinary [pressing-down lemma](https://en.wikipedia.org/wiki/Fodor%27s_lemma). I found no exact prior statement of the binary descent or these constructions in the searches made. Priority remains open.

**Decision.** Retire the one-label question as a candidate for independence, including the proposed triple case. Retire the multi-label cases proved here as well. The evidence for independence of the full question is weaker now. Section 6 now covers the first two-label test even in the presence of (4). I would next try to prove the elimination lemma for two labels in every arity, then examine whether placements for three labels can be made mutually consistent. A pairwise solution alone does not supply one common order for three lists of slots. The artificial relations of §4 are a limit on the thinning method and give no lower bound for the finite question.
