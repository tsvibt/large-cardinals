> **Provenance.** Imported 2026-12-31. Source: branch cardinals/star-histories, commit 5d222c142e0f, path jobs/2026-12-26-star-histories/free-patterns-general.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, one link label reworded. Not peer reviewed.

# A finite construction for decreasing tuple patterns

26 December 2026 · Research proof draft · [Summary](README.md) · [Project criteria](../../../method/criteria.md) · [Reproduction instructions](CHECKS.md)

**Result.** The pinned free-set question in [the earlier study](background/free-patterns.md#1-the-finite-question) has a uniform elementary solution for every finite number of labels, with arbitrary positive arities and arbitrary ties. Consequently the strict case of Star has a uniform proof formalizable in PA. This retires the whole strict case as a candidate for independence.

The key is to use two comparisons. The first prevents conflicts between copies of one template. The second orders the decisions for different labels. If two decisions conflict, one of the labels would already have received an answer at an earlier step. The two comparisons can disagree. The proof of the comparison lemma is in [§4](#4-comparison-lemma). The short argument using it is in [§5](#5-choosing-the-answers). For the application to greedy matching, see [§6](#6-consequence-for-strict-star) and [§7](#7-a-step-into-the-equality-cases).

## 1. Statement and example

Fix a finite list of labels. Each label $i$ has arity $d_i>0$. A vertex over a linear order is a label and a strictly increasing tuple of that length. Give any collection of arrows specified by the two labels and the joint order type of the two tuples, allowing equalities between them. Require $\max x>\max y$ for every arrow $x\to y$.

**Theorem.** For every $n$ there is a finite ordered alphabet with $n$ marks and a function $f$ on all vertices over the marks with the following properties.

1. Either $f(x)=x$ or $x\to f(x)$. Answers may use the whole alphabet.
2. No arrow joins two answers.
3. For selections $S,T$ of equally many marks, the assignments on all vertices over the selections agree under an increasing bijection of the used letters. This includes the selected marks, labels, and tuple positions. For distinct selections the two sets of used letters strictly below $\min(S\triangle T)$ are identical and fixed pointwise.

Writing $D=\max_i d_i$ and $m$ for the number of labels, one can use at most
$$
                    n+(n+1)mD
$$
letters. Each input label uses one fixed answer pattern, regardless of $n$. No new requests arise from forming tuples of auxiliary letters.

**Example.** Give unary labels $A,B,C$ all arrows to smaller letters in the cycle $A\to B\to C\to A$. Choose $u<v$ below the marks. Send every $C$ to $A(u)$, every $A$ to $B(v)$, and fix the marked $B$ vertices. The only possible conflict of labels would go from $A$ to $B$, and $u$ is too small. This is what the algorithm below does with target order $A,B,C$. The distinction between a label receiving an answer and a label occurring in an answer matters even in this example.

## 2. Two comparisons on answer patterns

For a pattern from input $x$ to output $y$, put $r_0=0$ and $r_i=|\{j:x_j\le y_i\}|$. Write its **word** $s$ in the alphabet $0<F<T$.

* Write $0$ if $r_i=r_{i-1}$.
* Write $T$ if $y_i$ is an input letter.
* In the remaining case write $F$.

The cases are disjoint. Each increase in rank starts a group with either $T$ (the base mark itself) or $F$ (a fresh letter immediately after it). Subsequent zeroes in that group are fresh letters at the same base. Leading zeroes form a fixed initial list below all marks. The original pattern tells which input position supplies each positive base. The word forgets skipped positions. We allow the identity pattern, of word $T^{d_i}$.

The first comparison $L$ is lexicographic **from the right**, with $0<F<T$. Only compare words of the same output length this way. For example $T0F <_L 00T$.

For the second comparison, use the last $T$ of $s$ as a boundary. If there is none use an imaginary boundary just before the word. Define
$$
 C(s)=(t(s),k(s),b(s))
$$
in ordinary lexicographic order. Here $t$ counts all $T$ letters, $k$ counts the $F$ letters strictly after the boundary, and $b$ is 1 if the very next letter after the boundary exists and is $0$, and 0 otherwise. In particular, when there is no $T$, $b$ records a nonempty initial list.

The part after the boundary consists of $k+b$ nonempty lists of fresh points. There is a list at the boundary if $b=1$, then a list at each subsequent $F$. For $T00F0F$, for example, $C=(1,2,1)$. The two comparisons differ even on $T00$ and $00F$. The former is smaller in $L$ and larger in $C$.

## 3. How to place any finite list of templates

A template specifies the output label and word. The assignments using it also specify which input positions are the positive bases. Give distinct templates distinct integer priorities $p$, with larger $p$ meaning later. We specify all slots before choosing any actual inputs.

Each nonempty fresh list within a group will occupy **one consecutive block**. At the bottom, order the templates' initial blocks. At each mark place the mark first, then all positive groups' fresh blocks in a common order, the same at every mark. For an individual answer use only its prescribed blocks at its prescribed bases. A group consisting of a lone $T$ has no fresh block.

Here is the order for blocks at any one location, including the bottom. For a fresh block $U$ let $h(U)$ and $a(U)$ be the counts of $T$ and $F$ strictly to its right in its template. Number positive groups from left to right starting at 1, using 0 for the initial group. Let $g(U)$ be that number. Sort by **increasing** keys
$$
 K(U)=
 \begin{cases}
 (0,a(U),0,p,0) & h(U)=0,\\
 (h(U),k(s),b(s),p,-g(U)) & h(U)>0.
 \end{cases}                                                     \tag{1}
$$

Two features explain this choice.

* Within one template, later groups' fresh blocks come first. Indeed $h$ decreases weakly as one moves right. For equal positive $h$ the last field decides. Once $h=0$, each later group starts with $F$, decreasing $a$ strictly.
* If a boundary has a fresh block, its key is $(0,k(s),0,p,0)$. Blocks with a later $T$ remember the boundary's $k,b$ and priority. A successful comparison at the boundary will therefore also control collisions farther left.

The keys distinguish all competing blocks. Distinct templates never share a fresh letter. Two copies of one template reuse the same block for the same group at the same base. Thus the construction is simultaneous even for three or more templates.

**Example of the order.** In $T0FT0F$ the fresh blocks have group numbers $1,2,3,4$. Their keys in that order are $(1,1,1,p,-1)$, $(1,1,1,p,-2)$, $(0,1,0,p,0)$, $(0,0,0,p,0)$. At one mark they occur in the reverse order. Between different templates their positions depend on the whole suffix through (1).

## 4. Comparison lemma

Let $X,Y$ be realized answers of words $s,u$ with $\max X>\max Y$. Let $v$ be the word of the actual pattern **from $X$ to $Y$**, now treating $X$ as the input. Say an interval at $Y_i$ is hit if $(Y_{i-1},Y_i]$ contains a point of $X$, with the first interval unbounded to the left. A hit gives $T$ for equality at the right endpoint, $F$ otherwise. A miss gives zero.

**Lemma.**

* Within one template, $v<_L u$.
* For distinct templates the following bounds hold.

$$
            v\le_L u,\qquad C(v)\le C(u),\qquad C(v)\le C(s).
                                                               \tag{2}
$$

If the source template has earlier priority than the target template, then $C(v)<C(s)$.

The distinction is essential. Copies using identical slots can produce extra ties. The bounds in $C$ will only be used between distinct templates.

### 4.1 Two copies of one template

The final group of $X$ has later base than the final group of $Y$, since a shared base gives equal maxima. If there is no positive group, unequal maxima are impossible.

Work backwards. When the base of group $j$ of $X$ is later than that of group $j$ of $Y$, all internal symbols in that group of $Y$ are zero. Indeed an earlier group of $X$ visiting the same mark can contribute the mark itself, but its fresh points are after the entire fresh block of group $j$ by reverse order. Hence the starting symbol cannot increase either. In particular a fresh start cannot turn into a tie.

If the starting symbol stays the same, there is a hit strictly after the previous group's end in $Y$ from an earlier group in $X$. For $j>1$ this forces the preceding group of $X$ to have later base than its counterpart in $Y$. Equal bases would give the same endpoint and an earlier base would end too soon. At the first positive group the common initial list cannot supply the hit. A strict drop is therefore unavoidable.

### 4.2 Distinct templates and a count at the last tie

Now a tie is possible only at a mark. No fresh block of $X$ can meet two different hit intervals of $Y$. Its letters are consecutive and $Y$ cannot use any of them. For the same reason a block contributing to a hit cannot also supply a point beyond $\max Y$.

We will use the following count. Suppose the last $T$ of $X$ is matched to the last $T$ of $Y$, and all $k(u)$ subsequent $F$ starts of $Y$ are hit. They need separate fresh blocks of $X$ after that tie, plus one more for the strict maximum. Thus
$$
                       k(s)+b(s)\ge k(u)+1.                 \tag{3}
$$
If $k(s)=k(u)$, then $b(s)=1$ and every block after the tie is used for those hits or the maximum. If also $b(u)=1$, the boundary block of $X$ must lie **after** the boundary block of $Y$. The first of those hits, or the strict maximum if there are no more starts, lies beyond the end of that block of $Y$. At equal $k$ this forces $p_X>p_Y$ by (1). It follows in all cases of (3) that
$$
                   (k(s),b(s),p_X)>(k(u),b(u),p_Y).         \tag{4}
$$

### 4.3 The word cannot increase

Suppose that at the rightmost difference $v$ is larger than $u$. A fresh start cannot become tied. So a zero has turned into a hit. Only the first letter of a fresh block following a $T$, or the first letter of the initial block, can do this. Every other zero follows a consecutive fresh letter of $Y$.

This hit uses a fresh block $U$ of $X$ earlier than the indicated block $V$ of $Y$ at the same location. A hit just after a mark must be strictly above that mark. At the bottom only an initial block can contribute. All $T$ positions farther right in $Y$ were matched and all $F$ starts farther right were hit.

Consequently $h(U)\ge h(V)$. Strict inequality would place $U$ later. For equality there are two cases.

* If both counts are zero, the later $F$ starts in $Y$ and the extra maximum require $a(U)\ge a(V)+1$. The block $U$ was already spent on the unexpected hit. This again places $U$ later.
* If the counts are positive, the matched ties exhaust the remaining $T$ letters of $X$. In particular the last ties match. Equation (4) places $U$ later by the second line of (1).

Both cases contradict the hit. This proves $v\le_L u$.

### 4.4 The two bounds on $C$

**Target bound.** Every $T$ of $v$ is a $T$ of $u$. If any is lost we have $C(v)<C(u)$. Otherwise the boundaries agree. After the boundary the only possible new start is at the first letter of the boundary block of $Y$. Every other start must be one of the $k(u)$ old $F$ positions. If the new start occurs, at least one old start was lost by $v\le_L u$. Hence $k(v)\le k(u)$. In case of equality $b$ cannot increase. Indeed when $b(u)=0$ there is no position for a new start, so all $F$ positions must have been retained. This proves $C(v)\le C(u)$, including when neither word has a tie.

**Source bound.** Each $T$ of $v$ uses a distinct $T$ of $s$. If any $T$ of $s$ is unused, the first coordinate of $C$ drops. Suppose instead that every $T$ of $s$ is used. After the last matched tie, or from the bottom if there is none, the $k(v)$ fresh hits and the strict maximum use separate blocks. Thus
$$
                      k(v)+1\le k(s)+b(s).
$$
This yields $C(v)\le C(s)$. For equality we must have $k(v)=k(s)$ and $b(v)=b(s)=1$.

To check the priority assertion assume this equality. The first letter of $Y$ after the last matched tie, or its first letter if there is no match, is missed. The boundary block of $X$ must supply the first later hit or the maximum, since all blocks are needed. So that missed letter is **before** this block. It must belong to a fresh block of $Y$ at the very same location. Any later mark or its slots would be too large. This also works at the bottom since all marks are above the initial blocks.

Call that block $V$. If it has another $T$ to its right, (1) puts it later than the boundary block of $X$, a contradiction. Otherwise $V$ is the boundary block of $Y$. All $k(v)$ subsequent starts must come from the $k(u)$ subsequent $F$ positions. Thus $k(u)\ge k(v)=k(s)$. The only way for $V$ to be earlier in (1) is equality of these $k$ values and $p_Y<p_X$. This proves strict decrease for an earlier source and completes the lemma. $\square$

**Check on a tempting strengthening.** One cannot infer $C(s)=C(u)$ just from $C(v)=C(s)$ with arbitrary priorities. Take $s=00T0$ later than $u=0TT0$. Use the same last mark, and put the other mark of $Y$ before it. The initial block of $X$ is earlier than that of $Y$ by $h$, while the final block of $X$ is later by priority. This yields $v=F0T0$. Its cost agrees with $s$ even though $u$ has another tie. Only the one-way priority assertion is needed.

## 5. Choosing the answers

For each label $j$, choose a self arrow of least word in $L$ if there is one. Otherwise use the identity. Write $u_j$ for this word. The identity is the largest word of that length. A self arrow cannot have that word since it strictly lowers the maximum.

An option from $i$ to $j$ is an allowed pattern, or the identity when $i=j$. Retain only options of word $s$ satisfying
$$
                  s\le_L u_j,\qquad C(s)\le C(u_j).         \tag{5}
$$
Each chosen self option survives. Both tests depend on the **output** label. In particular different input arities are harmless.

Initially all labels are active. Process all pairs $(c,j)$ occurring as cost and output label of retained options, in increasing lexicographic order with any fixed order on labels.

1. If $j$ is no longer active, skip the pair.
2. For **every** active $i$ with a retained option of cost $c$ into $j$, select one such option as its answer and remove $i$ from the active set. Do this simultaneously, including $j$ itself if applicable.

Every label is handled by its own self step at the latest. No label has to be active forever. A label removed as a source may still occur in a previously chosen answer.

For each selected option retain the entire pattern, including the actual base positions in its input. Within each step use one template for each distinct output word, sharing slots even when input positions differ. Order their priorities by step, earlier steps first. Within a step put the template of word $u_j$ last if present. Order the others arbitrarily. Now construct the alphabet by (1).

### Proof of freeness

Suppose some answer of label $a$ points to an answer of label $b$. Let their steps be $P=(c,a)$ and $Q=(d,b)$, respectively. Let $v$ be the word of this arrow.

**Different steps.** The templates are distinct. Since the rule uses only the labels and joint order type, this arrow between auxiliary outputs supplies an option for the original input label $a$ with target $b$. By (2) that option is retained. Indeed its word and cost are bounded by those of the target, which satisfies (5).

* If $P<Q$, its cost is strictly less than $c$ by the priority assertion. Its step into $b$ was earlier than $P$. Both $a$ and $b$ were still active then, since they had to be active as targets at $P$ and $Q$. The algorithm would have removed $a$.
* If $Q<P$, its cost is at most $d$, so its step into $b$ was at or before $Q$. Again both labels were active and $a$ would have been removed, even if the cost is exactly $d$.

Either conclusion contradicts the use of $a$ at $P$. The reasoning includes $a=b$ at two distinct steps.

**Same step.** Here $a=b=j$. An arrow must have word at least $u_j$ by self minimality. Within a single template §4.1 gives a strictly smaller word. Between distinct templates the target must have word exactly $u_j$ by (2) and (5), and the arrow must have the same word. But that target template comes last within the step. The cost of the arrow must therefore be strictly below the common step cost, whereas its word makes its cost equal to that of the target. This is impossible. $\square$

### Pins, size and base theory

All responses use one pattern per input label. An increasing correspondence on the selected marks carries every used fresh letter to its counterpart in the same slot at the corresponding base. It fixes the initial blocks. A point below the first differing mark is either initial or at a common earlier base, so it is fixed in both directions. Restricting to the used letters proves the stated pinning condition.

There are at most $m$ templates as every one is used by at least one input label. Each needs at most $D$ initial points and at most $D$ slots at any one mark. This gives the bound in §1. The selection can be made directly from the finite list of allowed patterns without inspecting any tuples of marked letters. All loops, sorts and comparisons are elementary finite operations. Ordinary finite induction in PA suffices for the proof. The assertion here is a proof of the uniform principle itself, with no reflection or consistency premise. No formalization in a proof assistant has been made.

An empty label with maximum $-\infty$ can be fixed. Send every label pointing to it there and delete those labels together with it before solving the rest. No remaining label can point to that output.

## 6. Consequence for strict Star

For completeness, fix a word length $l$. On a finite board of words visit dates (largest letters) in increasing order, with the constant first at each date, then lexicographic order. Each word joins the first acceptable center of strictly earlier date which has not yet received a word of this date. If it cannot join, it becomes a center. Only centers can host. Acceptability is specified by joint order types, including repetitions.

Require the board to contain the cube on $n$ marks. For a selection of marks, start with its cube, add each seed's center counting itself if a center, then add each now present center's leaf, if any, at every now present date. Require these histories of equal-sized selections to agree by increasing renaming with the pins of §1, including words and matches.

A row $x$ is a word with all copies of its maximum blanked out. Write $x[h]$ for filling in date $h$, and $p(x)$ for its largest lower letter or $-\infty$. The strict rule allows only
$$
                 x[h]\to u[q],\qquad p(u)<p(x)<q<h.
$$
A row type records the locations of blanks and the order type, including repetitions, of the other entries. Use a label per row type and the increasing tuple of distinct lower letters. Both dates are above every lower letter. Thus the relation between rows is exactly a decreasing tuple relation. Use the theorem, with the constant row treated as empty.

For each nonfixed marked row $x$ admitting a later marked date, insert a private date $q_x$ immediately after $p(x)$ and before the next mark. Use a separate portion of the gap. For consistency with §7, put these dates before the tuple slots. Every lower letter of $f(x)$ is already strictly below $p(x)$. Within this portion order the dates by applicant priority at a common later date. Add $f(x)[q_x]$ as the only word at that date. Otherwise keep just the cube.

All added words and fixed marked copies are centers, since their rows lie in the free image and all other words take their assigned places. To verify this simultaneously, induct on play. A nonfixed $x[h]$ cannot take a date at or below $p(x)$. Every earlier private place in its gap has already been taken at $h$ by an earlier marked applicant with the same lower maximum, and the intended place is acceptable and still vacant. This proves the assertion.

The only additions to a selected cube are the private centers of the selected nonfixed rows that have a later selected date. Their inverse winners at later selected dates are the corresponding marked copies. A private date has only a center and supplies no leaves. The order within a gap depends on the defining rows, and any private date below a cut has all its defining lower marks below that cut. Together with §5 this proves agreement and pinning.

In particular the board uses at most $n^l+\sum_i\binom{n-1}{d_i}$ words for $n\ge1$, summing over nonempty row types. A private date is needed only for a row using marks other than the last. This bound concerns strict rules only.

## 7. A step into the equality cases

Now allow
$$
                         p(u)\le p(x)<q<h.                 \tag{6}
$$
The strict comparison with the date remains. No restrictions will be made on the strictly decreasing row arrows. For equal lower maxima write $x\rightsquigarrow u$ for the same-level row relation. Write $x\prec y$ for priority at a common later date, with the constant first. Call a row type eligible here if it has any outgoing same-level pattern.

**Corollary.** Suppose that for every eligible type we can choose a same-level pattern with host row $v_x$ such that either

* $x\preceq v_x$ at a common later date, or
* the type of $v_x$ has no outgoing same-level pattern.

Then Star for this rule has a uniform finite construction in PA. In particular the result permits arbitrary same-level arrows when every type with such an arrow also accepts a copy of itself. The alternatives concern just **one** available pattern per eligible type.

More generally, realize one chosen same-level pattern per eligible type by fixed ordered slots at the bottom and after the relevant marked letters. The only test needed for these choices is
$$
 p(y)=p(x),\quad y\prec x,\quad v_x\rightsquigarrow v_y
                    \quad\Longrightarrow\quad y\prec v_x
                                                               \tag{7}
$$
for all marked eligible rows $x,y$. This is a finite test on joint orders of at most $2(l-1)$ lower marks. Either alternative above implies it. For a further example, if $(a,p,h)$ accepts precisely $(b,p,q)$ with $b<a<p<q<h$ and there are no other arrows, use the same bottom letter for all $b$. The hosts are earlier than their applicants but cannot accept each other, so (7) still holds.

### Construction

Apply §§1–5 to the strictly decreasing row relation **restricted to the ineligible types**, allowing the empty row as before. Call the resulting map $f$. Retain the whole marked cube. Every eligible marked row $x$ with a later marked date gets a private host $v_x[q_x]$. Every ineligible such row with $f(x)\ne x$ gets a private host $f(x)[q_x]$. Ineligible fixed copies will be centers.

Use the following order in the gap after $p$, also interpreting $p=-\infty$ as the bottom.

1. Private dates for the eligible rows of lower maximum $p$, in applicant order.
2. Private dates for the nonfixed ineligible rows of that maximum, in applicant order.
3. All fresh slots for lower letters, keeping the two constructions' slots separate.

The equality choices use only marks at or below $p$ and slots **strictly below** $p$. Their largest lower letter is exactly $p$ when finite. The strict choices also fit before their own private date.

At an eligible private date $q_x$, in addition to its host put **one copy $y[q_x]$ of every earlier eligible row $y$ of this same lower maximum**. It will take its own earlier private center $v_y[q_y]$. At an ineligible private date include only the host. This completes the board.

### Verification of play

First check that an ineligible row occurring as a fixed marked center or a strict private host cannot take any eligible private center $v_x[q_x]$. Its lower maximum $r$ would have to satisfy
$$
                           p(x)\le r<q_x.
$$
Equality is impossible by ineligibility. Strict inequality is impossible because no available lower letter of the free image lies between $p(x)$ and $q_x$. This is why the private dates come before all fresh slots. The argument includes the bottom gap. Ineligible rows in the free image cannot take one another's centers by freeness and ineligibility.

At a marked date, handle words in their prescribed order. An eligible row finds every earlier private place of its own group already occupied by an earlier eligible applicant and takes its own. An ineligible moving row cannot use the eligible places of that gap because they would require a same-level arrow. The preceding strict places in its gap are taken, and its own is available. Neither kind of moving applicant can use any earlier gap or the date $p$ itself, by (6). Fixed marked centers were checked above.

At an eligible private date $q_x$, the only possible earlier places for the words there are the eligible places of this gap preceding $q_x$. Each inserted $y$ takes its own place since all still earlier ones have earlier winners. The host $v_x$ can like only places whose winners precede it by (7). In particular the host cannot coincide with such a $y$, since $y\rightsquigarrow v_y$ would force $y\prec y$. An induction through the applicants verifies these outcomes even if the host occurs before some of the inserted applicants. The ineligible private dates have already been checked. This verifies the entire play by date induction.

### Verification of histories

The selected cube activates exactly its own private centers for moving rows with a later selected date. Inverse lookup at marked dates returns selected copies of their owners. At an eligible private date $q_x$ the extra inverse lookups are exactly $y[q_x]$ for selected eligible centers from the same gap with $y\prec x$. No unselected owner's center is activated by these lookups. All other private dates have no leaves.

This description depends only on the input patterns, slot orders and comparisons of selected rows. A private date below a first difference is fixed, since all its indexing marks are below the cut. The extra lower letters have the slot pins of §5. The histories therefore agree with the required pins. $\square$

### Limits of this extension

Condition (7) can fail even when (6) holds. For example take two rows $A(p)[h]=(p,h)$ and $B(p)[h]=(h,p)$ accepting just each other's copies at the same lower maximum. Here $A\prec B$. With $x=B$ and $y=A$ we have $v_x=A$ and $v_y=B$, so (7) would require $A\prec A$. The proposed host coincides with a required earlier winner. Two-letter Star itself was already solved by [the earlier construction](background/star-histories-construction.md#3-a-finite-construction-with-arbitrary-competition-among-row-types). This is an obstruction to this particular recipe.

The other equality $p(x)=q$ permits applications at a marked date before **any** private date above that mark. A prescribed strict place can then lose its intended applicant. Neither this extension nor the decreasing-tuple construction addresses that boundary in general.

## 8. Checks and research decision

The accompanying [C++17 program](check-free-orders.cpp) enumerates every word of lengths 1 through the given bound, including words that could occur only with longer input arities. For every ordered pair it enumerates all interleavings of their used marks with all possible coincidences. It checks the mixed comparisons of §4 in both directions with distinct priorities and the internal comparison separately with shared slots. No enumeration of rules or restriction on the number of labels is used in the proof.

~~~sh
g++ -O3 -std=c++17 check-free-orders.cpp -o check
./check 6
~~~

| Maximum length | Words | Ordered placements | Within one template | Mixed strict-maximum comparisons |
|---:|---:|---:|---:|---:|
| 4 | 120 | 528,480 | 3,284 | 510,720 |
| 5 | 363 | 16,178,177 | 37,606 | 15,649,456 |
| 6 | 1,092 | 504,084,504 | 437,422 | 487,905,600 |

There were 204,957 mixed comparisons through length six with $C(v)=C(s)$. The source had later priority in every one. The code tests the local lemma. The selection proof, pinning argument and Star constructions are mathematical arguments outside that computation.

**A direct check on §7.** The separate [Python control](check-mixed-star.py) uses triples, $a<p<h$, and five types
$$
 A=(p,h,h),\quad B=(h,p,h),\quad C=(a,p,h),\quad D=(a,h,p),\quad E=(h,h,p).
$$
Only (6) is allowed. Types $A,B,C$ accept all three of these types at equal lower maximum and use their own copies. Type $D$ accepts $E$ with lower maximum strictly between $a$ and $p$. It uses a fresh letter just above $a$ after the private dates there. Type $E$ accepts $A$ at a strictly smaller lower maximum. All other possibilities are disallowed.

~~~sh
python3 -I check-mixed-star.py
~~~

The program plays the actual greedy game independently of the intended assignments and checks every pair of equally large nonempty selections for 3 through 8 marks. At eight marks it verified all 252 matches on 652 words and all 6,307 pairs of selections. Moving the fresh slots ahead of the private dates changes 77 parent assignments at eight marks. This last control tests the proposed play, without claiming that every construction in the other order would fail.

**Relation to the earlier conjecture.** This proves the intended two-label existence conclusion in all arities and settles the analogous existence problem for all finite label sets. Whether the [old binary-weight elimination procedure](background/free-patterns.md#6-two-labels-through-arity-five) always succeeds in at most $d$ passes remains separate. The new construction can choose a different self pattern. For example $00T$ is smaller than $T0F$ by binary weight and larger in $L$.

**Comparison.** The nearest prior work found remains [H. Friedman, *Order Invariant Graphs and Finite Incompleteness*, §§1–3](https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=3) and [*Finite functions and the necessary use of large cardinals*, Lemmas 5.33–5.34](https://arxiv.org/pdf/math/9811187#page=51). Enlarging the set of requests to include combinations of earlier answers can require repeated reduction. The finite list of source labels in §5 is exhausted once, and new letters never become inputs to this selection algorithm. The construction does not provide that stronger closure. The comparison and archive checks establish no priority claim.

**Decision.** Redirect away from the entire strict case and the solved family in §7. The first open construction problem here is to remove (7) while retaining $p(x)<q$. The old two-letter example suggests allowing a row to host once before it acquires a place. The harder question is how to do so with many lower coordinates without changing low letters when later marks move. Keep the separate $p(x)=q$ competition in view. The remaining general Star question has no lower bound against ZFC from this investigation.
