> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/Vopenka-greedy-words.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped, one reference restated. Not peer reviewed.

# Greedy words and Vopěnka cardinals

28 December 2026 · Research draft · Paper arguments only

**The idea.** Can you move a whole interval of letters past itself without changing which words a greedy algorithm keeps? The move must be a row of the same table the algorithm reads. A single outside letter can stay fixed at the front of the word.

Try the two-interval case first. I get an upper proof from two Vopěnka cardinals and a draft lower proof giving consistency of one. Allowing an arbitrary finite number of intervals removes the one-cardinal difference at the level of consistency of a scheme. The main points needing independent review are the reverse construction in §§5–8 and its proposed arithmetic formalization in §9. No Lean verification or priority claim.

## 1. The finite question

An alphabet is a finite linearly ordered set with a partial product. Each row $x\mapsto ax$ is strictly increasing on its domain, with inputs and outputs strictly below $a$. It copies the table on its domain. For $x,y,z$ in the domain of row $a$ require

$$
xy=z\quad\Longleftrightarrow\quad (ax)(ay)=az.
$$

An equation with a missing product is false. In particular this is a partial form of left distributivity.

Choose a word length $d\ge2$. For comparison only, append the extra letter $w_{d+1}=w_{d-1}w_d$. It can be missing. A pattern is a subset of $[d+1]\times[d+1]$, with 1-based positions. A word $w$ matches a word $v$ on a pattern if $w_s=v_t$ for every listed $(s,t)$, with both letters present. Patterns may reuse positions.

Given a finite list of patterns, scan a dictionary $D$ of length-$d$ words in increasing lexicographic order. Assign each word $w$ to the **first** earlier kept word $v$ that it matches on some listed pattern. If there is none, keep $w$ and assign it to itself. Write $r(w)$ for the assignment.

**$\mathsf{GW}_m$.** For every $d$, every pattern list and every $n\ge 2$, can we choose an alphabet split into $m$ consecutive nonempty intervals, a dictionary and nested subsets of letters

$$
X_0\subseteq\cdots\subseteq X_n,\qquad X_n^d\subseteq D,
$$

satisfying these three requirements?

1. Put the first letter of each interval in $X_0$. In each interval $I$ the maxima $b_i=\max(X_i\cap I)$ increase strictly with $i$.
2. For $i<n$, $X_{i+1}$ contains all defined products of two letters from $X_i$ and the letters of $r(w)$ for $w\in X_i^d$.
3. In every interval $I$, for $0\le i<j<n$, some letter $a\in X_{j+1}$ has a row mapping $S=X_{n-1}\cap(-\infty,b_j]$ into $X_n$, fixing every letter of $S$ below $b_i$, with
   $$
   b_j<ab_i\le ab_j,\qquad ab_j\in I.
   $$
   On words over $S$, applying this row letter by letter preserves being kept in both directions. **The same test applies when the first position instead holds any one letter from $X_{i-1}$, left unchanged.** Take $X_{-1}=\varnothing$.

Only the original $d$ letters move. Recompute the extra comparison letter. Every tested word and its image belongs to $X_n^d$. The pattern list is given before any alphabet is chosen. There is one greedy scan. The dictionary can contain additional words outside $X_n^d$.

### Why two intervals?

In the top interval the earlier letters are already fixed. In a lower interval we may keep a higher letter $z$ at the front while moving the rest. For fixed $z$, kept words starting with $z$ give a relation on lower letters. A single row must work for all tuples at once. This is where the lower proof gets arbitrary subsets in the Vopěnka test. The deletion in §10 tests exactly this point.

## 2. A checked example

Let $5$ have the row $0,1,2\mapsto0,3,4$. Use $d=2$ and the single pattern $\{(1,2),(2,1),(3,1)\}$. It blocks $(x,y)$ by the reversed pair when $xy=y$ and the reversed pair was kept earlier. In the full dictionary $(5,0)$ is blocked by $(0,5)$, whereas $(5,1)$ is kept.

For the entire example with $n=3$, use the two intervals $[0,19]$ and $[20,39]$. In each take initial segments ending at offsets $1,2,6,19$ for the four $X_i$. Use the full dictionary and the pattern above.

Do the following at both offsets $z=0,20$. For each row in the table use all $x\in X_2$ up to $z+t$ as inputs. Fix $x<z+c$ and otherwise return $x+s-c$.

| Row name | $c$ | $t$ | $s$ |
|---|---:|---:|---:|
| $z+5$ | 1 | 2 | 3 |
| $z+18$ | 1 | 6 | 7 |
| $z+19$ | 2 | 6 | 13 |

For each of the last two rows $f$, put a copy of row $z+5$ at $f(z+5)$, with just the pairs $(f(x),f(y))$ for graph pairs $(x,y)$ of row $z+5$. Leave everything else undefined. For instance row 11 has $0\mapsto0,7\mapsto9,8\mapsto10$. The finite check verifies the row laws, all six jumps, and 1,553 kept pairs out of 1,600. It even allows earlier fixed letters in either position.

## 3. Claims and size bound

Let $T_m$ be ZFC plus at least $m$ Vopěnka cardinals, $T_0=\mathrm{ZFC}$, and $T_{\rm fin}=\bigcup_{m<\omega}T_m$ with separate axioms for each numeral. Use the inaccessible, set-sized definition, with arbitrary families of structures. Write $\mathsf{GW}_{\rm all}=\forall m\ge1\ \mathsf{GW}_m$.

My paper arguments give the following bounds in ordinary metamathematics.

$$
 T_m\vdash \mathsf{GW}_m,\qquad
 \mathrm{ZFC}\vdash \big(\mathsf{GW}_m\Rightarrow \operatorname{Con}(T_{m-1})\big)
 \qquad(m\ge1).
$$

The proposed diagonal calibration is

$$
 \mathsf{GW}_{\rm all}\quad\longleftrightarrow\quad\operatorname{Con}(T_{\rm fin}).
$$

The draft argument over ZFC and proposed refinement to PA are distinguished in §9. The lower conclusions concern consistency. In particular no actual Vopěnka cardinal in the ambient universe is inferred from $\mathsf{GW}_2$.

**Thinning.** There is a primitive recursive size bound. Fix a witness and designate one row for each jump. Keep the minima and stage-zero maxima in $Y_0$. Form $Y_{i+1}\subseteq X_{i+1}$ by retaining $Y_i$, the next maxima, products and assigned words on $Y_i$, and the $mi$ designated rows for second index $i$. At the last step also keep every required image of $Y_{n-1}$ under every designated jump. A bound for $|Y_i|$ is

$$
s_0=2m,\qquad s_{i+1}=s_i+m+s_i^2+d s_i^d+mi+mn^2s_i .
$$

Keep just $Y_n^d$ and the original representatives of its words. A representative is never blocked by another original representative. Every retained nonrepresentative still has its first blocker. Induction in scan order preserves the assignment. Retain also the letters and defined comparison letters of these words, giving at most $s_n+2(d+1)s_n^d$ letters in all. Take the induced multiplication graph. The copying law is hereditary because it tests triples. All comparisons in the shortened dictionary are unchanged. The least letter of each interval is still present. Nothing asks that new peripheral letters enter $Y_n$. This proves the bound by elementary finite reasoning and yields a $\Pi^0_1$ presentation, even for the diagonal question.

## 4. Upper proof

Use Hamkins [Theorem 8](https://arxiv.org/pdf/1606.03778#page=7), or Brooke-Taylor [Proposition 7](https://arxiv.org/pdf/1003.4707#page=3). For every predicate on $V_\delta$ at a Vopěnka cardinal $\delta$, unboundedly many critical points have embeddings preserving the predicate, with the critical image past an arbitrarily prescribed source height below $\delta$. Unboundedness also follows by including a named bound.

Let $\delta_1<\cdots<\delta_m=\lambda$ be Vopěnka cardinals. Use the ordinals below $\lambda$ with intervals cut at the smaller cardinals. Build a single partial table.

* List each increasing map $f:t+1\to\lambda$ for $t<\lambda$ at a distinct row name $a$ above $t$ and its range. Inaccessibility gives $\lambda$ maps and enough room, by choosing fresh names in succession.
* In order of row name, admit its proposed map if it copies all product triples on its domain. Otherwise leave that row empty. This is a recursion because all inputs and outputs are below the name. The result of each test is permanent.

Run the greedy algorithm on **all** of $\lambda^d$ by transfinite recursion in lexicographic order. Write $K$ for the kept words.

Suppose $X_{i-1}$ has already been chosen, taking it empty at the start. In each interval ending at $\delta$, code as a predicate on $V_\delta$ the table graph and $K$ on letters below $\delta$, together with the sections of $K$ obtained by fixing position one to any previously chosen letter at or above $\delta$. Use separate finite tags for the sections. Take $b_i$ in that interval extendible for this predicate, above all letters below $\delta$ chosen so far.

More explicitly, choose $b_j$ **after** putting into a provisional $X_j$ all products, representatives and row names required from the preceding step. At stage zero include the interval minima. Enlarge this provisional set by just the new maxima. It is finite.

For every $i<j$ in an interval, apply the extendibility of $b_i$ to a source height sufficiently above $b_j$ to handle tuples and tags. The restriction $f$ of the embedding to $b_j+1$ has all values below $\delta$, fixes everything below $b_i$ and sends $b_i$ above $b_j$. It preserves table triples and the indicated sections. Its designated row was therefore accepted in the recursion, even if the name lies much higher. Include the name in $X_{j+1}$. At the final step include the required jump images of $X_{n-1}$ before choosing the last maxima.

Later small letters are covered because the row already acts on the **whole** ordinal prefix. Finally keep $X_n^d$ and its representatives, and restrict the table as in §3. This uses one Vopěnka cardinal per interval, uniformly in the word length and number of stages.

## 5. Reverse direction, from words to computations

This section gives the proof device I would check first. It is used to choose one adverse pattern list. None of the following states, codes or predicates is specified as an input or a certificate in §1.

### A fixed list and arbitrarily tall witnesses

Fix the number of intervals and a list for now. Take witnesses of unbounded height. In a nonprincipal ultraproduct take the union $L$ of the stages with standard indices. In detail, first take the product of each fixed $X_i$ modulo the ultrafilter, ignoring finitely many heights where it is missing. Then take the increasing union inside the ambient ultraproduct. Keep the induced order, product graph $J$ and kept-word relation $K$.

Every word over $L$ belongs to the dictionary in the product. Each defined product on $L$ and each word's first representative belong to the union, by the one-step condition. Thus a word lies in $K$ exactly when there is no lexicographically earlier matching word in $K$. If it is outside $K$, there is a **least** such word in $L$. This conclusion uses the chosen first representative. The order of $L$ need not be well-founded.

In each interval the increasing maxima at the standard stages are cofinal, with no last one. The first letter of each interval is still present. For a maximum $c=b_i$ and any $t\ge c$ in the same interval, choose a standard $j>i$ with $b_j\ge t$. The designated row name at stage $j+1$ belongs to $L$. Its row acts on *all* letters of $L$ through $t$, by the test at $X_{n-1}$ in the finite witnesses. It fixes everything below $c$, carries $c$ past $t$, and preserves $K$ on these inputs. It also preserves $K$ with any single previous parameter at position one. In particular, for any parameter $z\in L$ and any proposed lower bound in the interval, we can choose $i$ large enough to accommodate both, **before** $t$ is given.

### What coordinate matches can do

For a fixed finite list of first-order tests in $<,J$ we can arrange that kept status computes their truth. We can include a finite succession of recursively defined relations, each given by a first-order formula making recursive calls only at a strictly smaller letter. A defining equation is obtained even in an ill-founded order. Existence of least counterexamples will give the particular inductions needed below.

Here are implementation details of this assertion. Use words with registers, in order,

$$
(z,\ \text{tags},\ \text{phase},\ \text{stage},\ \text{gate},\
 \text{comparison},\ \text{flag},\ \text{data},\ u,v).
$$

The extra coordinate is $uv$. Use any sufficiently long increasing tuple of distinct low letters as tags. The same tuple is copied unchanged along every match. Phase, gate and flag values are chosen from these tags. The first slot $z$ is available as a parameter. All ordinary tests set it to the least tag. Fill unused slots by the least tag. There are arbitrarily many low letters available by passing to a sufficiently late maximum of the bottom interval.

A transition from a word to a prospective earlier word is one pattern. An unchanged register is copied by matching the corresponding positions. A target register can be set from any source register, including a tag. To check a source register equals a specified tag, match both to the unchanged target tag position. Thus a transition can be gated by the source state. All ordinary outgoing patterns require the active flag. Terminals carry a different, higher flag and have no outgoing transitions. The comparison coordinate of the appended product is ignored unless explicitly used.

* A state is kept precisely when none of its allowed earlier successors is kept. This computes NOR. Use two successive negations to pass a truth value unaltered. Negation and finite disjunction suffice for the Boolean gates.
* An existential variable is introduced by leaving a single target data register free, copying all required old data. Branch to its test, then negate the NOR result. There is one successor per candidate, ordered by that register, with all other registers fixed. At the branching state the least matching kept word therefore gives the **least** successful witness. Include such branching states for every least-witness and least-counterexample test used below.
* For equality, constrain two sources to a common target slot of an earlier terminal. For a product test $xy=w$, force the terminal's last two ordinary letters to $x,y$ and match $w$ to its extra letter. In both cases the edge exists exactly on truth, so add a negation to obtain the desired sign.
* For $x<y$, enter a special gate with comparison register $y$. Its test copies the same gate, replaces the comparison register by $x$ and raises the flag to terminal. The result is earlier exactly when $x<y$. Again correct the sign.
* Ordinary edges go to a lower gate with phase and stage unchanged. Earlier relations are called by decreasing phase. Calls to the same recursive relation reset the gate to a higher root gate and change the stage to the requested index. The lexicographic test allows the edge precisely at a strictly smaller index. This implements guarded recursion, with an unpermitted positive reference evaluated as false. Multiple outputs at one stage can be assigned ordered gates, with only the specified dependencies. The stage of a nonrecursive final query is fixed.

Atoms using $z$ can copy it into data during evaluation. At the **root** it need occur only in position one. Each transition fixes every relevant target register except the one intended existential choice. Distinct tags and active flags prevent spurious transitions on the states reached from a correctly formatted root. An earlier successor whose truth is required as a positive input is reached through two negations. A finite circuit gives a finite pattern list. Registers introduced by a variable-binding gate can be copied to comparison and argument slots in a following deterministic step.

Consequently preservation of the root words gives preservation of every requested test on the moved arguments. Evaluation of the test can use letters anywhere in $L$. The argument does not require that an entire computation trace be transported.

### The compactness step

Use a common first-order language for $L,<,J$, a pairing graph $P$, an active predicate $A$, a membership relation $E$, and constants for interval starts. In auxiliary vocabulary mark cofinal sets of critical letters. The marks are **excluded** from the formulas to be reflected or coded. In the ordinary formulas use just $<,J,P,A,E$ and parameters. Interval starts used as parameters must be moved or fixed like any other parameters.

Ask for least elements of all nonempty definable subclasses of $L$, and the following schemes.

1. At every marked $c$ in the last interval and every $t\ge c$, a single row through $t$ fixes the part below $c$, sends $c$ past $t$, and preserves any specified finite list of ordinary formulas on arguments through $t$.
2. In every lower interval, given $z$ and a bound there, there is a critical $c$ above the bound with such rows for every $t$ from $c$ to the end of that interval. The images stay below its upper boundary. The formulas may also use $z$ unchanged.
3. The structural and bounded coding assertions of §6 hold.

Only finitely many requests are needed at once. Compile the corresponding tests and their auxiliary computations as above, then discard the initial maxima below the tag block. For the top marks choose a common tail for all the finitely many formulas. For the lower intervals pass the particular parameter at slot one. Sections 6–7 detail why the coding assertions can be met for any finite fragment. Ordinary first-order compactness then supplies one structure for all these schemes. A row can depend on the finite list. No simultaneous elementary map for every formula of the expanded language is assumed.

## 6. Building the bounded coding assertions

The desired end result is a class of active letters $A$, with $E(x,y)$ implying $x,y\in A$ and $x<y$, distinct active letters having different member sets. Every bounded definable subclass of $A$ must be the member set of an active letter. We also want an increasing correspondence between letters and internal ordinals. This construction explains why those conclusions follow for the particular adverse patterns.

### Pair indices

Order pairs by maximum, then lexicographically, denoting this order by $\triangleleft$. Compute $P(a,b,c)$ at stage $c$ by requiring that the pairs occurring at indices $w<c$ are exactly the strict predecessors of $(a,b)$, and that every $w<c$ is occupied. These are first-order tests with strictly earlier recursive references.

Through any index $c$, the graph is an isomorphism of an initial segment of indices onto an initial segment of pairs, allowing a tail of unused indices. Indeed the union of the earlier graphs has this property if each earlier one does. A new pair is possible precisely when all prior indices are occupied and their range is the strict initial segment below that pair. This local induction is legitimate by including a query for the least $c$ where the asserted isomorphism property fails.

For totality suppose there is a least missing pair, found by minimizing maximum, then first and second coordinates using three queries. Choose a top mark $\mu$ above both coordinates. Each predecessor's unique index is below $\mu$. Otherwise a jump through it would preserve $P$ while fixing the pair and moving its index. All occupied indices correspond to predecessors by initiality, so $\mu$ is unused. The least unused index would now have exactly the required earlier graph, a contradiction. Write $p(a,b)$ for the unique index. We only need totality in the direction from pairs to indices. Uniqueness also gives inverse closure at every sufficiently late top mark. An index below the mark cannot have a component at or above it, by applying a jump through both components.

Write $0$ for the first letter. The reserved indices $o(r)=p(r,0)$ form a strictly increasing cofinal family. For cofinality take a mark above any given bound and use inverse closure with $r$ at or above that mark.

### Activating sets

In a new recursion at stage $\alpha$ form a possible set of earlier active letters. At a reserved index $o(r)$ always activate the index and give it exactly the members $o(s)$ for $s<r$.

For a finite list of bounded coding requests, use distinct instructions with parameters. At an unreserved index $\alpha=p(t,z)$, decode $z$ by iterated pairing as an instruction, a bound $b$ and its parameters. For example take $z=p(\ell,\mathrm{payload})$ with distinct nonzero tag letters $\ell$, choosing tags so $z\ne0$. Apart from the padding $t$, require the data used by the instruction below $\alpha$, and the parameters below $b<\alpha$. Ignore invalid instructions. The candidate for a formula $\phi$ is

$$
B=\{x<b:A(x)\text{ and }\phi^{<b}(x,\vec q)\}.
$$

Here every quantified letter ranges below $b$. Use relational formulas, so all $A,E$ references are to already completed stages. An arbitrary fixed payload occurs at arbitrarily high indices $p(t,z)$ by inverse closure at top marks.

Skip a candidate if it is a downward closed subset of the reserved indices containing no other letters, or if it duplicates an earlier active row. Otherwise activate $\alpha$ with exactly $B$ as members. Duplicate tests compare the whole earlier row, including any extra elements outside $B$. The reserved-index test uses the already computed $P$ and order. All these instructions are fixed first-order computations at $\alpha$ using earlier $A,E$. Set all other membership bits to false. The reserved rows are distinct and exhaust all bounded initial segments of the reserved indices, by cofinality and a least missing index query. Hence neither exclusion loses any candidate. The resulting relation is extensional on active letters and membership strictly lowers the letter.

### From bounded evaluations to global definitions

For each requested $\phi$, include its subformulas and the auxiliary queries for least existential witnesses. Any sufficiently late top mark $b$ reflects this finite family. Indeed for parameters below $b$, a least witness at or above $b$ could be moved while preserving the formula defining it uniquely, which is impossible. This argument includes the least-witness formula itself in the list of preserved tests. Ordinary induction on the finite syntax gives agreement of the restriction below $b$ with the full order for the original formulas.

If a globally defined subclass of active letters is bounded, choose such a $b$ above its bound and parameters, and run its instruction at a later index. It gives exactly the desired subclass. The additional queries are just evaluated after the hierarchy. No need to add new coding instructions for the auxiliary queries in the same fragment. This establishes finite satisfiability of the required bounded coding scheme.

In particular the compactness structure can have an increasing, cofinal $o$ with $o(r)$ active and its members exactly the $o(s)$ for $s<r$. All this is expressed by first-order axioms using $P$. The formula list and the interpretation of the auxiliary states are used only to prove finite satisfiability.

## 7. The set universe and internal maps

Work in the resulting structure. Let $M=(A,E)$. Its variables range over active codes. All definability below allows parameters. At any top mark $c$, values of ordinary definable functions with arguments below $c$ lie below $c$ by the uniqueness argument. This applies also to intermediate codes in a fixed definition.

* **Basic sets.** Empty set, pairing, union and separation use bounded coding. A member of a member of $x$ is below $x$. Extensionality was built in. Foundation follows by taking the least member of a nonempty set.
* **Collection and Replacement.** Choose a top mark above the given set and parameters. The least witnesses for its members are all below that mark. Code their image by bounded coding. This works for ordinary formulas on the full letter structure restricted to active arguments.
* **Power Set.** Choose a top mark $c>x$. If an active $y\subseteq_M x$ were at or above $c$, use a jump through $y$ preserving subset and membership. Its image is still a subset of $x$. Every possible member is below $c$ and fixed. Thus the two subsets have exactly the same members, contradicting extensionality. All subsets are therefore below $c$ and can be collected.
* **Infinity and Choice.** For a top mark above the empty set, the active letters below it form a coded set closed under $x\mapsto x\cup\{x\}$. Least-member selection and Replacement give choice functions.

This yields ZFC in $M$. The reserved codes are exactly its ordinals. Each is transitive with transitive members and linearly ordered by membership, hence an ordinal. If some ordinal were unreserved, take the least such active code. Its members form a bounded initial segment of reserved codes, so extensionality rules it out. Thus $o:L\to\mathrm{Ord}^M$ is an order isomorphism even if the model is externally ill-founded.

A crucial point is that a row has a **name** $a$ in $L$. For any $t$ on which the row acts throughout the prefix, its action in ordinal coordinates has the graph

$$
\{\,\langle o(x),o(y)\rangle^M:x\le t,\ J(a,x,y)\,\}.
$$

This graph is a set of $M$. Choose a top mark above $a,t$. Row values lie below the row name, and the codes for $o$ and internal ordered pairs are bounded by closure there. Apply bounded coding. Merely finding external order injections would not justify this step.

## 8. Recovering each interior Vopěnka cardinal

Let $h$ be the first letter of the next interval and put $\delta=o(h)$. I claim $M$ sees the following statement.

> For every $R\subseteq\delta^5$ there are unboundedly many $\gamma<\delta$ such that for every $\gamma\le\beta<\delta$ there is a strictly increasing $g:\beta+1\to\delta$ fixing everything below $\gamma$, with $g(\gamma)>\beta$, preserving $R$ in both directions on its domain.

To see this, use the **one** root test on five letters whose truth means that their $o$-images form a tuple in the set coded by the first letter $z$. Give it the actual code for $R$. All quantifiers in this test may use the entire order. The root needs only $z$, low tags and the five arguments. Above the tags and any desired bound choose an inner critical letter accommodating $z$. For each requested endpoint use its row. Section 7 turns it into a set map in $M$. Because the lower interval is cofinal below $h$ and the domain tested includes every preceding interval, this gives the assertion with the indicated quantifier order. The active codes of the ordinals being queried need not themselves lie below $h$.

Here is an internal ZFC verification that the assertion suffices.

1. Using the successor relation, a nonzero critical point cannot be a successor. There must be cofinally many such limits, excluding $\omega$ and smaller ordinals. If $f:\xi\to\delta$ is cofinal with $\xi<\delta$, code its graph. Take $\gamma>\xi$ and $\beta=f(i)\ge\gamma$. Preservation forces $g(\beta)=f(i)=\beta$, a contradiction. Thus $\delta$ is a regular uncountable cardinal. If $\xi<\delta$ and there is an injection $\delta\to\mathcal P(\xi)$, code the membership bits. Taking $\gamma>\xi$ and $\beta=\gamma$ gives the same subset at $\gamma$ and $g(\gamma)$. Thus $\delta$ is strongly inaccessible.
2. Enumerate $V_\delta$ bijectively by $\delta$. Given any $\delta$-sized family of structures there with a common small language, use one $R$ to code a finite list of relations on indices. Include the family, the carrier relation, valid finite tuples, lengths, evaluation, and satisfaction of a formula at a tuple in a structure. The first coordinate can tag the relation, with repeated or zero padding. Use ordinary natural indices for positions and lengths. All these relations have arity at most four before tagging.
3. Choose $\gamma$ above tags, $\omega$ and all formula indices. Pick a family member with index at least $\gamma$. Choose $\beta$ bounding that index, all indices of its elements and all its finite assignment tuples. This uses regularity and the size of the structure. Then its image is a different family member. Evaluation and length show that assignments move entrywise. Satisfaction gives an elementary embedding by restricting the map to the carrier and decoding. This argument takes place in $M$, including its own notion of finite formulas and assignments.

The successive interval starts give $m-1$ distinct Vopěnka cardinals. In particular $\mathsf{GW}_1$ already yields a model of ZFC by the earlier argument, and $\mathsf{GW}_2$ reaches the consistency of a **set-sized** Vopěnka cardinal. For $m=1$ an arbitrary tail of the only interval supplies the low tags and top marks.

## 9. Diagonal calibration and formalization

**In ordinary ZFC metamathematics.** For the forward implication, use §8 at $m+1$ to obtain consistency of $T_m$. Every proof in $T_{\rm fin}$ uses only a bounded number of the axioms. The argument is uniform. One way to carry it out is to fix the countable list of ordinary formulas, use finite satisfiability and completeness, and parameterize the interval constants and the finitely many boundary assertions by $m$. No uniform choice of a well-founded model of any $T_m$ is needed.

Conversely, $T_{\rm fin}$ proves every fixed interval-count assertion by §4. If some finite instance failed, the primitive recursive search of §3 could be verified in arithmetic to refute that instance. So consistency suffices. The formal uniformity here uses a fixed proof from the existence of a sequence of $m$ Vopěnka cardinals, then inserts the numeral axiom. One does not infer $\Sigma_1$ soundness from consistency.

**Proposed PA refinement.** The upper-to-consistency direction uses only the uniform proof template just described and verification of a closed bounded computation. For the other direction, the intended elimination of ultraproducts and compactness is as follows.

* Given a contradiction proof, translate the finitely many set axioms used and the proof of the ordinal criterion into the ordinary letter language. The proof in §§7–8 uses finitely many instances of least selection, bounded coding and jump preservation. In particular it uses one relation parameter for the whole five-place relation, with no enumeration of its members in the translation.
* For that finite list build the one pattern list in §§5–6. First work in the intermediate language of a linear order with $J,K$ and markers. Its useful axioms have a universal form after naming first blockers, products when defined, a later mark, and a row witnessing a jump. At this point the greedy and jump tests use only finite tuples. The calculations of §§5–6 are finite first-order proofs from these axioms.
* Apply first-order cut elimination or Herbrand expansion to a purported contradiction in this latter theory. Only ground terms of bounded nesting depth must be evaluated. Choose the tag tuple low. Choose each next mark above the stage of its bound and any frozen parameter. Use the first sufficiently late maximum in the requested interval. For an endpoint use a later maximum covering it and take the corresponding designated row. Each of these choices costs a bounded number of stages. Products and blockers cost one. Partial functions off their required domain may have a fixed default. The final test on $X_{n-1}$ covers later arguments to previously chosen rows. All comparisons involving the least blocker are true on the ground tuples, since they hold against the whole finite dictionary. Take $n$ larger than this finite depth budget.

This last paragraph is a formalization plan. In particular the uniform generation of proof codes with auxiliary marker choices needs a separate audit before treating the PA equivalence as established. The ordinary compactness argument does not depend on that step.

## 10. Attempts to break or simplify the result

**Delete the fixed outside letter.** One Vopěnka cardinal $\lambda$ now works for *every* finite number of intervals. Form the global table and greedy set at $\lambda$ as before. Take the unbounded set $C$ of critical points for the single predicate coding both. For each $c\in C$ and $c\le t<\lambda$ choose one preserving jump through $t$ and record an upper bound on its range and row name. There is a club of closure points for this binary bound function which are also limit points of $C$. Choose the interior boundaries there. Every interval now has unboundedly many available critical points, and the chosen jumps below the boundary stay below it. The remaining sampling proof works unchanged. Thus the proposed lower bound would separate even the two-interval case from the version without that one fixed position, assuming consistency of $T_1$.

**Delete the jumping requirement.** Use an empty table. To handle arbitrary assignment rules, first scan the full dictionary on $m$ copies of $\omega$ in succession, with the empty table. From any finite set take its representatives, then choose larger maxima in each interval. Repeat finitely often and restrict to the resulting words and their representatives as in §3. This is an ordinary well-order argument in ZFC. No new layer of set-theoretic correctness is needed.

**Delete the row copying equations.** The lower argument still works. It uses the name of a row and its action on the greedy outcome, rather than all the equations. Thus the strength cannot yet be attributed to partial left distributivity alone. The upper construction supplies it free of charge. A single row can only act on earlier letters, and $aa$ is always missing. There is no classical one-generator successor rule.

**LT comparison.** A huge cardinal gives unboundedly many Vopěnka cardinals below it. For example [Poveda, Lemma 2.10 in this version](https://scholar.harvard.edu/sites/scholar.harvard.edu/files/apoveda/files/c_n_supercompacts_29.pdf#page=6) gives Vopěnkaness at the critical point already under almost hugeness. In the huge ultrapower the critical point is still Vopěnka by agreement through its power sets, so elementarity reflects such points above every previous bound below it. Thus even the diagonal upper proof is available in the theory with the finite huge scheme. By [Hu, Theorem A](https://hexagonmath.org/pdf/2612.03816v1), that theory cannot prove LT if consistent, and LT gives its arithmetic reflection over PA. This rules out the PA implication $\mathsf{GW}_{\rm all}\Rightarrow\mathrm{LT}$ under that consistency assumption. No proposed lower bound is needed for this comparison.

**The model-fragment concern.** The witnesses have an ordinary independently computed greedy assignment, with no truth tables or requested answers to formulas. The deletion above is easy. There is still a real concern. The two-sided matching patterns can implement circuits, and the next-stage bound on representatives supplies least witnesses when a specially designed pattern list is used. The witness can also choose peripheral dictionary words. I would keep the question as a candidate while flagging this objection, and would not call it as clean as the Laver period problem. A good next test is to restrict the family of patterns to ones chosen for an independent combinatorial reason. Simply writing out the compiled list would not answer this objection.

### Does the pattern list have to grow with the consistency strength?

There is a useful stronger consequence of the draft. In ordinary metamathematics, a **single** length and list should suffice for the diagonal lower bound. This is an existence argument, not a claim to have a short explicit list.

Take a fixed finite part $Q$ of ZFC sufficient for the proof of the ordinal criterion in §8 and the following uniform facts. At an inaccessible $\theta$, the set $V_\theta$ exists, has a satisfaction relation with the Tarski clauses, satisfies ZFC in its single coded sense, and computes Vopěnkaness correctly below $\theta$. For the last fact, all families at a smaller cardinal and all embeddings in question have bounded rank below the inaccessible. All these facts are theorems of ZFC with fixed finite proofs. Include enough arithmetic and elementary set construction for the usual standard numerals, syntax operations, tuples and relativization.

The proof of $Q$ in §7 and the translation of the five-place criterion at an arbitrary boundary use just a finite part of the auxiliary schemes. Use §5–6 for that finite part. The test on the relation code is the same at every boundary. The schemes involving the position of a boundary just specify where to use the resulting moves. They do not add instructions. In particular the tags, length and patterns are independent of the number of boundaries. Finite satisfiability now needs only arbitrarily tall witnesses at this one list, for each number of intervals.

One can make the last step by compactness on the set-theory side. Ask for $Q$, a named inaccessible $\theta$ satisfying the uniform conclusions above, and an increasing sequence of named Vopěnka cardinals below it, with one constant for each standard index. Every finite part is supplied by sufficiently many interior boundaries, using the last one for $\theta$. In a model of this theory, the set denoted by $V_\theta$ with its inherited membership is externally a model of $T_{\rm fin}$. For each standard formula, external induction on that formula agrees with its internal satisfaction by the Tarski clauses. This avoids assuming the ambient model is correct about all arithmetic.

This observation answers one concern about the growing witness. The number of coordinates and equality tests can stay fixed. It leaves open the aesthetic concern about choosing a special list to run a computation.

## 11. Other perspectives

### A purely algebraic problem with one Vopěnka cardinal as upper bound

On a finite chain with least point 0 consider finitely many labeled strictly increasing maps
$f:[0,A_f]\to[0,B_f]$ taking last point to last point. Write $c_f$ for the first moved point and require $f(c_f)>A_f$. Whenever $B_g<A_f$ require a product $h=f*g$ with

$$
(c_h,A_h,B_h)=(f(c_g),f(A_g),f(B_g)),\qquad h(f(x))=f(g(x))\quad(x\le A_g).
$$

Require $f*g=g$ if $B_g<c_f$, injectivity in the right operand for each fixed left operand, and
$f*(g*r)=(f*g)*(f*r)$ for $B_r<A_g$ and $B_g<A_f$. Entries are labels, so two distinct labels may induce the same increasing map.

Can we put arbitrarily many marks, beginning at 0, so that for each consecutive pair $b<d$ **every point** $a<b$ is the first move of some $f$ with $A_f=b$ and $B_f<d$?

Here is the upper argument in more detail. Start below a Vopěnka cardinal $\delta$. Let $E_0$ be the inaccessibles. Recursively let $E_{i+1}$ consist of inaccessibles admitting extendibility embeddings below $\delta$ for the single predicate coding $E_0,\ldots,E_i$. These sets decrease and are unbounded, by Theorem 8 above. For a requested $k$ marks, use marks in $E_k$.

For the construction keep actual arrows $V_{A+\omega}\to V_{B+\omega}$, with inaccessible $A,B$, sending $A$ to $B$ and the critical point beyond $A$. These come by restricting longer embeddings. Keep the graph of each arrow as its label. When $B_g<A_f$, that entire graph and the satisfaction checks for its domain and target fit below $A_f$. Thus $f*g=f(g)$ is available. It preserves the same retained lower predicates by elementarity, since the smaller structures with those predicates are sets in the larger rank. This also gives the endpoint equations, injectivity and left distributivity. The ordinal map used in the question is the restriction through $A$.

**Why the closure is finite.** In the closure of a finite generating family, every genuinely new child $h=f*g\ne g$ has $A_f<B_h<B_f$. Assign each new label one such left parent in a generation forest. Infinite depth along a branch is impossible. If the closure were infinite, there would be a copier with infinitely many distinct new children. Choose such a copier with least domain endpoint $t$.

The following cutoff observation is useful twice. A term with endpoint $B<t$ admits a derivation using only left applications of domain $<t$. In the important special case when each generator has either $B<t$ or $A\ge t$, this derivation also uses only generators with $B<t$. To see this, look along the left spine of a shortest derivation. If there is a copier $p$ with $A_p\ge t$, choose the one nearest the root. The term has the form
$((p*g)*r_1)*\cdots*r_s$. The intermediate domains from $p*g$ onward are $<t$ (the last one because the output endpoint is small). Since $p$ throws moved points past $t$, the domain of $g$ is fixed below $c_p$. Each $r_i$ fits below the preceding domain, so is fixed by $p$, and the next domain is fixed as well. Slide $p$ outward by elementarity. The term is $p$ applied to a shorter term. Its small final endpoint forces $p$ to fix that shorter arrow. This contradicts minimality. Once the left spine has only small-domain copiers, each right operand on it has endpoint below $t$. Apply the argument to those operands by induction on derivation size. A generator used as the leftmost leaf is either the whole small-output term or a small-domain copier. This proves the extra assertion in the special case.

Closure with only small-domain copiers is finite by finite branching, the minimum choice of $t$, and decreasing output endpoints. The putative prolific copier would need infinitely many right arguments with $B<t$, which is impossible.

**Adding marks.** Start with the first mark as the least selected point. At step $i=1,\ldots,k-2$ choose the next mark $b$ above all existing endpoints and selected points. For every selected $a<b$ add an arrow with critical point $a$ and domain endpoint $b$, preserving $E_0,\ldots,E_{k-i}$. Before step $i$ all selected points lie in $E_{k-i+1}$. Old arrows preserve at least the predicates currently needed. Close under application, then close the point set including the new endpoints and critical points under all maps. The latter closure is finite since each strict move leaves its domain, so that same map cannot move the point again on an increasing path. All points remain in $E_{k-i}$. Finish with a final mark above all outputs. The first interval is vacuous.

**Why later closure does not insert untreated low points.** At a new stage $t=b$, all old endpoints are below $t$, and all new generators have domain $t$. The cutoff argument proves that an arrow with $B<t$ is old. If $A_f<t$ and $f(x)<t$, there is an old arrow of the same domain giving the same value at $x$. Indeed slide the nearest high-domain copier $p$ on the left spine out as before. The resulting expression $p*r$ has $A_r=A_f<c_p$. Since $p(r(x))<t$, its value agrees with $r(x)$, reducing term size. If there is no high-domain copier, the leftmost generator and every right operand are old. It follows by induction on products that any new endpoint or critical point below $t$ is old. A copier of domain at least $t$ can produce a low value only by fixing the input. A copier of smaller domain can be replaced at that input by an old one. The same argument applies to point closure. Thus every low point really was covered. Restricting all ordinal maps to the final finite point set and renumbering gives the desired finite system.

**A finite growth test.** For consecutive $b<d<e<t$ and $b>0$, begin with a chain of three disjoint arrows of critical point $b-1$, at domains $b,d,e$. For each successive critical point $i$ descending from $b-2$, start an $i$-arrow at $b$. For each copier after the first in the previous chain, append copies of *all* current $i$-arrows. Their critical points remain $i$, and their intervals fit disjointly strictly inside the copier's jump interval. The second domain stays at least $d$ and all endpoints stay below $t$. The successive lengths are $3,4,8,128,2^{127},\ldots$. Deleting copying gives a simple construction with next mark $2b+2$, using $x\mapsto b+1+x-a$ from $a$ through $b$ and fixing earlier points. The growth argument alone is far from independence of ZFC.

For example the four marks $0,1,4,13$ work. Start with lists $(2,3),(5,6,7,8,9),(0,5,6,11,12),(0,1,5,6,7),(0,1,2,5,6)$. For each product prescribe the commuting-square entries and the fixed prefix, filling the remaining slots by the smallest possible increasing values. Closure on this example has 13 labels. The finite check verifies the closure and all applicable equations. This filling rule by itself gives no general proof.

### Separated tuples in an ordinary left-distributive table

A second alternative uses the [project's table conventions](../../f/full-domain-triples/README.md) with $L_x^2(y)=e$ defining the total preorder. That is, $e*x=x$, $x*e=e$ and left distributivity hold, and $L_x(y)=x*y$. Write $\ell(x)$ for the level of $x$ and $x(\ell(y))=\ell(x*y)$. Ask for arbitrarily many marked levels below the top such that whenever
$a_1<\cdots<a_s<b_1<\cdots<b_s$ are marked, some $x$ has $\ell(x)=a_1$ and $x(a_i)=b_i$ for every $i$.

A sufficient hypothesis is a normal measure extending the Vopěnka filter. Homogenize the existence of rank jumps for each of the finitely many tuple sizes. Every measure-one set contains a critical point extendible for the predicate naming that set, by the filter characterization. Complete a source tuple in the set, then jump past it. Its image tuple lies in the set, forcing the positive color. Convert the finitely many jumps to rows by the [locally finite tree construction, U1–U3](../../f/full-domain-triples/reports/F-upper-bound-audit.md), using an inaccessible source width strictly above the tuple and below the critical image. Include the canonical cuts for the marks. The orbit bound two survives products by the action law. This uses a stronger hypothesis than a bare Vopěnka cardinal, available from almost hugeness. The usual proof for full-domain triples needs a row still acting on its own first image. Here that image already exhausts its reach. The attempted replacement by a later column leaves a gap in transporting the eligibility tests for new labels.

As a small check, in the classical Laver table modulo 16 retain $0,3,4,6,7,8,10,11,12,13,14,15$ and mark the four valuation levels $0,1,2,3$. The pair rows in lexicographic order are $13,11,7,10,6,4$. Row 3 sends $(0,1)$ to $(2,3)$. At five marks the search found a 42-element example inside the table modulo 512.

## 12. Closest work and decision

* [Friedman, FOM 435, §4](https://fomarchive.ugent.be/2010-July/014861.html) announces finite towers of kernels with an externally prescribed shift, calibrated to stationary Ramsey principles. The new test uses a row that itself occurs in product comparisons, with a fixed letter selecting the relation it must preserve. [FOM 251](https://fomarchive.ugent.be/2005-August/009023.html) treats infinite Vopěnka formulations by graph and algebra embeddings. These comparisons do not prove novelty.
* The earlier project work on simultaneous copies, [extendible actions](../../extendible/actions/README.md), and [supercompactness](../../supercompact/finite-operations/README.md) gives warnings. External copies can collapse to thinning, and remembering many previous algebra elements can have a factorial construction. Neither observation internalizes the map acting on a relation chosen from above.
* [Laver](https://arxiv.org/abs/math/9204204), [Dougherty](https://arxiv.org/abs/math/9503204), and [Van Name](https://arxiv.org/abs/1812.02761) are the closest algebraic background I found. I found no identification of this greedy problem or the two algebra questions with an existing calibration. Priority remains open.

**Decision.** Continue the greedy question as the strength candidate, subject to independent checking and the explicit model-fragment reservation. Continue the typed arrows as the cleaner algebraic candidate. The latter still lacks evidence of a lower bound beyond ZFC. If the [criterion against disguised models](../../../method/criteria.md#the-statement-itself) is read to exclude even a freely chosen dictionary that can encode a greedy kernel on its inner words, the first candidate should be treated as a benchmark while investigating the second.

