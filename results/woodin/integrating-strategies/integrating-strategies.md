> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/integrating-strategies.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# How much memory does Martin’s integration need?

Research note · December 24, 2026

**Main finding.** In an infinite order game extracted from Martin’s proof, allowing countably many memory states buys nothing. A winning rule exists for some ordinal alphabet exactly when a measurable cardinal exists. The reversal survives even if the only question concerns the current leftmost point. For every finite tree of insertion schedules, the natural whole-placement test has a much simpler explanation. Its exact threshold is the cost of immediate, irrevocable placement.

There is still interesting finite combinatorics. In the simplest cut game, the necessary memory in bits grows exponentially in the number of questions even on an arbitrarily large finite board. For a related placement problem with many gaps the exponent of polynomial growth in the number of gaps doubles with each extra question. I give arguments below. These are research deductions, without a claim of priority or formal proof verification. **None gives a finitary lower bound for measurable or Woodin strength.**

## 1. A game about one point

Fix an ordinal α. Start with an empty line. Repeat forever.

1. The questioner inserts a point in any gap, including at either end, and names any subset A of α.
2. The responder answers yes or no to “Is the label of the current leftmost point in A?”

If the resulting order is a well-order, there must be one strictly increasing labeling of the whole order by ordinals below α making every answer correct. If the order is ill-founded, there is no demand. Labels are never played.

The responder sees the public insertion history, the current question and a private state. It may update that state. It cannot reread previous questions or answers. Countable memory means **countably many possible states**, not countably many bits. We allow arbitrary response functions. There is no computability assumption.

**Theorem (ZFC).** For each ordinal α the following are equivalent.

- There is a measurable cardinal κ ≤ α.
- There is a winning rule with one state.
- There is a winning rule with countably many states.

**Forward direction.** Use a nonprincipal κ-complete ultrafilter on κ. Answer yes if A ∩ κ belongs to it. On any well-ordered outcome there are only finitely many successive new minima, since distinct new minima would otherwise give an infinite descending sequence. For each minimum the countably many chosen sides concerning it intersect in a set of size κ. Working from the smallest minimum upward, choose labels in those sets leaving room for the intervening countable orders. This is possible since each set is unbounded in κ and each bounded initial part used so far has size less than κ. The countable tail also fits. This proves the one-state assertion.

### The key lemma about repeatedly questioning the same point

Let X be any set. A deterministic responder has at most countably many states, sees an arbitrary A ⊆ X, selects A or its complement, and updates its state. Suppose on every infinite input sequence all selected sides have a common point. Then some reachable state is **stable**, meaning that its answer function is identical at every state reachable from it. At such a state the selected sides are a countably complete ultrafilter.

**Proof.** If no state is stable, at each reachable state r choose a question Bᵣ that can receive opposite answers after two possible finite continuations from r, one possibly empty. List these questions as B₀,B₁,…, repeating if necessary. Code each point x by the binary sequence f(x) of its memberships in this list.

From every reachable r, continuum many distinct codes can be forced, each by some infinite continuation that fixes all coordinates. Build a binary tree of continuations. At stage i split using the chosen question for the present state, with the appropriate finite preparations on the two branches. Then ask Bᵢ on both. The winning property makes repeated answers consistent and ensures each resulting code is realized. Distinct branches disagree on a splitting question.

Choose a set D of codes splitting each of these countably many sets of possible codes. For each state put one fresh code inside D and another outside. Now ask for membership in the inverse image of D under f. Either answer leaves a reachable state from which a code on the wrong side can be forced. This contradicts the common-point requirement.

At a stable state one side of every partition is selected and any countably many selected sides meet, since one can query them successively. If their intersection were not selected, its complement would be, which is impossible. This also gives upward closure and proves the lemma. ∎

**Reversal for the line.** From any finite history, keep appending points on the right and asking about the same minimum. This is always a well-ordered continuation. The extra public information during this experiment is just a natural number counting appends, so the lemma applies. If the resulting ultrafilter is principal at ξ, reach that stable state and ask about the singleton {ξ}. This forces the current minimum to have label ξ. Next insert a new minimum, ask a vacuous question and repeat.

If this always yielded principal ultrafilters, we would obtain infinitely many strictly decreasing ordinals. Each consecutive inequality follows from a **finite** history by extending it forever on the right. We never apply the winning condition to a descending infinite play. Hence there is a nonprincipal countably complete ultrafilter on α.

For completeness, take the least size κ of a partition of α into null sets. It is uncountable. Any union of fewer than κ null sets is null, since otherwise disjointifying them and adding the null complement would give a smaller partition. Pushing the ultrafilter forward to the indices of a minimal partition gives a nonprincipal κ-complete ultrafilter on κ. Thus κ is measurable and κ ≤ α. ∎

**An even smaller equivalent game.** Just ask arbitrary binary questions on X forever. Require at least two points consistent with every finite transcript and at least one consistent with the entire transcript. Existence for some X with countably many states is equivalent to measurability by the lemma. A principal stable state would allow a singleton question. This version is particularly close to Ulam’s cut-and-choose game.

**Prior art and the information convention.** In the usual Ulam game the current surviving set itself is cut. Here the input is a cut of the whole board, so the machine does not get the surviving set as free memory. With unrestricted history the two presentations simulate one another by restricting cuts or extending them arbitrarily. See [Holy, Schlicht, Turner and Welch, Asymmetric cut and choose games, §2](https://research-information.bris.ac.uk/files/405123963/holy_schlicht_turner_as_cut_and_choose_final_revision.pdf). They discuss the inner-model lower bound for unrestricted play. An actual measurable in the ambient universe is a stronger conclusion. The argument here uses the state restriction essentially.

Even an unrestricted winning rule in the line game gives the usual inner-model lower bound. Take the least α with a winning rule. During a run consisting only of right appends, no finite sequence of answers about the first point can narrow its possible labels to a singleton ξ. Otherwise start a fresh copy of the line game entirely below that point. Every well-ordered outcome there remains well-ordered after adjoining the old finite suffix, giving a win on ξ, contrary to minimality. Infinite appending guarantees a common point. This gives the cut game on α, which transfers by injection to a sufficiently large regular cardinal. I do not claim an unrestricted converse in the ambient universe.

## 2. The operation in the determinacy proofs

In [Martin, Determinacy of Infinitely Long Games, Theorem 4.1.6, pp. 187–189](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf), a player in an auxiliary game supplies ordinal labels witnessing that an order is well-founded. The opposing strategy may use those labels. To remove this dependence, fix a public position and tabulate the response for each possible labeling. Keep the response occurring on a measure-one set of labelings. Martin calls this **integration**.

The hard requirement is simultaneous realization. If the public outcome is a well-order, a single labeling must justify all the integrated moves along that play. Martin gets this from the Rowbottom measures and a common homogeneous set. The one-point game deliberately strips the input down to just one bit about one coordinate. The full table operation leads to the following more general statement.

### An exact strategy characterization of homogeneity

Let T be a public tree of finite sequences. Let U be a tree of pairs of equal-length sequences, public and hidden. Write Xₚ for the set of possible hidden prefixes over p in T. Restricting a longer prefix gives a map to the earlier fiber. A public branch is accepted when it has some infinite lift through U. Assume all fibers are nonempty, as required for a system of proper ultrafilters.

At any p the questioner may ask arbitrary binary questions about Xₚ before advancing to a child. If the play stays at p forever, a single element of Xₚ must realize all answers, including earlier answers by restriction. If the play advances forever along an accepted branch, one infinite lift must realize all answers. There is no condition on other infinite branches. The state and current public node determine the response to a question and the transition on an advance. A finite transcript can be tested by staying at its last node.

**Theorem.** The following are equivalent.

1. A winning rule using countably many states at each public node.
2. A winning rule using one state.
3. A homogeneous system on U over T. This means a countably complete ultrafilter at each fiber, projecting to each earlier ultrafilter, with the property that along any accepted branch one can choose a lift meeting any prescribed sequence of large sets, one at each level.

For 3 ⇒ 2 take the unique large cell. Bundle repeated tests by countable intersection and use projection coherence for a play that stalls. The implication 2 ⇒ 1 is immediate.

**Proof of 1 ⇒ 3.** Starting at the entry state at p, use the lemma to reach a stable state by a fixed finite preparation. Its answers give a countably complete ultrafilter Uₚ. We must still coordinate these choices across nodes.

Color each large set A by the state reached after asking about A from the stable state. One color is cofinal under refinement. Otherwise for each color there would be a large set D containing no large subset of that color. Intersect the countably many counterexamples to get a contradiction. Fix this exit state for p. Its transition on each public child determines the entry state there. Proceed recursively on the public tree.

To realize a prescribed large set D at p, run the fixed preparation and ask about a large subset of D giving the fixed exit. Thus prescribed requirements never change the child’s entry state. Along an accepted branch the winning property gives the required lift. For any two comparable nodes, incompatible large requirements would contradict the ability to stall at the later node. This proves projection coherence, since each ultrafilter decides every subset. ∎

The extra permission to stall makes the equivalence valid even for nodes without accepted extensions. Section 1 used no stalls.

### Why projecting away a real is different

With two successive systems of witnesses, where the second has a lift on **every** valid first lift, integration composes. First integrate the response over the second fiber for each first prefix, then integrate those answers over the first fiber. On a good play choose a first lift realizing the outer decisions and then a second lift realizing the inner ones. This is the familiar iterated-ultrafilter construction.

If one only knows that **some** extra real y works for each x, this reasoning fails. Even the closed relation y(0) = x(1) has a witness for every binary x. At the first move a question about y(0) has no answer compatible with both next bits of x. No amount of memory solves that timing problem on the given representation. This tiny example also explains why the ability to change representation matters.

**Where the Woodin hypothesis enters.** In Martin’s book, Theorem 8.1.3 and Corollary 8.2.8 yield the following for a countable public tree. Suppose δ is Woodin and B(x,y) has a δ⁺-homogeneous representation, where y ranges over reals. Then

> A = {x ∣ there is no y with B(x,y)}

has a γ-homogeneous representation for each uncountable cardinal γ < δ. In game language the new representation has a one-state rule even for partitions into fewer than γ cells. The output witnesses can change. One does not recover y. Theorems 8.2.9–10 iterate the result using n Woodins with a measurable above to obtain determinacy for the corresponding Π¹ₙ₊₁ games.

There is a useful strengthening of the input translation. Suppose at each node there are fewer than δ states and arbitrary partitions into at most δ cells can be queried. The stalled game then already gives δ⁺-homogeneity. Indeed, if every accessible state is unstable, take one splitting partition per state and one cell separating its two possible future answers. Ask the common refinement of these binary tests. It has fewer than δ cells by the strong limit property. The next state can still force either answer to its own splitting partition, impossible. Stable decisions agree with the binary ultrafilter by finite compatibility. Selecting a large part of every partition into at most δ pieces gives δ⁺-completeness by disjointifying a putative failure. The same cofinal-exit proof applies. This argument itself needs only the cardinal bounds. The Woodin theorem supplies the new system for A.

**What the higher proof actually builds.** In the special case of Theorem 8.2.6, Martin arranges an alternating iteration tree. On the odd branch the embeddings carry progressively longer attempts at a branch through the input tree. If the input fiber is well-founded, this makes the odd branch model ill-founded. The iterability result gives a well-founded even branch in that case. Transported ordinal inequalities on the even branch provide descent relative to the original tower. The transported ordinals also serve as seeds defining the output measures. The weakly homogeneous case in Theorem 8.2.7 must handle the extra real and is more elaborate. The second use of the descent data is the part to remember for a finite analogue.

[Steel, A Stationary-Tower-Free Proof of the Derived Model Theorem, Lemma 2.1](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf) gives a particularly clean operation. For a family of fewer than δ many δ⁺-complete measures, one can transform towers into towers of γ-complete measures with well-foundedness reversed, for γ < δ. Output through level n depends only on input through level n. In the construction, intersect witnesses against all bad continuations of a prefix, build a tree for the good towers, pass to the Martin–Solovay complement tree, then obtain homogeneity for it. Prefix dependence alone supplies neither a computable map nor a finite quotient.

## 3. A general obstruction to the most direct finite translation

Take **any** finite tree of public insertion schedules starting from the empty line. Every path to a leaf requires a successful labeling by 1,…,N. After each insertion the questioner can ask one arbitrary yes-or-no question about the entire current placement. The responder may remember everything. At the end some labeling must realize all answers under restriction. Define the competing online task by requiring each label to be played irrevocably at insertion.

**Theorem.** The least N is identical in the two tasks, for every such tree. It remains identical if more questions are allowed.

At each node compute one number per gap, starting with zeros at leaves. Pull a child’s vector back across its insertion by replacing the two new entries a,b with a+1+b. Keep other entries unchanged. Take the coordinatewise maximum of the resulting vectors over the children. The number at the empty root is the answer.

**Upper bound.** Maintain at least the specified number of unused labels in every gap. When a child is requested its split is feasible by the sum rule. Answer questions from this actual placement.

**Lower bound.** After any winning history at a node, for each gap separately some surviving placement has at least the computed amount of room there. This follows by backwards induction. For a child splitting the gap, ask whether the left new gap has at least a positions. Answering no would contradict the induction hypothesis for the left gap. After yes, the hypothesis for the right gap supplies a surviving placement with at least b on the right as well. Restrict it to the parent. Unsplit gaps pass through by using a vacuous question. Maximize separately over children. At the root there is just one gap. ∎

For all schedules of n insertions, each step doubles the common requirement and adds one, giving 2ⁿ−1. Even if only selected terminal schedules require success, prune to their prefixes and the argument still applies. It uses the fact that future public schedules are fixed independently of replies. The binary question in the lower bound measures a gap, so this statement concerns richer tests than the single-coordinate game in section 1.

In the infinite game every finite schedule extends to a well-order, yet an infinite descending schedule is exempt. Immediate placement would require an infinite descending sequence of actual ordinals on that schedule. Integration can honor every finite prefix without making that commitment. **No fixed finite pruning of insertion schedules captures this distinction.**

### The exact finite version of the one-point game

Now allow only questions about the leftmost label, as in section 1. For all schedules of n insertions the minimum alphabet size falls to

> N = 1 + 2 + ⋯ + n = n(n+1)/2.

Again memory gives no advantage over a simple rule. Commit immediately to each new minimum and leave all other labels open.

**Example.** For three insertions use labels 1 through 6. Give the first point label 4. Two points might still go above it. If the next point is a new minimum, give it label 2. The final point then fits in any gap. Why can’t five suffice? Ask if the first label is at least 4. If yes, append twice. If no, insert a new minimum and ask whether its label is at least 2. If yes, insert between the two. If no, insert below both.

**General formula for an arbitrary finite schedule tree.** Put a permanent sentinel labeled N+1 above the line. Each new minimum v has a previous minimum u, possibly the sentinel. Compute a weight w(v) equal to one plus the maximum number of points ending strictly between v and u on any terminal continuation of v. Different occurrences of a record on different public histories are different nodes. Give each record u, including the sentinel, the value

> L(u) = 1 + max over possible next records v of [L(v) + w(v) − 1],

with an empty maximum of zero. Equivalently L(u) is the maximum of 1 and all sums L(v)+w(v). The exact answer is L(sentinel)−1. In other words, take the maximum total weight along a chain of successive record minima.

For sufficiency assign each record its value L when it appears. Each interval between successive records has room for every possible final filling. For necessity the questioner can force the label of each newly inserted record v to be at least L(v) by asking exactly that question. If the responder says no and L(v) > 1, continue to a maximizing next record z, using vacuous tests in between. By backwards induction the test at z forces at least L(z). Now choose a completion maximizing the distance between z and v. It forces at least L(z)+w(z) at v, contradicting the answer. The base L(v)=1 is automatic. Apply the same maximizing argument to the sentinel.

For the full tree with t insertions remaining after a record, the next record could have any k from 0 through t−1 insertions left. Its weight is k+1, attained by putting all those later points in the interval just opened. Hence the largest possible sum of weights is t+(t−1)+⋯+1. The maxima for different intervals need not occur on the same play. The questions force the commitments before the continuation is chosen.

## 4. The memory cost of a cut

Strip away the line. On each of h rounds the questioner names any subset of an N-point board. Select that subset or its complement. At least **two** points must remain common to all selected sides. Only the stage, current question and private state are available. We count the peak number of bits between rounds, allowing arbitrary computation during a turn.

With unrestricted memory the exact threshold is N = 2ʰ+1. Choose the larger half of the survivors to attain it. Conversely the questioner can use the h bits of an injective code on any board of size at most 2ʰ. The infinite version in section 1 adds a limit requirement that cannot be detected just by counting survivors at finite stages.

**Theorem.** Let h ≥ 3 and m = 2 raised to the power h−1. For every finite N ≥ 2m+1 the necessary memory is between m and 2m+1 bits. At N = 2m+1 the exact number of states needed at peak is C(2m+1,m+1), where C denotes the binomial coefficient.

**An intersection constraint.** For each state immediately after the first answer, collect all the selected first sides leading to it in a family F. Any m members of F, allowing repetitions, have at least m+1 common points. Otherwise assign one member to each of m boxes. Put every point outside the intersection into a box whose assigned set misses it. Distribute the at most m common points injectively among the boxes. Ask the remaining h−1 questions encoding box numbers. The answers are identical from the common state. The selected box contains at most one point from its assigned first side, losing on the corresponding history.

At the minimum N every (m+1)-set can be forced as the first selected side, since the opposite side is too small to survive h−1 further cuts. Distinct such sets cannot share a state. Conversely always retain a canonical subset of size one more than the number of remaining answer strings. The largest number of possible retained sets occurs after the first question. On larger boards ignoring all but 2m+1 fixed points gives the upper bound.

**Why an arbitrarily huge finite board still costs exponential memory.** Each F has density at most 2 to the power −(m+1) in the Boolean cube. If it has at least m+1 common points this is immediate. Otherwise delete its c common points, leaving a family with empty core and m-wise intersections of size at least t=m+1−c. By the Brace–Daykin–Frankl theorem, [Theorem 1.10 here](https://link.springer.com/article/10.1007/s00493-025-00166-y), its density in the reduced cube is at most

> (t+m+1) / 2^(t+m).

Indeed t+m ≤ N−c and t < 2ᵐ−m−1 since m ≥ 4. Multiplying by 2 to the power −c gives at most 1/2^(m+1), since 2m+2 ≤ 2ᵐ. Every cut has one side in some F. Counting F and their complements requires at least 2ᵐ states. ∎

**Sharp discontinuity for the cut game.** With a measurable board one state suffices for every horizon, even at the limit. With *any* infinite board and a **fixed finite** horizon, a free ultrafilter already gives one state by finite intersection. Thus the large-cardinal content enters at the limit. The finite cost by itself does not distinguish measurability from ordinary free ultrafilters.

## 5. A finite problem where remembering earlier questions really helps

Place d−1 ordered points in d−1+s ordered positions. There are d gaps including the ends. A placement is the distribution of s spares across the gaps. The questioner asks h arbitrary binary questions about the placement, then names a gap. Some placement consistent with all answers must have room in that gap. Only existence is required. Again the responder sees the stage, current question and private state.

**Threshold with memory.** It is necessary and sufficient that s ≥ min(d,2ʰ). Here is the general finite rule behind this calculation. If the surviving set S must meet each member of a family of demands, then before one arbitrary binary cut it must meet every pairwise intersection, including repetitions. If two demands are disjoint on S a cut separates them. Conversely if both answers fail, one missed demand on each side gives such a disjoint pair. Iterating h times gives intersections of up to 2ʰ demands. Here a placement can cover exactly as many distinct gaps as it has spares, up to d.

**Without memory** and h ≥ 2, one needs s ≥ d. Repeating a question forces the same answer at every stage. The selected sides form a family choosing one of each complementary pair. For selected P,Q and any gap demand D, the intersection of P,Q,D is nonempty. Thus P ∩ D meets every selected Q and must itself be selected, since otherwise its complement would be. Starting with the whole board and iterating over all gaps proves the assertion.

**Memory theorem.** Fix h ≥ 2, take s=2ʰ and d ≥ s. Set r=s/2, M=C(d,r), K=C(s,r). As d grows, optimal peak memory is of order M bits, with constants depending only on h. For two, three, four questions the respective orders are d², d⁴, d⁸.

**Lower bound.** For each r-set R of gaps let X(R) denote the placements covering R. If selected first sides P,Q lead to the same state, P ∩ Q must meet X(R). To see this, give each of the r gaps a distinct box, assigning P to one box and Q to another, and either to the remaining boxes. If the intersection were empty, every placement could be sent to a box where it fails the assigned side or the assigned gap. Use the h−1 remaining questions to encode the box. The common state produces the same box on both histories. Demand that gap in the history assigned to it.

Consequently the first sides leading to a fixed state, restricted to X(R), form a pairwise intersecting family. A uniform random subset of X(R) belongs to this family with probability at most 1/2 by complement pairing. In a uniform random cut of all placements each independent placement bit occurs in at most K of the M events, since its placement covers at most s gaps. The probability of passing them all is at most 2^(−M/K). This is the [read-K inequality](https://arxiv.org/abs/1205.1478). For a direct proof integrate the product of event indicators over one independent bit at a time, applying Hölder with exponent K to the factors involving that bit, padding with ones. At each step these factors become their Kth power means. Iterating yields the product of the individual probabilities to the power 1/K.

Count both possible selected sides and all states. At least M/K−1 bits are needed immediately after question one.

**Upper bound.** Begin with a fixed representative placement covering each s-set, one spare per listed gap. Suppose a representative consistent with previous replies is available for every 2u-set. Make a symmetric table indexed by u-sets, including the diagonal. Entry (a,b) uses the old representative of a canonical 2u-set extending a ∪ b. Color that entry by its answer to the current question.

One color suffices to provide a representative for every vertex, with a short description. Maintain two lists of uncovered vertices, initially both full. In the rectangle of the two lists, either some column covers at least half the first list by color zero, or some row covers at least half the second by color one. Record that center for the relevant color and remove the covered vertices from that list. Stop when one list empties and answer with its color.

For v=C(d,u) vertices, the successful list uses at most 1+log₂ v centers. Store the centers by their indices. For each vertex store in unary the index of the first center that covered it. Their total length is at most 2v since the residual sizes halve. These records reconstruct the representative via the preceding table without storing the question. Keeping the records at all successive scales costs order M bits for fixed h. At u=1 the representatives solve every final demand. ∎

The simpler board of s-element subsets of the d gaps has exactly the same memory optimum. To transfer a rule to general placements, restrict questions to the canonical placements. In the reverse direction pad the support of every placement deterministically to s gaps and pull each question back by that map. Padding only adds available gaps.

## 6. Where this leaves the program

The finite thresholds come from taking maxima, summing requirements and intersecting demands. The last problem has genuine information loss, but the elementary strategy already bounds the cost. None of these results suggests a soundness reversal for a large-cardinal theory.

The more promising object in the higher proof is the **reuse of the data witnessing descent to define the next rule for answering questions**. A finite test worth pursuing would have to retain that reuse. A concrete first algebraic question is whether two finite histories that admit the same future demands can still be distinguished after using them to generate new questions.

There is an immediate constraint. For ordinary finite continuation games, a public fork just takes the union of the child demand families after projecting each demand to its parent fiber. A binary cut takes pairwise intersections. Both operations depend only on which surviving sets suffice. They cannot distinguish equivalent histories. Projection and intersection themselves need not commute, since different extensions of one prefix can meet different requirements. The task is to extract an additional operation from the actual higher proof. Supplying arbitrary extra tests by hand would leave that task unresolved.

### Checks and scope

The companion script checks all possible overlaps of two minimum winning first sides at horizons two and three, uses direct minimax for small boards, checks the schedule recurrences on all 82 public trees of depth at most three, and tests the compressed representative construction. In particular it checks all 32,768 initial cuts of the six-gap, four-spare subset board. It does not mechanize the infinitary proofs or the asymptotic bounds.

The set-theoretic sources above concern integration, homogeneous trees, the Woodin closure theorem and cut games. The state arguments and finite calculations are deductions in this note. I have not established whether they are new. The arithmetic soundness target remains open for this approach.
