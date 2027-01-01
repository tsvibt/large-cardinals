> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-grid-and-path-windows, commit c7341864933b, path jobs/2026-12-28-measurable-grid/Path-Windows.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Path Windows
### A finite graph game equivalent to the measurable grid

28 December 2026 · Paper argument for review · No Lean verification

## 1. The question

Number the vertices $1,\ldots,N$. A board is a rule for growing a directed graph. At time $t$, A plays a bit, then B plays a bit. The rule specifies the incoming edges to $t$ from lower vertices using the bits played so far. The complete rule is public before play.

A path can start at an even vertex. To assign priorities put the even vertices in a square array along diagonals. Vertex
$$
2\left(1+\frac{(i+j)(i+j+1)}2+j\right)
$$
occupies square $(i,j)$, with indices from zero. Thus $2,4,6,8,10,12$ occupy $(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)$. Read priority **by rows**, lowest row first, and within a row lowest column first. A owns the even columns, B the odd. A path has the owner and priority of its start. Single vertices count as paths.

* In the **plus** version a path may also start at vertex 1. That start belongs to A and comes after every square in priority.
* In both versions B also has a last option, the entire set of vertices, regardless of the edges. It comes after all starts.

Begin at cut $k$. Play $k$ rounds.

1. Challenger supplies a new board. Keeper chooses a side on it and publishes a bit strategy for that side, binding for this board.
2. Challenger takes any board supplied so far, chooses a play following its commitment, and presents a path of the opposite side.
3. Keeper gives a strictly higher-priority path of the chosen side in that same graph, or the empty set. Higher priority means earlier in the order above.
4. Keeper advances the cut, at most to $N$. **Every older challenge that meets the new interval must have its reply meet that interval too.**

Intervals exclude the old cut and include the new one. Each pair of paths stays fixed. Does every $k\ge1$ admit some $N>k$ for which Keeper wins? Write $P$ and $P^+$ for the two assertions.

For example let the graph have edges $6\to 9\to 13$ and $2\to 8\to 14$. A may answer B's path $(6,9,13)$ by $(2,8,14)$, since $(0,0)$ precedes $(0,1)$. From cut 6, the intervals $(6,10]$ and $(10,14]$ work for this pair. Ending the second at 13 fails.

## 2. Result

For the original grid rules $G,G^+$ of the companion note *One extra square and a measurable cardinal*, I obtain over PA
$$
P\ \longleftrightarrow\ G,\qquad P^+\ \longleftrightarrow\ G^+ .
$$
In fact for either choice of the extra start, with the superscript suppressed, the finite reductions are
$$
G(k,N)\ \Longrightarrow\ P(k,N),\qquad
P(4k+12,N)\ \Longrightarrow\ G(k,M),
$$
where the smaller horizon $M$ is given in §5. Thus the companion paper argument would give
$$
P^+\ \Longrightarrow\ R(\mathrm{ZFC}+\text{one measurable})\ \Longrightarrow\ P.
$$
The first implication can be strengthened as in §8 of the companion note. If ZFC with one measurable is consistent, adding **just the permission to start at 1** strictly increases strength over PA. One measurable with a Ramsey cardinal above it suffices for the plus version.

In the grid game every square carries a table reading the play and a witness word $z$ and flashing at times determined by their prefixes. Square $(i,j)$ can flash at $t$ only if $i,j<t$. The extra A entry, when present, has no delay. The last B entry always flashes. A bid is an entry with its word. Keeper either disputes the challenge, obliging its output to stay dark in every subsequent interval, or answers by an earlier bid of the chosen side, obliging the answer to flash in every subsequent interval. The other rules are the same.

## 3. From grids to graphs

Given a graph board, prepare for each available start a grid table whose possible outputs are exactly the paths from that vertex, encoded by their vertex sets. Flash at the start, then append each later vertex requested by $z$ if the edge from the current endpoint is present. This is causal. The vertex number at any square exceeds both indices, so the delay rule holds. Silence unused squares. The extra table handles start 1. Match the last B options.

Use the grid commitments. Supply the challenge path as a grid bid. On a dispute give the empty reply, and on a beat use the path produced by the earlier bid, using the empty reply for an unused square. Every interval condition follows. This takes one round for one round.

## 4. A graph forcing a long step

Suppose at cut $m\ge2$ at least four graph rounds remain. Register the following board. Write $x,y$ for A's and B's bit words. Form the complete forward graph on the vertex set
$$
\{2\}\ \cup\ \{t>m:x_{m+1}=[i\le t]\},\qquad
i=\operatorname{val}(y_1\ldots y_m).
$$
All other vertices are isolated. The incoming-edge rule uses only bits available at the time. We can force the cut after two rounds to be at least $2^m-1$.

If Keeper takes B, use two challenges from 2 with the same first $m$ A bits and opposite next bit. Take all vertices of the indicated complete graph in each play. These challenges have no earlier reply, and beyond $m$ their union covers every vertex. The third interval is impossible. Use arbitrary filler registrations when revisiting an older board.

Thus Keeper takes A. Challenge with B's last option, so a reply must meet every subsequent interval. Any reply with two subsequent inspections cannot be a singleton. Its vertices after $m$ therefore satisfy the displayed condition. A's strategy induces a bit $x_{m+1}$ for each of the $2^m$ possible B prefixes. It must give 1 for $i=0$. If $i>0$ is the first zero answer, challenge on plays for $i-1$ and $i$ in consecutive rounds. In each of the next two intervals the first path must hit at or above $i-1$ and the second strictly below $i$. Both intervals would contain $i-1$, impossible. So the strategy gives 1 everywhere. Challenge with maximum $i$ in the first round. The second cut reaches at least $2^m-1$.

In particular at **any** such position of a winning strategy $N\ge2^m-1$, by considering possible continuations. The argument uses that the strategy commitment is visible before the challenges.

## 5. From graphs back to grids

Assume a graph win at $K=4k+12$ and $N$. Use physical vertex blocks
$$
I_t=[2^{4t+4},2^{4t+8})\cap\mathbb N,\qquad t=1,2,\ldots .
$$
Let $M$ be the largest $t$ with the full block in $[1,N]$. Section 4 applied at $K$ gives $M>k$.

**Encoding a board.** For each $1\le t\le M$ reserve distinct odd vertices in $I_t$, one for each pair $(a,u)$ where $a$ is a square with indices less than $t$ or the allowed extra A entry, and $u$ is a $t$-bit word. There are at most $(t^2+1)2^t$ requests and ample space. Denote the vertex by $v(t,a,u)$. Each corresponding start $r_a$ in §1 is below $I_t$, by the quadratic formula for the even vertices. The extra start is 1.

At $v(t,a,u)$ evaluate table $a$ on the first $t$ bits of the physical play and witness prefix $u$. If it flashes, put edges into this vertex from $r_a$ and from every $v(s,a,u|s)$ already reserved with $s<t$. Otherwise add none. There are no other edges. The physical time of the vertex exceeds $t$, as required for causality.

A table bid $a,z$ gives a path consisting of its start and all $v(t,a,z|t)$ for its flashes. Conversely any path with at least one edge and a legal start is from some $r_a$ and gives compatible witness prefixes for that same entry. Extend the last prefix by zeros. The resulting bid flashes at least at the represented times. No intermediate vertex can be a fresh legal start, since these vertices are odd and greater than one.

The first $M$ bits of a physical strategy give a table-game strategy. Every compatible play extends to a physical play by continuing against zero opponent bits. The B last option is a separate case. Its challenge is the whole vertex set, and its table output is the constant one word.

**Four rounds per grid round.** Run the following on the winning graph strategy.

1. Spend two rounds forcing the jump of §4.
2. Register the encoding of the new grid board and publish the truncated commitment. For the actual grid challenge, use the corresponding graph registration and extend the play. Present the encoded challenge path and record the graph reply.
3. Spend the fourth round deciding whether to dispute. Let $S$ be the set of physical vertices representing the opposing flashes, omitting the start. For the B last option take $S=\{3,\ldots,N\}$. Register the complete forward graph on $\{2\}\cup S$ with all other vertices isolated, independent of the play.
   * If Keeper takes B on this board, challenge with the whole path through $\{2\}\cup S$ from 2. It has no earlier reply. Dispute the original grid bid.
   * If Keeper takes A, challenge with the last B option. Its answer must meet each later interval. With at least two inspections left this answer lies in $\{2\}\cup S$, since paths outside are singletons. Thus $S$ meets every later interval. The original challenge therefore also meets every later interval, forcing its fixed reply from step 2 to meet them all. That reply has an edge, so decode it into an earlier grid bid and beat the original challenge.

There are twelve spare graph rounds after simulating all $k$ rounds. In particular every appeal to two future inspections or to the four-round bound is justified. A B last option cannot be an earlier reply, so all the replies decoded in step 3 have the required form.

**Reading off cuts.** At the end of a group of four let $m$ be the physical cut and announce as grid cut $p$ the largest $t$ with $\min I_t\le m$. The initial jump puts the first $p$ above $k$. For each such cut, §4 gives
$$
\max I_p < 16m < 2^m-1 \le N.
$$
So $p\le M$. The first two rounds of the next group force the physical cut past the end of $I_p$ and into at least the next block. In particular the grid cuts strictly increase.

Take successive announced grid cuts $p,p'$ and consider a commitment already made at $p$.

* For a dispute the deciding graph forces $S$ absent throughout the physical interval between groups' ending cuts. Any opposing flash with $p<t\le p'$ is represented strictly after the old physical cut. It can, however, lie in the uninspected end of $I_{p'}$. This endpoint requires care, addressed below.
* For a beat the original graph reply hits both of the last two physical intervals of the new group. These lie beyond $I_p$. At most one hit can be its start, so a represented flash occurs at some $p<t\le p'$.

**Endpoint convention.** To check the dispute at the right edge, use a possible continuation from the new cut. Section 4 forces the cut past the end of $I_{p'}$ in two more rounds. The old deciding graph still forbids $S$ throughout that extension. Since $S$ was fixed when the challenge was made, it has no point in the uninspected end either. This is a consequence of the existence of a winning continuation. It does not require looking at the next grid board. It applies to the last group as well. For the B last option the dispute case is already impossible since $S$ covers all future vertices.

There are no older obligations in the first grid interval. This completes the finite simulation. All constructions and finite strategy arguments above are formalizable in PA.

**Checks.** For one square and one fixed play I checked the decoding by enumerating all 16,384 prefix tables of depth three and every subsequence of the flashes on every witness branch. Completing the final prefix by zeros retained every represented flash. I also checked the block capacity and start bounds for the first 200 blocks and the endpoint inequalities at physical cuts 256 through 9,999. These small checks cover only the indicated parts of the argument.

## 6. Why the priority order matters

In the infinite limit, the existence of an infinite path from a specified start on a bit play is analytic. A tree of possible witnesses can be represented by edges to later odd vertices coding longer prefixes, just as in §5. Looking for the earliest start with an infinite path therefore searches an $\omega$ by $\omega$ array of analytic tests. Vertex 1 is chronologically first but its **priority** is after the entire array. It gives one last test before the B default. The companion note uses that position to inspect the common limit of all the row suprema.

An instructive deletion is to fix the graph independently of both bit words. Then ZFC suffices for both versions. On a limiting graph choose the side of the earliest infinite path, or B by default. Ignore the bit play. In the finite compactness argument a sequence of challenging paths either converges to a finite vertex set, eventually absent in all sufficiently late fixed windows of the limiting play, or converges to an infinite path with a fixed start. In the latter case use the fixed earlier winning path, truncating on each finite inspection. Choose cuts past the older finite challenges and through the older infinite replies, taking subsequences for each of the finitely many rounds. The last option behaves as a fixed infinite path. Convergence here is coordinatewise on vertex sets. One can take a further subsequence with a fixed start or starts tending to infinity, the latter giving the empty limit. Every fixed finite initial segment of a limiting path exists eventually.

The play-dependent graphs and the binding bit strategies remain substantial parts of the problem. The finite witnesses contain no truth predicate or explicit hierarchy. The reductions locate this version in the Replay Windows family. The closest comparisons are the project's [registration game](../../rw/replay-windows/numerical-finitization.md), [Martin, chapter 5](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=216), and [Taranovsky’s estimator games](https://taranovsky.github.io/FinitismPaper.html). Priority of the graph formulation is open.
