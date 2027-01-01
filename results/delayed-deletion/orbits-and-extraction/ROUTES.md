> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/ROUTES.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped; session wording (handoff, parallel work) restated. Not peer reviewed.

# How the DD investigation changed direction

[Statement, conclusions and next questions](README.md) · [Recorded checks](check-output.txt)

The numbers below follow the investigation. Each heading links to the detailed argument. A check link runs the associated finite test independently. The three main changes of direction were prompted by a gap between many points and a classical period, a gap between many rounds and a closed family, and finally a gap between solving one finite problem and solving all future enlargements compatibly.

Throughout, $D=A\triangleright B$ denotes a particular answer to $DA=AB$, $\delta D=A(\delta B)$. Reusing a name reuses the answer. A repeated request can receive a fresh one. $P_t$ keeps the positions strictly below $t$. A product acts by the right factor first.

## I. Can an orbit force classical growth?

### 1. [Shared cuts and repeated transport](DD-orbit-cuts.md) · [Check](check-orbit-cuts.py)

The [starting proposal](../orbit-splitting/README.md) already had a split into two links and a way to turn $m$ earlier links into at least $2^m$ later links. Its Problem A asks whether a starter orbit $0,1,2,4,e$ forces three paths of the form $2\to x_i\to y_i$, with first move 2 and

$$
4\le x_1<y_1\le x_2<y_2\le x_3<y_3\le e.
$$

We tried to force this by varying the shared cut of a two-link decomposition, comparing later rows and transporting the resulting intervals. In full DD, a sufficient comparison between two independently chosen masks yields **eight** links. Fewer than eight traps an entire class of images between explicit bounds. Gaps between ordered links still permit exponential reuse.

A computer-assisted construction shows why moving the shared cut alone fails. Impose the first-move law, the forward equations for arrows landing below an arbitrary prescribed cutoff and the saturation equations. Arbitrarily many different two-link decompositions can coexist with no third disjoint link, even after products and repeated transports. The conflict at a specific missing full square suggested the next test.

### 2. [Two fixed ranks and full low rows](DD-two-ranks.md) · [Check](check-dd-two-ranks.py)

Require the equations at inputs 1 and 2 everywhere, all fixed and saturated cases, all right outputs through a specified bound, and *every* equation for left masks moving any of the first four positions. This covers the link witnesses themselves. The stronger construction still admits only two ordered links. Testing two fixed inputs leaves open a challenger choosing any two inputs. Neither counterexample is a complete DD board.

**Reason for changing course.** Even improving a fixed lower bound on the width would leave open comparison with the actual Laver periods. The next attempts sought a calculation that outputs a classical level.

## II. Can one calculation recover a period?

### 3. [Histories of a product and a last-set test](DD-paths.md) · [Check](check-dd-paths.py)

First try to recover just the stopping time. Expand $h^2$ by repeated DD replacements, retaining the history of each occurrence separately. The calculation contains the later powers, including the first to disappear. If it finishes with a common reset count $m$, then for $k\ge2$ surviving passes, $m=2^n$ and the classical starter at level $n$ has the same survival time. A width-nine board admits such a calculation while prohibiting a full classical labeling. No argument forces uniform resets on arbitrary boards.

A second calculation terminates unconditionally. At candidate level $n$ set $N=2^n$, start $S_1=\{h\}$ and process the pairs $1\le j<i<N$ plus $(1,1)$ in increasing row order. For every pair of masks in $S_i,S_j$ insert a chosen answer in $S_{i\star j}$ when that tag is nonzero. Skip zero tags. If

$$
B=\min_{z\in S_{N-1}}z(0)>h^k(0),
$$

then clipping at $B$ forces the skipped equations and $p_n\ge 2^k$. Finding a successful level and choices remains the issue.

### 4. [Reading the score earlier and constructing four answers](DD-cut-criterion.md) · [Check](check-dd-cuts.py)

The score equals $\min_{D\in S_{N-2}}D(h(0))$. It is determined before selecting even those answers. At a scheduled pair with $i\star j=N-2$, compare the longest list in $S_i$ with the least $b(\delta b)$ in $S_j$. These comparisons decide whether the score is the marker. Clipping at the score makes first moves uniform in each valuation class. One level down, board masks realize the classical actions on common marks. On a board clipped immediately after the requested orbit, a first success is forced to be at the first classical level surviving the requested passes, if success occurs.

Here is the positive case that motivated the extension attempts. For $0\to a\to b\to c$ take

$$
r=h\triangleright h,\quad g=r\triangleright h,\quad
q=g\triangleright h,\quad u=q\triangleright q.
$$

Then $v=g(a)$ satisfies $b<v<c$. Clip at $c+1$. Words in these masks, $h$ and $P_c$ realize the level-five composition table on the original positions with marks $0,a,b,v,c$. The proof includes closure of any complete board under products. The checker verifies all $32^2$ word products. This works for every choice of those four answers.

### 5. [Lifting through a whole interval](DD-lifting.md) · [Check](check-dd-lifting.py)

Keep one mask per tag and require the previous family to be recovered exactly by clipping. An interval calculation gives the least space needed for a lift by one level or detects impossibility at every width. With four passes and orbit starting $0\to1\to2\to c$, every choice above extends to level six with the original starter. When $v=3$ it extends through level nine. These lifts can require additional masks.

A complete three-pass example beginning $(1,3,4,6)$ blocks every level-six representation of this kind retaining that starter, even with new masks. A different example shows that the equations can fit while the given board lacks the needed masks. This separated the issue of available space from the issue of available answers.

### 6. [The fourth pass and removal of an unused position](DD-restriction.md) · [Check](check-dd-restriction.py)

We asked directly whether $(1,3,4,6)$ is compatible with visible $h(6)$. That literal question remains open here. In a subboard generated from such a starter, 2 is neither a first move nor reached from another position. Removing it preserves all passes and yields prefix $(1,2,5)$. Thus a minimum-width witness cannot have the obstructing prefix.

More generally, any four-pass witness restricts to one beginning $(1,2,C,H)$ with $H\ge2C$. The note realizes the restricted starter clipped strictly below the fourth iterate at level nine and in the special case at level fourteen. It also recovers a level-six family internally in one subcase after adjoining cuts and products. Matching the outputs below the fourth iterate leaves exactly the problem of making that iterate visible.

### 7. [Several masks per tag and the price of another pass](DD-layers.md) · [Check](check-dd-layers.py)

Relax uniqueness. Require nonempty sets of masks with $S_0=\{1\}$, $S_{N-1}=\{()\}$ and $S_i S_j\subseteq S_{i\cdot j}$ for classical composition $i\cdot j=i\star(j+1)-1$. Keep only the specified application squares. This still suffices to transfer survival from $h\in S_1$ to the classical starter. Under the length and projection hypotheses in §2, a prescribed new mask $b$ at tag $i$ costs exactly

$$
d_m(i)>Q(\operatorname{length}(b)),\qquad
Q(L)=\max\{\nu_n(r+1):a\in S_r,\ a(0)<L\},
$$

where $d_m(i)$ is the length of the new classical mask and the empty maximum is $-1$.

The four answers, and even two further answers, can be carried as far as classical survival permits. The auxiliary masks introduce no extra cost at the next orbit point. Six equations alone allow arbitrarily many passes at linear width. That example imposes only those squares. It gives no complete boards for arbitrary $k$.

**Reason for changing course.** Once the obstruction reduced to the starter's own classical cost, further optimization of these lifts offered no source for the missing period increase. We turned to the possibility that DD uses substantially less coherence than a Laver table.

## III. Can one build a board without the classical periods?

### 8. [Spacing, minima and repeated elimination](DD-minima.md) · [Check](check-dd-minima.py)

Start with the entire monoid of masks on $n$ points represented on a more widely spaced order. Solving every old ordered pair once costs exactly $2^{n-2}+1$ positions for $n\ge2$. Repeat at larger widths to obtain any prescribed finite number of rounds.

A stronger test starts with a complete family of short-lived masks, closes under pointwise minima and deletes each left operand that lacks a current answer to some current right challenge. A long starter can survive any prescribed number of rounds at a suitable width. But at width 16 the pool of 1,164 shrinks to 355, whose best survival is two. A complete 26-mask subfamily of the initial pool has three. Discarding a right challenge can save a useful left mask. The search for a mutually compatible family therefore differs from pruning against the entire current pool.

### 9. [Selection from fixed-order hugeness](DD-selection.md)

The [earlier fixed-order attempt](../upper-bound-attempts/DD-fixed-hugeness.md) suggested separating selection from extraction. The draft uses ordinary huge measures in a finite chain supplied by $H(2)$. Composing the associated actions gives an arbitrarily long orbit through regular cardinals. Suffixes can realize all deletions on the orbit. A recursion on smaller widths and ordinal ranks admits partial records of values and inverse cuts.

The selection can cover a prescribed set of inputs at once. In the adaptive version it retains earlier observations and answers a new request on all inputs named so far. Replaying requests gives a countable family with answers on any finite test list and rank decreasing from the proper left parent. The proof does not extend each old square to every subsequently named point. On a long enough segment of the critical sequence of one ordinary huge embedding, one common test input chosen after the replies already defeats the corresponding simultaneous choice. The regular chain avoids this specific problem.

### 10. [Counting the generated first moves](DD-generated-order.md)

Restrict to the invariant order of first moves, with marker. A finite prefix through the desired orbit endpoint suffices by asking for all its inputs. Rank descent and finitely many demands also handle the case where the interval from the first move up to, but excluding, the requested endpoint has order type below $\omega\cdot2$.

Reuse the original splitting idea in the other direction. In successive orbit gaps there are $L_i$ disjoint copies of a particular earlier interval, where $L_2=L_3=1$ and $L_i=2^{L_{i-2}}$ for $i\ge4$. With one extra pass, finiteness of just one specified copy in the final gap suffices to extract the requested board. A separate estimate limits the possible middle points of a split in a gap of type $\omega+n$ followed by one shorter than $\omega^2$. Countability on its own gives neither bound. Rank decreases along left parents while first moves can be generated by following right parents.

### 11. [Reserving a copied interval](DD-reserving-a-copy.md) · [Reconstructed check](check-DD-reserving-a-copy.py)

Try to keep the generated order out of one copy $[w,e)$. An inverse test protects a missed interval given a suitable bound on the earlier values. Obtaining that bound inside an admitted partial record is a difficulty. A two-width construction instead lifts the smaller labels by replacing a last value $f$ by $e$, handling the identity and terminal cut separately. All except two active preparatory labels can avoid the copy, and this avoidance persists through successive answers taken from the left until a terminal label is reached.

The two exceptions can carry points from earlier intervals into the reserved one. Optional choices can populate the copy with any prescribed countable order type. A further inverse test excludes that example. The companion program was reconstructed for this collection from §3 and reproduces all 21,056 finite lifting cases reported in the note.

### 12. [Why the two sources cannot simply be avoided](DD-two-source-obstruction.md) · [Check](check-DD-two-source.py)

A single right first move forces many distinct answers entering the two source intervals. Trying to repeat the same avoidance rule farther back therefore fails. The first two open orbit gaps stay empty under the stated birth tests. For $o\to l\to m\to n$, the third gap consists precisely of the values $F(l)$ in $(m,n)$ for labels with $F(o)=m$. The proof locates the birth where the additional point can first appear.

A weaker sufficient condition is finite branching of projected answers on the first $\omega$ generated points together with descent of *least representative* ranks and the projected identity rule, allowing finitely many exceptions. These first points are known only after constructing the family. This led to thinning the completed family.

## IV. What would a failure of extraction have to look like?

### 13. [Thinning and minimum ranks](DD-thinning.md) · [Check](check-DD-thinning.py)

Suppose no subfamily retaining the starter has finitely many first moves below the required endpoint. Minimize the initial segment witnessing this failure, allowing a finite set of required labels. A diagonal thinning leaves an initial segment of type exactly $\omega$ that must stay infinite in every admissible subfamily retaining those labels.

For a proper projection to that segment, a minimum-rank representative already has no further visible outputs on the generated order. Lower ranks have a numerical output bound. The remaining obstruction involves different lifts of a common low action. One can repair a single square by dropping membership and rank, or lower ranks by changing the upper prescription. A 26-mask example shows why preserving both costs more. The next question was whether these conflicts could persist at every sufficiently late cutoff.

### 14. [Persistent conflicts and repair of a last value](DD-overlap.md) · [Check](check-DD-overlap.py)

They can. A single countable family with full forward squares forces overflow at every finite cutoff $n\ge2$, even with the right operand fixed. Every finite set of its labels nevertheless lies inside a finite family with full answers. The program checks the first five growth steps through cutoff 32. The induction proves persistence.

Two repairs weaken what an extraction must retain. A product itself answers certain pairs with earlier right first move. Also one can freely adjoin masks fixing a prefix and keeping at most one further entry. This permits lowering the last visible prescription during selection and repairing it later. In the absence of a low starter visible at the first limit, an obstruction now needs two consecutive prescriptions varying together. The later prefix proof bypasses that case.

### 15. [Taking prefixes instead of retaining whole labels](DD-prefixes.md) · [Check](check-DD-prefixes.py)

Permit a required witness to be shortened while retaining its first move and prescribed values. Partition the generated order into consecutive blocks of type $\omega$ and a possible shorter last block. If each proper label has at most order type $\omega$ of moved inputs with visible outputs, a local condition on outputs in the same block follows by requesting one square.

Take prefixes with finitely many moved visible inputs in their starting block. Each fixed left prefix has finitely many relevant demands there. Choose a lower-rank answer for each demand and cut it again. Different blocks admit direct answers. Finite branching and strict descent give finitely many generators, which can be closed under products and restricted to finitely many positions. This proves a sufficient extraction theorem without inverse equations. The more general local criterion is in §1.

In a minimal failure of the improved thinning procedure, a low-starting label is still visible **at** the first retained limit. An infinite list ending just before it is harmless. This concentrated the next investigation on inverse cuts at the limit.

### 16. [The least value at the first limit](DD-least-landing.md) · [Check](check-DD-least-landing.py)

Write $w$ for the first retained limit, $d$ for the requested last point and $v$ for the least visible $A(w)$ among masks starting below $w$. For a minimizer with $a=\delta A<w$ and $A(a)<w$, inverse comparisons give an ambient $a<t\le A(a)$ with $A(t)=w$ and $A^2(a)\ge w$. The preimage can have been deleted during thinning. The argument also bounds masks sharing that preimage and extends a rank argument to later limits.

If $v=d$, such a minimizer cannot have four visible passes from its own first move. For $k\ge4$ in this case the starter must saturate at $w$. Another label may still reach $d$ there, and the case $v<d$ remains. We therefore looked for information in the embedding construction beyond individually ranked answers.

## V. Can entire finite right monoids be transported compatibly?

### 17. [Simultaneous transport](DD-simultaneous.md) · [Check](check-DD-simultaneous.py)

The draft in [the overview, §3](README.md#3-the-strongest-proposed-upper-bound-argument) strengthens the record selection. A finitely generated monoid of crossing masks is finite. Choose a generator of least first move. Enough copies of it force a word to be a cut, and the remaining words split into boundedly many words on fewer generators. This makes it possible to ask for the multiplication and first-difference data of the whole finite right monoid together.

In one transport the first-difference law forces identical projected replies for right challenges with identical relevant projections. It forces the square at every first move of that right monoid even if no forward test was requested there. A 13-mask example, or 36 masks with all cuts, separates this extra law from the earlier forward and inverse tests. The note also excludes a simple attempt to feed each new free entry back by a product and bounds certain paths of successive low answers in the endpoint case.

For one fixed left mask $A$ and $w=\omega$, put $q=A^-(w)$. When $A$ starts low, $q$ is finite. Either one set of projected replies works for all finite enlargements, or a finite request can force a low entry past any specified integer. The latter can only occur in specified terminal gaps. If $A(q)$ is the marker there is a global choice. The remaining problem is compatibility **between** different requests when $A(q)$ is visible.

### 18. [Changing answers and an ordinal gap bound](DD-drift.md) · [Check](check-DD-drift.py)

The first counterexample handles one fixed row. It preserves multiplication, first differences and both equations everywhere on each finite right monoid. Every ordinary DD square can be solved, yet a particular projected answer has to change on larger requests. An answer reused on the left fails an inverse test. This left open the possibility of transferring an obstruction to that lower-ranked left row.

There is a restriction on doing so. If $G(i)=j$ and $F(j+1)$ is visible, the forward test at $i$ and inverse test at $j+1$ embed $[F(i),F(i+1))$ into $[F(j),F(j+1))$. With a suitable extension $B(q-1)<w$, unbounded variation may require a gap of type at least $\omega^2$. The note derives stronger bounds in two infinite-extension cases. It also gives a sufficient finite-generation condition for reusing ordinary answers and an obstruction to that factorization.

The surviving test case was $q=3$ and $B_n=(2,n)$. A large entry can occur above the visible input domain of the very mask to be used next on the left. The interval argument then has no corresponding visible endpoint.

### 19. [Failure of the proposed rank-transfer lemma](DD-transfer.md) · [Check](check-DD-transfer.py)

The full ZFC construction realizes that test case. It satisfies all the simultaneous laws, with every input allowed at once. Let $w=\omega$, $d=\omega^2+\omega$ and $s=d+1$. The starter $A$ has initial values $3,5,6,w$ and sends $w$ to $d$. For $B_n=(2,n)$, $n\ge7$, the forward tests at 0 and 1 force an answer $Y$ to obey

$$
\delta Y=3,\qquad Y(3)=6,\qquad Y(5)=A(n).
$$

The generator analysis forces $Y(4)$ finite and at least $n$. Since $P_3B_n=(2)$, first differences force this value on the projected answer to the *same* short mask $(2)$ in every such request. A uniform choice fails. Every proper answer in the problematic row has a global lower-rank transport. The only obstructed rows are $A$ and $P_d A$, and the latter rules out descent to any lower rank.

The certificate checks 60 generator types, 3,600 ordered type pairs and 315 dependencies. The ordinal formulas and parameter restrictions are justified separately in the note. A direct finite test with $A,B_7,B_9$ gives 33 visible points, 144 masks and 20,736 ordinary pairs. The general construction in §8 puts **any finite subset** in a finite submonoid solving all ordinary squares. Thus failure of rank transfer coexists with finite extraction.

### 20. [Reflecting the existence of shorter orbits](DD-witnesses.md)

A fallback approach asked whether more of the embedding information could provide witnesses exactly when later choices need them. Add to admission the truth of an existence test for a shorter orbit with given first move and first image in a specified interval at a smaller width. The draft argues that this test can be preserved and reflected, and that the resulting witnesses can be lifted into the working order.

There is a cost to realizing every such witness. For a $k$-pass starter $F$ with $a=\delta F$ and $b=F(a)$, each retained $p$ in $[a,b)$ then satisfies

$$
\operatorname{otp}(C\cap[p,b))\ge\omega^{k-1}.
$$

Reflect a shorter orbit past each previous first jump and add the disjoint intervals by induction. By comparison, an answer family generated solely from the starter and identity with births tested at $a$ has no first moves in $(a,b)$. The transfer example also relies on optional challenges with jumps in that gap. A useful next use of reflection may be to exclude a particular configuration at a smaller width while keeping the extra witnesses out of the retained order.

## Which negative results can be used safely?

| Failed approach | What remains possible |
|---|---|
| Repeatedly varying the shared cut, even with ranks 1 and 2 tested | Use the missing squares of full DD at other ranks. |
| Forcing a representation on the original positions | Change width, restrict to a generated order or use several masks per tag. |
| Getting classical growth from the six chosen equations alone | Use the remaining challenges of a complete board to control a period. |
| Deleting every left operand that cannot answer the current pool | Select a smaller mutually compatible pool, including fewer right challenges. |
| Forbidding all entries into both source intervals | Allow forced entries while keeping only finitely many relevant ones. |
| Inferring failure of extraction from conflicts at all cutoffs | Require one finite set of labels that cannot be accommodated together. |
| Passing every change of projected reply to lower rank | Use how a necessary challenge was generated, including which inputs forced it. |
| Adding all reflected witnesses to keep choices available | Use reflection for an individual exclusion without closing the retained family under witnesses. |

**Continue.** The first unresolved upper-bound step is to obtain enough closure for a single finite board from the selected family. The most informative test would start with finitely many indispensable masks and prove or refute that the answers they actually require can be kept within the prefix extraction criterion. The abstract counterexamples above do not decide this.
