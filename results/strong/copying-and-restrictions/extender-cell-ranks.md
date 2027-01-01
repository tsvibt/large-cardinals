> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/extender-cell-ranks.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# An ordinal calibration of the extender cell game

26 December 2026 · Research draft for review

Let $G$ be the copying game of [extender-cells.md](extender-cells.md). Write $G^-$ for its two-law version and $G^+$ for the version with marked factor maps. The two directions of the analysis lead to the same proposed arithmetic calibration.

$$
\boxed{\quad \mathsf{PA}\vdash
G^-\ \longleftrightarrow\ G\ \longleftrightarrow\ G^+
\ \longleftrightarrow\ \mathrm{Slow}(\mathcal T).\quad}
$$

$\mathcal T$ is a specific notation system of order type **the next epsilon number above the Bachmann–Howard ordinal** $H$. The last sentence asks for a uniform bound on lengths of finite descents with linearly growing term size. It is a single $\Pi^0_2$ sentence. All four equivalences refer to these particular presentations.

The two levels have different roles. The starts of the shorter retained blocks can represent the entire Bachmann–Howard order. The unrestricted top block can then form hereditary normal forms over those starts. The principal new observation in the lower bound is how to insert a missing start at precisely the right place using only one split.

I also obtain, for each of the three games,

* an upper proof in $\Pi^1_1\text{-}\mathsf{CA}_0$,
* an unprovability argument for Kripke–Platek set theory with infinity, using Fernández-Duque and Weiermann's bound on provably total functions,
* an implication over PA from the game to $\operatorname{Con}(\mathsf{PA}+\mathrm{Slow}_{<\Omega})$, where the added axiom restricts descent to the Bachmann–Howard part.

These are paper arguments. The accompanying program checks finite cases. The calibration and the transfer of the published lower bound have not been independently formalized. No priority claim is intended.

## 1. The rules being analyzed

Letters form a finite linear order. Nonempty active blocks $[p,r)$ have named endpoints, with $\infty$ allowed at the top. Each right endpoint is strictly below the next start. An address $u=(a,b)$ needs $a$ active and $b\le a$, possibly in an earlier block or gap. Write $p_u$ for the start at $a$. The head of a registered partial row is $h_u=u(p_u)$. Heads must be written at registration. Conditions on partial functions apply where the involved cells exist.

For $G^-$ the two laws are as follows.

1. Rows increase strictly, fix letters below their start and satisfy $a<h_u$.
2. In a single block, $u<v$ lexicographically implies $h_u<h_v$ and $u(h_v)=h_v$.

For $G$ impose head order and head fixation across blocks as well, inflationarity, pointwise comparison within each block, fixation of later starts, and commutation of rows from different blocks. For $G^+$ also impose the marked factor rules in Section 6 of the preceding note. In particular the factors are filled and transported, but only ordinary cells can be played.

Start with one letter $p$, one block $[p,\infty)$ and no entries. For a fixed $n\ge1$, the keeper performs $n$ fills per turn. A fill completes all addresses and inputs on the alphabet at its start, with outputs the only additions. Keep old entries and block endpoints.

The player chooses a written cell $u(x)=y$, with $x$ strictly below the preceding output if one exists. Temporarily complete $e=u$ on the current alphabet $A$. Use $A\cup e[A]$ next. Copy the pre-completion table, all addresses and all endpoints by $e$, fixing infinity. Also keep the old block prefix $[p_u,a)$ if nonempty and the old rows with first coordinate below $a$ on all their old arguments. Require agreement and the table laws. The next bound is $y=e(x)$. The keeper wins when no move exists, and loses on failure or infinite play. Each principle asks for a finite winning tree for every $n$.

## 2. One notation system for both arguments

### Finite definition

A full term is the empty list $0$, or a list of pairs of full terms

$$
A=((A_1,B_1),\ldots,(A_m,B_m)),\qquad A_1>\cdots>A_m.
$$

Read this as $\sum_i\Omega^{A_i}\sigma(B_i)$. Each coefficient is positive. Write $\sigma(B)$ also for the full singleton $((0,B))$. These singletons together with $0$ are called small terms. Use the following two orders on arguments.

* $A<B$ is lexicographic comparison of lists, shorter prefixes first, using $<$ on the first coordinate of a pair and $\prec$ on its second.
* $A\prec B$ means $\sigma(A)<\sigma(B)$. Write $S(A)=\bigcup_i(\{B_i\}\cup S(A_i))$. If $A<B$, then
  $$
  A\prec B\quad\Longleftrightarrow\quad
  (\forall C\in S(A))\, C\prec B.
  $$
  In case this fails put $B\prec A$. Identical terms tie. For $B<A$ interchange them.

The support $S(A)$ descends through exponents and stops at each coefficient. Its members are **arguments** of the positive coefficients. Their own dependencies are installed separately. Write $k(A)=\max(\{0\}\cup\{\sigma(C):C\in S(A)\})$.

These comparisons are primitive recursive by decreasing syntax size. The following finite verification is useful for working over PA. On a finite subterm-closed collection, repeatedly take the $<$-least remaining argument all of whose supports have already been emitted. The output order is $\prec$. Indeed, when the smaller of two arguments in $<$ is emitted first, its supports have preceded both. When the larger is emitted first, the smaller still has a support at or after the larger. This is precisely the recursive comparison rule, by induction on total size of the pair being compared. To avoid assuming linearity in this argument, work in stages of increasing maximum tree size. The full order at one stage uses only the two previously verified orders on proper subterms. The finite emission argument gives the new collapsed order and agrees on the old terms. Hence both are linear, and every member of $S(A)$ precedes $A$ in $\prec$.

For counting, put $|0|=1$ and $|A|=1+\sum_i(1+|A_i|+|B_i|)$. Define

$$
\mathrm{Slow}(\mathcal T):\quad
\forall k\ge1\ \exists m\ge1\
\neg\exists A_0>\cdots>A_{m-1}\quad
\bigl(\forall i<m\;\; |A_i|\le k(i+1)\bigr).
$$

The inner test is primitive recursive by bounded generation. Equivalently take the greatest eligible term at every step below the last. Its run lasts at least as long as any permitted finite descent, by induction. Write $\mathrm{Slow}_{<\Omega}$ for the restriction to small terms. The full notation $\Omega$ is the term $\Omega^1\cdot1$ with $1=\sigma(0)$.

### Identifying the order type

For the standard interpretation first take $\Omega$ uncountable. The function $\sigma$ is the collapse into positive ordinals, also written $\mathbb B$. It is the least positive ordinal above $k(A)$ closed under earlier collapses whose coefficients are below it. Fernández-Duque and Weiermann give the comparison, range and successor rules in [*Fundamental sequences and fast-growing hierarchies for the Bachmann–Howard ordinal*, Section 3](https://arxiv.org/pdf/2203.07758). In particular $\sigma(\beta)=\beta+1$ for $\beta<\Omega$, and the range on arguments with hereditary coefficients below $H=\sigma(\varepsilon_{\Omega+1})$ is exactly the positive ordinals below $H$. Their [*Fast Goodstein walks*, Section 10](https://doi.org/10.1112/blms.13210) identifies this supremum with the usual Bachmann–Howard ordinal.

Thus the small terms have type $H$. To see why finite syntax suffices, for a given positive value below $H$ take its collapse argument. All hereditary coefficients are strictly below the value. Recursively expand them, using the finite hereditary base-$\Omega$ form for the argument. Conversely the closure and range statement places every finite small term below $H$.

Now compare **full** terms. They are freely the hereditary base-$\Omega$ forms with coefficients in the small order. For their order type we can read the formal base as $H$, keeping the original ranks of the coefficients. This is an order calculation, with no redefinition of the collapse. $H$ is an epsilon number. For example, in the equivalent principal collapse $\vartheta$, each $\vartheta(\Omega+\xi)$ for $\xi<H$ is an epsilon number below $H$. This follows from closure under $\vartheta(\beta)\ge\omega^\beta$ for countable $\beta$ below the value. These values increase strictly by the coefficient condition. Thus $H$ is closed under the epsilon enumeration below it, so $\varepsilon_H=H$. See also [Van der Meeren, Rathjen and Weiermann, Definitions 10–12 and Lemma 2](https://eprints.whiterose.ac.uk/id/eprint/105924/1/An-order-theoretic-characterization-of-the-Howard-Bachmann-hierarchy---Van-der-Meeren,-Rathjen,-WeiermannA.pdf).

Base-$H$ normal forms of finite hereditary depth exhaust the ordinals below the first fixed point of $\alpha\mapsto H^\alpha$ above $H$, by taking successive towers. Since $H=\omega^H$, this is the next epsilon number above $H$, namely $\varepsilon_{H+1}$. This identification is external. The PA reductions below use the explicit syntactic order alone.

## 3. Lower bound by inserting block starts

We show that a winning tree bounds every controlled descent in the full order. The argument works against every keeper and uses only the two laws of $G^-$.

### Words inside one block

Inside a block starting at $p$, an external symbol is represented by an already named letter strictly below $p$. For an ordered selection of coefficient labels $b_C$ representing $\sigma(C)$, translate a full term $A$ into the word

$$
F(A)=\big((F(A_1),b_{B_1}),\ldots,(F(A_m),b_{B_m})\big).
$$

Evaluate an empty word as $p$, and a word with first key $(s,b)$ and tail $z$ as $[\operatorname{val}(s),b](\operatorname{val}(z))$. In particular coefficient labels occur only as second coordinates. The first coordinates refer to computations in the current block.

When the involved calculations are written, a further fill certifies comparison in the full term order. Equal first keys reduce the comparison to the tails by strict increase. For unequal leading keys, every row of the smaller word is earlier than the larger leading row. All these rows fix the larger head by the extra fill. Applying the smaller word from the bottom therefore stays strictly below that head. The larger word reaches at least its head. The comparisons of the first coordinates are the same argument on smaller syntax. This also proves equality of repeat evaluations. Zero is smaller than every nonempty evaluation.

Every local exponent of a nonempty term and every proper suffix is strictly smaller than the whole. For the leading exponent this follows by induction on its own leading exponent, with the empty case immediate. Consequently if $F(D)$ has already been evaluated below a block's endpoint and $A<D$, we can evaluate $F(A)$ there as soon as its external labels are present. Form one new word node at a time starting from subterms. Its row index is active by the previous comparisons. One further fill compares the newly formed value with the stored $F(D)$, putting it below the endpoint too. This proof allows a smaller term to have arbitrarily greater syntactic depth.

### The insertion lemma

Store a finite set of installed arguments in order $\prec$. Each $A$ has a distinct block starting at $b_A$ representing $\sigma(A)$. Inside it keep the complete evaluation $v_A=\operatorname{val}_{b_A} F(A)$ and the endpoint

$$
W_A=h_{(v_A,v_A)}>v_A.
$$

All support arguments of an installed argument have already been installed. Maintain one additional unbounded block at the top.

To install a missing $A$ whose supports are present, let $D$ be the least installed argument above $A$ in $\prec$. Use its block, or use the unrestricted top if there is no such $D$.

**The crucial implication is $A<D$ in the full order.** Every member of $S(D)$ is installed below $D$ and hence strictly below $A$ in $\prec$, by the choice of $D$ and the fact that $A$ is absent. If $D<A$ in the full order, the comparison rule would give $D\prec A$. Equality is excluded. This proves the claim.

Every label required for $F(A)$ is already below the selected start. Evaluate it there, obtaining $v$, and write $W=h_{(v,v)}$. In the bounded case $v<v_D$, whence $W<W_D$ by head order. Now play row $(W,W)$ at a separately chosen legal input. It is an active address. The retained prefix has old start $b_A$ and endpoint $W$. All rows computing $v,W$ are retained because their first coordinates are at most $v<W$. Its support labels are below the split start and fixed. The old selected block continues in the copy with a new, higher start. All previously installed blocks and their calculations transport by the same increasing map. There is no other designated start between the new block and the continuing one.

This verifies the entire invariant. In particular no assumption is made that labels of a later block remain stationary when an earlier one is split. One insertion costs one split once its word has been formed.

### Fitting the calculation into legal moves

There is no extra time allowance in the game. To obtain the necessary turns from the table itself, represent a current term $A_i$ by $Y_i=\operatorname{val}_p F(A_i)$ in the top block. Set $r_i=(Y_i,Y_i)$. Play inputs

$$
r_i^{\,m_i}(p),\quad r_i^{\,m_i-1}(p),\quad\ldots,\quad r_i(p).
$$

At each step use the transported versions of these expressions. The input decreases strictly within a phase since $r_i(p)>p$ and $r_i$ increases strictly. If $A_{i+1}<A_i$, then $r_{i+1}<r_i$ in that same top block. Every finite iterate of the new row at $p$ lies below $h_{r_i}$, since the new row fixes that head. This verifies the transition even when the new phase is much longer. The row **played** at each such input is free to perform a required insertion or an idle split at the first top address $(p,p)$.

Here is a generous explicit budget. Suppose $|A_i|\le s_i=k(i+1)$. Use $n=128(k+1)$ fills per turn, a startup phase of $m_{-1}=16k$ moves and phases $m_i=16k(i+2)$ for $i\ge0$.

* For startup take $Y_{-1}$ to be $k+1$ applications of $z\mapsto h_{(z,z)}$ to the initial $p$. All initial iterates of its row fit in the first $n$ fills. This value dominates every eventual top evaluation of a size-$k$ word, even with new external labels. Induct on word size, comparing the first index with the previous diagonal value, then use fixation of the new diagonal head. The tower transports at every step.
* During phase $i-1$ prepare $A_i$. Traverse its expanded syntax with dependencies first. Across all new installations and the top evaluation, the number of local word nodes to form is at most $s_i$. Each pair node belongs to one local calculation, and a second coordinate starts the separate calculation of a coefficient. Repeated support arguments can be shared. There are at most $s_i$ installations. Allow a whole turn per local node for forming it and certifying comparisons, and another per installation to form the endpoint and make its jump. Empty words are starts. If a turn is used only for calculation, split at $(p,p)$ in the top block. This harmless jump retains no new active block and transports all designated data.
* Building the coming $m_i\le32s_i$ iterates requires at most $s_i$ more turns at 32 consecutive fills per turn. They too transport exactly. Every turn has many spare fills to register rows, check head comparisons and write the actual played cell at the current input. In particular, a newly selected insertion row is written **on that input** before the choice. All computations are ready before the $16s_i$ turns of phase $i-1$ run out. Use idle jumps in leftover turns.

For any finite descent, the schedule gives a play at least as long as the descent, and the tree covers every such play. The proof is finite induction on the syntax and the played prefix. Extra letters from optional factor maps cannot interfere. This proves the lower direction for all three games without a monotonicity assumption about changing the allowed fills.

## 4. Upper bound by permanent ranks

The earlier ordered-word construction proved termination by analyzing a hypothetical infinite tree of component identities. The following replacement assigns ranks at each finite stage. It covers ordinary and decorated cells.

### The explicit keeper, recalled

A letter in a component is a finite weakly decreasing word of keys $(s,t)$, with $s$ a local letter and $t\le s$ either local or an external letter from an earlier component. All local arguments are proper subterms. Earlier components precede later ones. The empty word is first locally. For factors use three versions $u^-<u^0<u^+$ of each key, ordered first by $u$. Use neutral keys for ordinary rows. Denote a singleton by $\langle u\rangle$.

The initial component is unrestricted. A component born at a split $u=(a,b)$ consists of words below $\langle u^0\rangle$ with active letters those below $a$. The part after the active interval is kept. An entirely inactive component is allowed in the representation. The actual finite board names only required letters and nonempty active intervals.

Act on a local word by prefixing the row's neutral key if the word is empty or its leading key is at most that key. Otherwise fix the word. Write $L_u$ for this map, extended as the identity on other components. This strictly increasing map has local image the tail beginning at its head. These formulas give the table laws immediately by lexicographic comparison. For $G^+$ the marks are the minus and plus singleton words. A factor $K_{uv}$ fixes the region below the minus singleton of $u$, changes a leading $u^-$ to $u^+$, and acts on the tail from $u^0$ by $L_v L_u^{-1}$. It fixes other components. The middle image is below the minus singleton of $v$, and the tail maps compose by cancellation. This gives the factor equations.

Insert a new left component immediately before the component split. The continuing component retains its identity. The copy inclusion $C$ preserves syntax, component identities and external references. The old-letter inclusion $I$ equals $C$ away from the selected component. Within it, old words below the splitting head stay in the new left component in the old syntax. Words beginning with the splitting key go to the copy of their tail. Larger leading keys go to the copy of the whole word. These three regions are in order, and

$$
I(L_u(w))=C(w).
$$

Copied equations hold by substitution. Retained rows with first coordinate $<a$ preserve the left region and fix the rest. So do retained factors with both first coordinates $<a$. This proves compatibility for old entries. Only finite words and previously named syntax are needed to implement this response.

### Coding a local word

Assign every component other than the root an interval with small endpoints $L<U$ in the notation of Section 2. Give the root ranks at or above $\Omega$. To code a word $w$, use the already assigned ranks of any external references in it. Let $W(\varnothing)=0$. For a decorated key $(s,t,i)$ with $i=0,1,2$ for minus, neutral and plus, put

$$
\begin{aligned}
B(t)&=\begin{cases}
\operatorname{rank}(t)&t\text{ external},\\
\Omega+W(t)&t\text{ local},
\end{cases}\\
A(s,t)&=\Omega^{W(s)+2}+B(t),\\
J(s,t,i)&=\Omega^{A(s,t)+1}+i,\\
W(w)&=\sum_{(s,t,i)\text{ in }w}\Omega^{J(s,t,i)}.
\end{aligned}
$$

For the undecorated game use only the neutral value $i=1$. Virtual plus keys may still be used to compute upper bounds. These are hereditary normal form operations. For instance $\Omega+W(t)$ is $\Omega$ for the empty word and $W(t)$ for every nonempty local word. Equal exponents in the last sum produce finite coefficients.

The code strictly preserves order. Indeed $B(t)\le\Omega+W(s)<\Omega^{W(s)+2}$, and distinct decorations receive distinct exponents. Lexicographic comparison therefore agrees with the ordinal sums. The singleton of any key is above its first coordinate. All inequalities can be proved on the finite syntax, including $Z<\Omega^{Z+1}$ by inspecting the leading exponent. Every hereditary coefficient of $W(w)$ is bounded by a finite numeral or an external rank plus a finite numeral. In particular it is below any small limit greater than every external rank in the word.

### Opening a new interval

At a split with first coordinate $a$ in a component, let $\rho$ be the upper endpoint of the immediately preceding component, or $1$ if none exists. Compute using the old syntax

$$
R=W(\langle(a,a,+)\rangle)+1,\qquad
T=\Omega^R\rho,\qquad
L=\sigma(T),\qquad U=\sigma(\Omega^R(\rho+1)).
$$

These are the parameters for the **new left** component. $R$ is strictly increasing in $a$. A word $w$ in this new component satisfies $W(w)<R$ because its cap has first coordinate $a$ and second coordinate at most $a$. This stays true as the external order grows. Set

$$
\operatorname{rank}(w)=
\begin{cases}
\Omega^{W(w)+1} & \text{in the root},\\
\sigma(T+W(w)+1)&\text{in a component with parameter }T .
\end{cases}
$$

Here are the invariant checks. For a full argument $D\ge\Omega$, $\sigma(D)$ is a limit. In the finite order proof, if a small $\gamma<\sigma(D)$, the rule gives $\gamma+1=\sigma(\gamma)<\sigma(D)$. Thus finitely many successors of a smaller coefficient stay below this boundary.

1. We have $\rho<L<U$. The first inequality is the support rule. The argument of $U$ contains $\rho+1$ and all hereditary coefficients of $R$, so the comparison rule gives the second inequality.
2. For $X=T+W(w)+1$, the appended tail is below $\Omega^R$, since $W(w)<R$. Thus $T<X<\Omega^R(\rho+1)$, and $X$ still contains all hereditary coefficients of $T$. Hence $L<\sigma(X)$. All external ranks in $w$ are below $L$. Consequently $k(X)<L$ by the coefficient estimate and the limit property. This gives $\sigma(X)<U$ and strict increase within the component.
3. Suppose the selected component itself was born with first coordinate $c$. Its cap is still represented by the copied word with first coordinate $c$, and $a<c$ is required to play. Thus $R_{\rm new}<R_{\rm parent}$, using the current readings of both words. All earlier external ranks and $\rho$ lie below $L_{\rm parent}$. The argument of $U_{\rm new}$ is less than $T_{\rm parent}$ and its coefficients are below $L_{\rm parent}$. Therefore $U_{\rm new}<L_{\rm parent}$. In the root the corresponding inequality is just $U_{\rm new}<\Omega$.
4. All parameters of continuing components stay fixed. Every transported word keeps its syntax and the ranks of its external references. This can be checked moving from left to right through the old components. The first coordinate of an old cap may be referred to after its original birth. It keeps its original $W$ by the same check. New earlier letters fit beneath the unchanged $L$ by item 3. No renumbering of old ranks is required.

This completes the induction on the finite play. The bound after using input $x$ is precisely its copy $C(x)$ in the new representation. Its rank equals the old rank of $x$. Thus **ranks of successive inputs strictly decrease in the full term order**. Ordinary old letters that were not transported need not keep their ranks.

### From finite frontiers to a tree

For fixed $n$ generate the entire finite frontier at each depth using this keeper. If there is a move at depth $i$, let $M_i$ be the maximum rank of an input chosen at that depth, across all branches. If both frontiers are nonempty, every child has rank strictly below its own parent, so $M_{i+1}<M_i$. An empty frontier certifies a finite winning tree, including the final fills.

The algorithm through depth $i$ is primitive recursive in $(n,i)$. Each fill, syntactic substitution, normal form calculation and finite branching step is primitive recursive. Ranks and component parameters can be carried in the finite state. The number of rounds is bounded in advance when computing a frontier. Their sizes can grow much faster than the linear budget. The following padding handles that issue without an infinite-branch principle.

## 5. Adjusting the size bound

For any fixed primitive recursive size envelope $f(e,i)$, the finite descents with $|A_i|\le f(e,i)$ have a length bound for each $e$ assuming $\mathrm{Slow}(\mathcal T)$. The conversion works in PA for each fixed envelope. It only needs a size estimate, even when there is no primitive recursive procedure for choosing a particular descending sequence.

Use a primitive recursive $h(N)$ bounding $f(e,i+1)$ for $e,i\le N$. The slow-descent lemma gives a fixed finite $r\ge1$ and polynomials $g(N,m)<\omega^r$ decreasing for $0\le m\le h(N)$, with coefficients bounded by $C(N+m+1)$. See [Rathjen, *Goodstein revisited*, Lemmas 3.2–3.3](https://arxiv.org/pdf/1405.4484). For the coefficient estimate one can start a clock at $N+2$, decrement the lowest positive digit and reset all lower digits to the clock, advancing the clock each step. Consuming one unit at level $j$ advances the clock from $t$ to at least $F_j(t)$, for $F_0(t)=t+1$ and $F_{j+1}(t)=F_j^{\,t}(t)$. Start one level above a fixed level majorizing $h$. The extra level supplies the requisite number of steps, and only a fixed number of digits occur.

Read the same digits in base $\Omega$ as $g^*(N,m)<\Omega^r$. For $N=e+i+2$, replace term $A_i$ by the block

$$
\Omega^r\cdot A_i+g^*(N,m),\qquad m=0,\ldots,h(N).
$$

Every block descends and different blocks stay ordered. In normal form the product just replaces each top exponent $a$ with $r+a$, which adds $r$ to finite exponents and leaves infinite ones alone. It increases expanded size by at most a constant factor depending on $r$. The suffix costs $O_r(N+m+1)$ symbols because finite successors have unary $\sigma$ codes. By the start of block $i>0$ the preceding block has already paid at least $|A_i|$ steps. The initial term is covered by $f(e,0)$. Hence the padded descent has a single linear size bound with a primitive recursive multiplier in $e$. Its length is at least the original length.

Apply this to the primitive recursive maximum-frontier family of Section 4, defining an arbitrary default after extinction. Some frontier must be empty. This proves the upper direction over PA for all three games.

## 6. Consequences for familiar theories

### An upper proof in second-order arithmetic

Here is an independent way to locate the upper bound without assuming the full-order descent sentence as an axiom. Work in $\Pi^1_1\text{-}\mathsf{CA}_0$. Cut out the well-founded initial part $P$ of the small order. Let $\mathcal T(P)$ consist of full terms with every hereditary coefficient in $P$.

This latter order is well-founded. Take its well-founded initial part $Q$, again by $\Pi^1_1$ comprehension. Induct on finite tree size to show every term in $\mathcal T(P)$ belongs to $Q$. All its exponents belong to $Q$ by induction. In a descent below that term all exponents would be bounded by its leading exponent, hence lie in $Q$. Such terms are decreasing finite lists of keys in the well-order $Q\times P$ with lexicographic order, compared as Cantor sums. Those lists form a well-order. The elementary fact used here is available in arithmetical comprehension: from an infinite strict descent of weakly decreasing lists, the first key eventually stabilizes, then the second, and so on. None of the stabilized prefixes can exhaust a cofinal tail of the lists. The resulting nonincreasing sequence of keys eventually stabilizes too. Beyond that point the unbounded growth of an identical final run contradicts strict lexicographic descent, since one can take the first list after the prefix stabilized and inspect its finite remaining run.

If a small term were outside $P$, a least-size such term would have the form $\sigma(A)$ with $A\in\mathcal T(P)$. Now take the least full $A$ in that well-order producing a value outside $P$. Since $P$ is the well-founded initial part, there is a term outside $P$ strictly below $\sigma(A)$. Choose such a small term $\sigma(B)$ of least syntax size. Its supports are all good, so $B\in\mathcal T(P)$. Since $k(A)$ is in $P$, it is below $\sigma(B)$. The comparison rule forces $B<A$, a contradiction. Thus all small terms are good and the full order is well-founded. The maximal controlled descent proves $\mathrm{Slow}(\mathcal T)$. This argument establishes an upper theory without claiming it is the weakest possible standard subsystem.

### Why KP with infinity cannot prove the game

This is a metamathematical application of a published theorem. It is useful to spell out the size check, since even two recursive linear orders of the same order type need not have equivalent descent assertions over a weak base.

Use exactly the positive collapse $\mathbb B=\sigma$ of Fernández-Duque and Weiermann, [*Fast Goodstein walks*, definitions 10.1–10.4 and Theorem 10.5](https://doi.org/10.1112/blms.13210). Let $F(n)$ be the number of steps from $\sigma(\Omega_n)$ to zero using their successive fundamental-sequence indices $1,2,\ldots$, where $\Omega_n$ is the height-$n$ tower from $1$. Their theorem says that if KP proves totality for a $\Sigma^0_1$ relation, its least witnesses are eventually strictly smaller than $F(n)$.

**Size of a step.** The actual terms at step $i$ in those walks have a primitive recursive size envelope $f(n,i)$ in our syntax. Here are details of the bound. Only a bound in the standard natural numbers is needed.

* The initial tower and its collapse have size linear in $n$. Every positive coefficient has a single $\sigma$ argument in our representation. The predecessor of a countable successor removes a $\sigma$ at a small argument. Subtracting one from a general successor changes its final countable coefficient this way or deletes that coefficient.
* The ordinary bracket substitution and terminal part in their Definitions 3.2–3.3 follow one terminal path through a base-$\Omega$ normal form. They copy prefixes, replace a terminal limit coefficient, remove a successor, or descend into an exponent. If a successor coefficient is split, the old exponent may be written twice. The parameter is inserted without any recursive computation on it. Thus a fixed primitive recursive bound $b(s,t)$ suffices for input size $s$ and parameter size $t$. For instance, allow a doubling of the current size plus $2(s+t+10)$ at each of $2s+2$ levels.
* In Definition 10.2 the auxiliary zeroth value is zero, a terminal coefficient, or one collapse of the predecessor of the original argument. Its size is bounded by a fixed linear function of the input size. It is immaterial for this estimate which of the defining cases holds. When the terminal part is $\Omega$, each further auxiliary iterate applies **one ordinary bracket with the original fixed template** and adds one collapse. There are at most the specified index $j$ such iterations. A primitive recursion of length $j$ with the bound $b$ suffices.
* For countable terminal part, Definition 10.3 recursively steps the proper terminal coefficient of the argument or its truncation. Reassembly uses the same ordinary bracket and possibly appends the auxiliary zeroth value, followed by a collapse. If that value is nonzero the truncation is a multiple of $\Omega$. Substituting a countable terminal part there still gives a multiple of $\Omega$ or zero, except for a possible final unit from an exponent falling to zero. Thus appending the countable auxiliary value needs no general algorithm for sums of two arbitrary collapsed terms. A final $1+\gamma$ is $\gamma$ for infinite $\gamma$ and an ordinary successor for finite $\gamma$. If the auxiliary value is zero there is nothing to append. The small-argument case simply returns the predecessor.

For clarity, the only nested call of the full stepping operation in the last case is on a coefficient represented inside the original argument. Its size strictly decreases. One can first bound all ordinary substitutions and the $j$-fold iteration by a monotone primitive recursive function of $(s,j)$. Enlarge that bound to allow the output of the one smaller recursive call as a further input to the bracket and the final reassembly. Iterating this enlarged size bound $s+1$ times bounds a whole step. Finally iterate the one-step bound for $i$ steps with successive indices. This gives the asserted envelope. In particular this size argument uses neither the totality of their fast-growing base-change functions in PA nor an unproved effective change of notation between two presentations of $H$.

**Domination.** Pad those finite walks by Section 5. There is a primitive recursive multiplier $q(n)$ such that a controlled full descent at budget $q(n)$ lasts at least $F(n)$ steps. If KP proved $G$, it would prove $\mathrm{Slow}(\mathcal T)$ by the PA reduction. It would then prove for each $n$ existence of a length $m$ at which no such controlled descent of $m$ terms exists for budget $q(n)$. This predicate on $(n,m)$ is primitive recursive. Its least witnesses strictly exceed $F(n)$ in the standard natural numbers, contrary to Theorem 10.5. The argument applies to $G^-$ and $G^+$ too.

This yields a nonprovability result. It does not give a formal implication to $\operatorname{Con}(\mathsf{KP})$ over PA.

### Strictly more than the small-term control

There is a separate formal comparison that avoids any assumption about translating KP proofs:

$$
\mathsf{PA}\vdash G\longrightarrow
\mathrm{Slow}_{<\Omega}\ \land\
\operatorname{Con}(\mathsf{PA}+\mathrm{Slow}_{<\Omega}).
$$

The first conjunct follows by restriction. For the second let $L(k,t)$ mean that the greedy small-term descent at budget $k$ still has a term at position $t$. This is a fixed primitive recursive predicate. A putative contradiction gives a PA proof of $\exists k\forall t\, L(k,t)$. Apply the standard primitive recursive translation to a locally correct cut-free infinitary derivation of height below $\varepsilon_0$. See [Freund, *A note on iterated consistency and infinite proofs*, pp. 3–4](https://arxiv.org/pdf/1709.01540) for this use of Buchholz's notation system. Use a fixed definitional predicate for $L$ with evaluated closed literals.

As in Section 5 of the preceding cell note, follow a path on which every literal is false. Pass through repetitions and witness inferences. At an omega-rule for $\forall t\,L(k,t)$ hold the node fixed and step the greedy descent. As soon as a term is missing, take the premise for that $t$. The new literal is false, and a true literal axiom is impossible. The one-step transition is primitive recursive. Initialize the descent when entering an omega-node, and use zero at other nodes. The pair consisting of the proof height $\alpha$ and the current small term $\beta$ decreases strictly at each machine step.

Embed these pairs in the full order by

$$
(\alpha,\beta)\ \mapsto\ \Omega^{J(\alpha)+1}+\beta,
$$

where $J$ replaces $\omega$ by $\Omega$ throughout the finite Cantor form for $\alpha$, retaining finite coefficients. The result is a fixed primitive recursive descent family with proof-code parameter if there is a putative contradiction. Section 5 gives the contradiction to $\mathrm{Slow}(\mathcal T)$ within PA. This explains why the unrestricted top block matters, even when the retained blocks alone have already reached the Bachmann–Howard scale.

## 7. What this settles and what it leaves open

The proposed equivalence concerns *controlled finite descent in the given notation*. It does not identify the proof-theoretic ordinal of the theory $\mathsf{PA}+G$, and it does not equate that theory with KP or a comprehension scheme. The proof never needs to encode arbitrary instances of another search problem in the game. It uses the freedom to play a row chosen independently of the input, and the fact that a split leaves the smaller calculations in place.

The simulation in the upper bound gives each component an interval protected from all its future descendants. The lower bound explains why the cost of reserving these intervals was substantial. Whenever all smaller dependencies have already been installed, the one permissible location immediately before the next larger argument is precisely the location made available by a legal split. This is the comparison rule for the collapse in finite form.

For the large-cardinal program this remains far below the desired strength. It does demonstrate a substantial arithmetic consequence of copying alone. Even the two-law version suffices, and adding the specific factor maps leaves the result unchanged. I would keep the cell game as a calibrated example and look elsewhere for strong-cardinal strength.

### Reproducible checks

Run `python3 check-cell-ranks.py` with assertions enabled. The program checks 139 terms under both orders, compares the recursive order with dependency-first enumeration, tests 6,950 insertions in 50 different dependency orders, and checks 572 letter ranks in eight decorated components. Of those insertions 6,672 are below an existing cutoff. The program checks these order calculations, not complete strategy trees or the metamathematical reductions.
