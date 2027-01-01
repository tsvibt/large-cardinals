> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-research-handoff.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 19 links remapped; reading instructions and a layout remark restated or cut; the link to the program criteria now points to the public criteria page. Not peer reviewed.

# Delayed deletion and Laver tables

**Research overview · 25 December 2026 · Comparison over Peano arithmetic**

Does the ability to copy a finite filtering operation, with the first deletion in exactly the right place, already have the strength of a coherent algebra of elementary embeddings?

**Current answer.** LT says the periods of the first rows of the classical Laver tables are unbounded. DD asks for arbitrarily many surviving passes of a finite mask. We have a direct proof of $\mathrm{LT}\Rightarrow\mathrm{DD}$. We have neither a proof of $\mathrm{DD}\Rightarrow\mathrm{LT}$ over Peano arithmetic nor a separation. Several stronger statements about individual boards are false. Our strongest proposed lower bound, arithmetic soundness for ZFC with a family of stationary partition axioms, still needs independent review.

## 1. The entire finite principle

A mask of width $s>0$ is a string of $s$ bits. Start with the list $0,1,\ldots,s-1$. A mask keeps the items under its 1s. Close up the list after each pass and use only the corresponding initial part of the next mask.

A board is a set of masks of one width. For **every ordered pair** $A,B$ on it, including equal masks, there must be some mask $C$ on it satisfying both rules.

1. Applying $A$ then $B$ gives exactly the same list as applying $C$ then $A$.
2. The first item deleted by $C$ is the first item that survived $A$ and was then lost to $B$. If there was no such item, $C$ keeps everything.

Call such a board **complete**. Every answer can itself be used in either role in later challenges. Different challenges need no globally coordinated choices.

> **Delayed deletion (DD).** For every $k$ there is a finite complete board containing a mask whose first bit is zero and which, used $k$ times in succession, still leaves a nonempty list.

For example, the starter 01101 leaves $(1,2,4)$, then $(2,4)$, then $(4)$, then nothing. An answer to its first self-challenge is 10101. This deletes 1 first and leaves $(0,2,4)$, on which 01101 keeps $(2,4)$. The starter extends to a complete board of 26 masks. That same board admits no way to choose one answer for each visible pair satisfying left distributivity everywhere. The original DD note gives the two conflicting tests.

### How to read this overview

**For the strength question**, read §§2–4, then §8. **For the algebraic reversal**, read §§5–7. Section 9 gives the state of play. Section 10 links to the detailed notes. Section 11 reproduces the last finite test.

The main distinction to preserve is between improving a particular witness and proving an arithmetic implication. A reversal can discard every mask, change width and starter, or spend more than $k$ DD passes to obtain $k$ classical passes.

## 2. Why the deletion rule matters

### From embeddings to masks

The program looks for a distinctive relationship supplied by large cardinals, a simple finite object retaining it, and an observable whose growth comes from that relationship. Here the model is application of elementary embeddings in a setting where it is defined. Writing $j(\ell)$ for application, we have

$$
j(\ell)\circ j=j\circ\ell,\qquad
\operatorname{crit}(j(\ell))=j(\operatorname{crit}(\ell)).
$$

A mask $a$ is the increasing list of positions it keeps, indexed from zero. Write $a(i)=s$ if the entry is missing, including $a(s)=s$. Let $d(a)$ be its first moved index, or $s$ for the identity. Write $ab=a\circ b$. The $i$th output after filtering by $A$ then $B$ is $a(b(i))$. Thus the two rules and the survival test are exactly

$$
ca=ab,\qquad d(c)=a(d(b)),\qquad
d(h)=0,\quad h^k(0)<s.
$$

The first two equations say that $c$ copies the arrows of $b$ onto the positions selected by $a$ and fixes *every* position below the new first move. If that first move is visible, any later start would fix $a(d(b))$ and violate the first equation. This explains “delayed”.

**Control experiment.** Drop the second equation. A board containing just the mask that deletes position 0 works at width $k+1$. With the rule, the least widths $w(k)$ for $k=0,1,2,3$ are $1,2,3,5$. The current project bound for four passes is $w(4)\ge263$ when defined. The earlier bound of 257 is superseded. The much larger estimate in the trimming note requires an extra hypothesis.

### The classical upper bound

At level $n$ the Laver table has tags $1,\ldots,N=2^n$, with $N$ representing zero. Addition is cyclic. Its product satisfies $i\star1=i+1$ and left distributivity. These give the recursion $i\star(j+1)=(i\star j)\star(i+1)$. Let $p_n$ be the least positive period of row 1. **LT** says the $p_n$ are unbounded.

Set $v(N)=n$ and otherwise use the two-adic valuation. [The classical row actions](https://hexagonmath.org/pdf/2612.03816v1#page=7) $J_i(r)=v(i\star2^r)$ at width $n$ satisfy

$$
d(J_i)=v(i),\qquad J_{i\star j}J_i=J_iJ_j,\qquad
d(J_{i\star j})=J_i(d(J_j)).
$$

So all the row actions form a complete board. Row 1 has $\log_2 p_n$ visible entries. Projection preserves each already visible output. Under LT we can therefore raise the level to see each next iterate of 0. Conversely, $k$ visible iterates require at least $k$ visible inputs, hence $p_n\ge2^k$. Both principles have the arithmetic form $\Pi^0_2$.

## 3. What DD might imply about soundness

**Status.** The next two reductions are project arguments awaiting independent checking. [Hu’s preprint, §18](https://hexagonmath.org/pdf/2612.03816v1#page=50) equates LT over PA with uniform arithmetic $\Sigma^0_1$ reflection for ZF with $\mathrm{WA}_0$, and for ZFC with a separate $n$-huge axiom for each finite order. Applying that theorem to DD in the reverse direction would assume the very implication at issue.

### The two proposed lower bounds

Write $\mathrm{RFN}_{\Sigma^0_1}(T)$ for uniform arithmetic reflection. Whenever $T$ proves a numerical existential sentence with a bounded test, there is an actual numerical witness. This implies consistency by taking a contradiction as the conclusion.

**First route.** The original DD draft adapts the copying arguments of Dougherty and Qi. A mask taking $a$ to $b$ and $b$ to $c$, with $a<b<c<s$, forces $c-b\ge b-a$. Chaining such steps at the same base doubles distance at each step. Transport copies whole finite diagrams while retaining the points below the new first move. The draft uses this to certify fast-growing computations below $\varepsilon_0$ and proposes $\mathrm{DD}\Rightarrow\mathrm{RFN}_{\Sigma^0_1}(\mathrm{PA})$. Its proof even allows the challenger to demand agreement at just three specified ranks, with the answer depending on the triple.

**Stronger route.** For each $n\ge2$, let $P_n(\kappa)$ say that $\kappa$ is regular uncountable and every two-coloring of increasing $n$-tuples from $\kappa$ is constant on the tuples of some stationary subset. Stationary means meeting every closed unbounded subset. Arity two gives the stationary partition formulation of ineffability.

Let $T$ be ZFC plus, separately for each $n\ge2$, the axiom that arbitrarily large $\kappa$ satisfy $P_n$. The proposed result is

$$
\mathrm{PA}\vdash\mathrm{DD}\Longrightarrow\mathrm{RFN}_{\Sigma^0_1}(T).
$$

The draft also proposes reflection into each definable closed unbounded class and eventual domination by $w(k)$ of every computable function provably total in $T$. The quantifiers matter. The scheme allows a different cardinal for each arity. It makes no assertion that a single cardinal works for every internal arity.

### Why an external embedding can go this far

The proposed adaptation of Hu builds adjacent interpreted models with elementary inclusions and an external elementary shift $j$. In their constructible universes, let $\kappa$ be the first ordinal moved. Call $A\subseteq\kappa$ large if $\kappa\in j(A)$. This external test respects finite intersections and contains every club.

Given a coloring $f$ of arity $n+1$, the section $t\mapsto j(f)(t^{\frown}\langle\kappa\rangle)$ has low enough rank to return to the earlier model. Induction finds a large homogeneous set for this section. Retain those last points that give the same color with all earlier tuples in the set. The resulting set is still large, hence stationary. This uses one section at a time. Collecting the complete graph of $j$ is a separate problem.

## 4. The missing graph in Hu’s argument

### What the stronger argument needs

Hu’s [preprint, §§6–9](https://hexagonmath.org/pdf/2612.03816v1#page=13) proves the LT lower bound via finite trials. In the interpretation a label chosen early must answer questions about arguments supplied later. Ordinary comprehension records a formula $\varphi(p,x,y)$ on a bounded domain. His stronger version, equation (6.1), can record $\varphi(p,jx,y)$. Taking equality collects a restriction of the graph of $j$ as a set. This is the step used in §9.3 to produce internal elementary embeddings of the required orders.

The DD draft removes $jx$ from the record and keeps external pairings. This still requires a careful proof that later questions get consistent answers. The unverified parts most worth auditing are the comparison in §5 of the lower-bound draft, preservation of requirements in §6, and uniformity over proof codes and numerical witnesses in §8.

### The exact algebraic loss

Write $a\triangleright b$ for any chosen DD answer. Pick

$$
X=a\triangleright b,\quad Y=a\triangleright h,\quad Z=b\triangleright h,
\qquad L=a\triangleright Z,\quad R=X\triangleright Y.
$$

Both final answers start deleting at $ab(d(h))$. Their equations also imply

$$
L ab=a Z b=ab h,\qquad
R ab=R X a=X Y a=X a h=ab h.
$$

This proves agreement on the image of $ab$. Cancelling $ab$ would be invalid. A later argument can fall in an omitted position. The classical operation gives $L=R$ by left distributivity. Hu uses the corresponding compatibility in Lemma 7.1 and in the middle comparison of Proposition 7.4, equation (7.4).

### A failure that can be repaired

At width 10, take $a=(0,2,5,9)$, $b=(0,2,4)$ and $h=(1,2,4,8)$. On a complete board of 173 masks the possible outcomes, allowing every intermediate choice, are

$$
L\in\{(5,6,9)\},\qquad R\in\{(5,9),(5)\}.
$$

Here $ab=(0,5)$. The two paths already disagree at input 1. Adding five masks gives a complete board of 178 on which both paths can yield $(5,6,9)$. Section 11 verifies both claims. This example refutes automatic compatibility on the original board. Even a repair of each triple separately would leave the problem of making all the repairs simultaneously.

Restricting comparisons to previously named arguments, delaying the choice of transport, and keeping a history of choices all ran into this issue. We have no proof that every version of those ideas fails.

## 5. Which board transformations failed?

### How little a labeling would have to say

Pair masks with tags from any one classical level. Allow several masks per tag, several tags per mask, and untagged masks. Pair tag 1 with the starter $h$. Require some answer carrying tag $i\star j$ for every two tagged masks with tags $i,j$. Only the identity may have tag $N$.

This already forces rigidity. If $v(i)\le v(j)$ but the mask with tag $i$ first moves later than the one with tag $j$, repeatedly using the former on the left keeps the latter’s first move unchanged while its valuation increases to $n$. That contradicts the identity requirement. First moves thus depend monotonically on valuation. Restricting to the distinct first moves recovers the classical action at a possibly lower level, with survival preserved.

### Three versions of the conjecture

**Select from the board. Refuted at width 9.** From $h=(1,2,4,8)$, the shortest answers with lexicographically earliest entries generate 116 masks, already closed under composition and cuts. The starter forces the nine classical marks in order. The 141 different classical actions would all be needed, including the missing $(0,1,4,5)$. Adding missing masks repairs this example.

**Keep every mask and enlarge at the same width. Refuted.** The initial survey succeeded through width 9. A width-16 example then refuted enlargement. A sharper example at width 12 has 220 masks, including

$$
h=(1,2,4,11),\qquad x=(4,5,6,8,10,11).
$$

Let $\phi$ send valuations to their first moves. The starter forces $\phi(i)=i$ through 4 and $\phi(8)=11$. Classical rows 16, 48 and 112 send $(4,5)$ to $(5,6),(6,7),(7,8)$. Hence each of the four gaps from 4 to 11 is at least $\phi(5)-4$. Their sum is seven, forcing $\phi(5)=5$. Row 12 now forces a tagged $b$ with $b(2)=4$ and $b(3)=5$. Any answer $c$ to $x,b$ would then need $c(6)=10$ and $c(8)=11$. There is no integer for $c(7)$. Leaving $x$ untagged cannot help because completeness still tests it against $b$. The variant using composition alone in §6 meets the same obstruction on an enlarged complete board.

**Regenerate with shorter answers. Still open in general.** A trimmed answer stops after the last output forced by the equation and the required fixed prefix. The no-loss case still gives the identity. The two exceptions in the width-12 construction kept dispensable final entries.

Adjoining composition and the cuts $P_i=(0,\ldots,i-1)$ preserves completeness and supplies every prefix. One may therefore regenerate from $h$ using trimmed answers, discarding old masks. Trimming leaves choices *between* forced entries. Assigning all possible lifts failed at width 13. Coordinated selection succeeds for trimmed generation with $h=(1,2,4,s-1)$ and $9\le s\le256$, giving all 512 level-nine tags. That starter survives exactly three passes throughout the range.

## 6. Why composition looked promising

### A test that dispenses with most of the labels

Let $T_n$ denote the classical monoid on the same tags, with product $i\cdot j=i\star(j+1)-1$ cyclically and unit $N$. Its mask action satisfies $J_{i\cdot j}=J_iJ_j$.

For each $k$, it would suffice to represent some $T_n$ by masks so that the image of 1 moves 0 and survives $k$ passes. In fact it suffices for **any** monoid representation to distinguish the $k$th and $(k+1)$st powers of tag 1.

If the classical $k$th iterate of 0 saturates, the corresponding power acts by the empty mask. Only tag $N-1$ can do this, since $J_i(0)=v(i+1)$. The next power also acts by the empty mask. Thus the two tags coincide and no representation distinguishes them. Conversely, under LT the classical masks themselves distinguish those powers. This is an exact reformulation. The problem is to construct such representations from DD.

### The single-successor criterion

Take a finite monoid $M$ acting unitally by masks. Call its elements *names*, since different elements may act alike. With unit $e$ seek a function $f$ on names such that

$$
h=f(e),\qquad d(h)=0,\qquad
d(f(x))=x(0),\qquad f(xy)x=x f(y).
$$

The final equality is an equality of names. Taking $y=e$ gives an ordinary answer to $x,h$. The general equation constrains the answers across all factorizations of $xy$.

**Project recognition argument.** Generate from $e$ by products and $f$. At cutoff $r$ impose the monoid congruence killing each $u$ with $d(u)\ge r$. To see why $f$ respects it, move such a factor left by writing $xu=Dx$ with $d(D)\ge r$. For $u=f(b)$ take $D=f(xb)$, then extend to products. Now $f(Dxz)D=Df(xz)$, so erasing $D$ identifies $f(xuz)$ and $f(xz)$.

Follow $x_0=e$, $x_{i+1}=f(x_i)$. Suppose the first return at cutoff $r$ is at $m$, and write $y=x_m$. If $d(y)>r$ the return stays put. If $d(y)=r$, put $Y_i=f(yx_{i-1})$ for $1\le i\le m$. Then $Y_i y=y x_i$ and $d(Y_i)=y(d(x_i))$. For $i<m$ the latter is below $r$, so moving $y$ left across $Y_i$ raises its first move above $r$. It vanishes at cutoff $r+1$. Thus $Y_{i+1}=f(Y_i y)$ agrees there with $f(Y_i)$. Starting at $Y_1=x_{m+1}$, this gives the whole second block. Since $d(Y_m)>r$, the first return doubles.

At the final cutoff the quotient is exactly $T_n$ for some $n\le s$. Descending on the left tag recovers all products using the successor equation. The cutoffs where the period doubled realize the classical action. Hence unbounded survival with such an $f$ is equivalent to LT. **Obtaining $f$ is the unresolved step.**

## 7. Where the successor construction stops

### Visible masks lose essential information

The algebraic argument in the successor note gives an exact ceiling of **three passes** if $f$ must be a function of the visible mask alone, even with unlimited width. A width-seven example attains three. At classical level $n\ge6$, any realization with names needs at least $n-4$ different visible successors for a single visible input mask, hence for the same challenge against $h$.

Here is the first collision. At level six the monoid products satisfy

$$
2\cdot3=47,\quad 12\cdot3=15,\qquad
2\cdot10=14,\quad 12\cdot10=46.
$$

Write $F_i$ for the action of tag $i$. Since $47=32\cdot15$ and $46=32\cdot14$, and 32 acts as a cut, $F_{47}$ is a prefix of $F_{15}$ and $F_{46}$ a prefix of $F_{14}$. The first is strict on the classical marks. For fixed $b$, the length of $ab$ counts entries of $b$ below the length of $a$. Column 3 therefore forces $|F_2|<|F_{12}|$. Column 10 forces $|F_{14}|\le|F_{46}|$, hence equality of the two masks. Their successors 15 and 47 differ.

### What ordinary DD supplies

For $k\ge4$, restrict a generated family to its first moves and close under cuts and composition. The normalization in the successor note gives $h(0)=1$, $h(1)=2$, $h(2)=R$, $h(R)=S<s$. The pair $A=(0,R),h$ has many answers $C_t=(R,t)$, with $C_s=(R)$. For the available choices and any upper mask $K$ fixing through $R$,

$$
K C_t=C_{K(t)}.
$$

An appropriate subfamily of the visible choices itself supports a complete board surviving $k-4$ passes. This is the best reason to keep studying how names can be generated intrinsically. Mere abundance of choices does not coordinate them.

The construction tracks 18 successive answers at once for this family. It reaches the cut $P_t$. The correct law is $P_{K(t)}K=KP_t$. Replacing $KP_t$ by $P_{K(t)}$ loses information. At $t=S$, choose $K$ fixing through $R$ and moving $S$. An answer $Z_t$ to $P_t,h$ must satisfy $Z_S(R)=s$ and $Z_{K(S)}(R)=S$. So $Z_{K(S)}K=KZ_S$ fails at $R$.

Keeping the actual prefix $B_K=KP_S$ repairs that branch of step 19. The answer $B_Kh$ ignores inputs from $R$ on, so $(B_Kh)B_K=B_Kh$. There is no induction for all the other left factors. The step count measures coordinated choices. It gives no increase in the survival count.

## 8. Routes to a weaker upper bound

### What would actually prove strictness?

Both sides are arithmetic sentences. The intended separation is that PA proves $\mathrm{LT}\Rightarrow\mathrm{DD}$ but fails to prove the converse. One sufficient strategy is to find a consistent, effectively axiomatized theory $S$ extending PA, with the usual provability predicate, such that

$$
S\vdash\mathrm{DD},\qquad
\mathrm{PA}\vdash\mathrm{LT}\Rightarrow\mathrm{Con}(S).
$$

A PA reversal would then let $S$ prove its own consistency, contradicting Gödel’s second incompleteness theorem. An interpretation of PA can also work if the proof translations are verified. A lower bound below LT gives no such separation by itself.

### Why finite rounds did not settle it

Let $D(k,t)$ require $k$ surviving passes and $t$ rounds of answers. Each round answers all pairs from the preceding cumulative family. The last round need not answer its own new challenges. The project gives a ZFC construction for every $k,t$ using increasing rational maps, filling gaps, then restricting to finitely many reachable points. Width can depend on $t$.

The gap is uniformity. If one width worked for arbitrarily many rounds at fixed $k$, some round would add no masks. That would be a complete board. The sharper test from the comparison note counts only the $q$ distinct visible first moves after truncating above the required orbit. A single tower with $t\ge2^{q+1}-2$ suffices. The proof counts stretches with no new first move, during which at most $2^q$ different restricted masks can occur. We have no construction meeting the threshold uniformly in $k$.

### Why an ultrapower or an ordinal board did not settle it

A single ultrapower supplies the equation on the image of a map. Closing under all new challenges can keep introducing positions. For an ordinal system, clip at the next orbit point after the requested passes and restrict to generated first moves. Finitely many suffice. If infinitely many remain, project to the first $\omega$ such moves and collapse the rest to the end marker.

The returns note shows that this second case forces arbitrarily high returns. With chosen answers, a return has $c=a\triangleright b$, $u=c\triangleright v$ and $u\triangleright a=a$ **as projected actions**, with $d(u)$ above the visible outputs of $a$ and both earlier first moves. A rank decreasing only on names can miss this equality. Prohibiting all returns at every finite cut is too strong. Some are forced there and disappear when more outputs become visible.

Maximizing the possible extension by one position has the same limitation. Each new mask will itself pose challenges later. A greatest one-step extension gives no guarantee of indefinite extension.

## 9. Where to resume

### The judgment call

My working guess at this stopping point was **65% for strict weakness and 35% for equivalence over PA**. This is a subjective assessment of the two proof-theoretic outcomes. I would not assign DD a particular place among measurable, strong, compact or huge cardinals on present evidence.

The main reason to favor weakness is the difference between testing a set via an external shift and collecting that shift on an entire rank. The reason to retain substantial doubt is that DD generates new boards inside families of answers, and coordinated selection has succeeded where taking every possible lift failed. No finite counterexample here decides the uniform question.

### Three questions worth the next serious effort

**1. Can one bound returns after projection to the first $\omega$ moves?** Seek a construction from a specified weaker theory with a bound on the *projected* actions of §8. A successful proof must produce arbitrary starter survival and control the closure. This is the priority if the goal is strictness.

**2. Can one bound the stopping time without labeling the board?** Write $\tau(a)$ for the first $i$ with $a^i(0)$ equal to the end marker. One sufficient target is $\tau(h)\le\tau(J_1)$ at a level computable from the board by a PA-provably total procedure. Same-width comparison is stronger than necessary.

Beware the circular proof. Start at $A_0=h$ and choose $B_i=h\triangleright A_i$, $A_{i+1}=B_i\triangleright h$. DD gives $B_i h=h A_i$ and $A_{i+1}B_i=B_i h$. Since $B_i$ fixes 0, $A_i(0)=h^{i+1}(0)$ regardless of choices. Requiring $A_i(0)$ to saturate at the classical stopping time simply asserts the missing comparison.

**3. Does the proposed lower bound survive an independent audit?** Check the late-argument comparison first. Then check that all finite requirements survive the trial construction and that the final arithmetic witnesses are genuine. Until then the stationary partition scheme is a target with a substantial draft proof.

**What would change the forecast?** A method of filling unavoidable internal gaps, compatible with every multiplication of names and preserving unbounded survival, would favor equivalence. A method producing complete boards from a weaker axiom would favor separation. More counterexamples to preserving every mask at the original width carry little weight in either direction.

### A rule for future variants

Keep the finite statement focused on the masks. It is legitimate to reconstruct models in the proof. Adding satisfaction tests, collections of witnesses or increasingly elaborate approximations to a universe to the board itself would repeat an earlier blind alley. If the principle changes, specify which embedding relationship the extra rule expresses and try removing it again.

## 10. Reading map and provenance

The links below open the research notes and checks. The dates of this investigation are 24–25 December 2026. Earlier notes record open conjectures that later ones refute. The claims about DD are project work, with no claim of priority.

### Where the question came from

[Program criteria](../../../method/criteria.md#where-the-strength-comes-from) · [Simultaneous filtering and Woodin flipping](../../laver/simultaneous-filtering/filtering-and-flipping.md) · [Original delayed deletion draft](../statement/delayed-deletion.md) · [Small-board checker](../statement/check-delayed-deletion.py)

The hugeness investigation suggested binary rows that reproduce later rows when used as filters. For $r$ freely chosen rows the minimum starting width is $\sum_{i=0}^{r-1}i!$ for any positive number of rounds. Allowing the rows to be chosen in advance made the problem elementary. The separate Woodin branch lost the interaction of the measures when it retained only order tests. DD grew from requiring each new answer to take part in every subsequent challenge. It does not depend on the stronger conjecture about exact filtering of Laver period records.

### Which files to open for a particular claim

**Reflection.** [The stationary partition proof draft](../lower-bound/delayed-deletion-large-cardinal-bound.md) contains the entire proposed reduction. Read §§3–5 alongside Hu §§5–7. The [earlier lower bound](../statement/delayed-deletion.md) gives the independent forest argument and three-rank weakening.

**Which witnesses can we preserve?** [The original comparison](dd-versus-laver-tables.md) includes the rational construction and reports the survey through width nine. Follow it with [the width-16 refutation](dd-enlargement-counterexample.md), [the width-12 example and four-pass estimates](dd-trimming.md) and [the corrected selection argument](dd-selection.md). Checks are saved for [completion](check-dd-completion.py), [trimming](check-dd-trimming.py) and [selection](check-dd-selection.py).

**The remaining alternatives.** [Returns at the first countable limit](../upper-bound-attempts/dd-returns.md) develops the weaker-upper-bound route. [Rigidity under composition](dd-rigidity.md) gives the stopping-time argument. [The single-successor note](dd-successor.md) is the last detailed algebraic write-up. Checks cover [returns](../upper-bound-attempts/check-dd-returns.py), [rigidity](check-dd-rigidity.py) and [successor identities](check-dd-successor.py). Section 11 adds the later transport example.

### External sources

[Hu, *Classical Laver tables and the Wholeness Axiom*, v1](https://hexagonmath.org/pdf/2612.03816v1) gives the finite identities in §3, the trial argument in §§5–12 and the reflection comparison in §18. [Dougherty and Jech](https://arxiv.org/abs/math/9209202) treat embedding algebras with an actual left-distributive operation.

[Dougherty](https://arxiv.org/abs/math/9205202) and [Qi](https://arxiv.org/abs/2501.06733) supply the critical-point constructions. [Freund, Theorem 3.12](https://arxiv.org/pdf/1512.05122) supplies the arithmetic reflection step for fragments of PA. [Friedman’s finite function results](https://annals.math.princeton.edu/articles/13028) are a benchmark for the subtle-cardinal region. No comparison here establishes that DD has higher strength or a simpler formulation than those results.

## 11. Reproducing the transport conflict

This standalone Python 3 check rebuilds the two boards in §4. It picks shortest answers at width 9, breaking ties lexicographically. At width 10 it tries appending position 9 and repeatedly removes unsupported extensions. The final check tests **every ordered pair** on each board. Run with assertions enabled.

```python
from collections import defaultdict

def d(a):
    return next((i for i,x in enumerate(a) if i != x), len(a))

def mul(a,b):
    return tuple(a[i] for i in b if i < len(a))

def answers(B,s):
    D = {}
    for a in B:
        by = defaultdict(set)
        for c in B:
            by[d(c), mul(c,a)].add(c)
        for b in B:
            p = a[d(b)] if d(b) < len(a) else s
            D[a,b] = by[p, mul(a,b)]
    return D

h = (1,2,4,8)
all9 = {tuple(j for j in range(9) if m >> j & 1) for m in range(512)}
F = answers(all9,9)
B = {h}
while True:
    C = B | {min(F[a,b], key=lambda c:(len(c),c)) for a in B for b in B}
    if C == B: break
    B = C
assert len(B) == 116 and all(answers(B,9).values())
T = B | {a+(9,) for a in B}
while True:
    F = answers(T,10)
    U = B | {a for a in T-B if all(F[a,b] for b in B)}
    if U == T: break
    T = U
a,b = (0,2,5,9),(0,2,4)
extra = {(0,1,5,i) for i in (6,7,8)} | {(0,1,6,8),(0,1,7,8)}
for V in (T,T|extra):
    D = answers(V,10)
    assert all(D.values())
    L = set.union(*(D[a,z] for z in D[b,h]))
    R = set.union(*(D[x,y] for x in D[a,b] for y in D[a,h]))
    print(len(V), L, R, L & R)
```

The first line of output gives 173 with empty intersection. The second gives 178 with the single common answer $(5,6,9)$. These checks concern only the stated finite examples.
