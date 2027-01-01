> **Provenance.** Imported 2026-12-31. Source: branch cardinals/woodin-replies, commit ec684dfba33f, path jobs/2026-12-26-cardinals-woodin/PAIRS.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# ZFC suffices for two linked plays

Research draft · 26 December 2026 · [Definition and current bounds](README.md) · [Literature review](LITERATURE.md)

> **Update.** [TRIPLES.md](TRIPLES.md) gives a different ZFC proof for all finite lengths. This note preserves the independent two-play proof and the examples of forbidden triples.

**Theorem.** In the [word principle](README.md) replace the list length $k$ by **two**, keeping the parameter $k$ variable, the strict early cap, both private words, the entire transferred reply word, and **every** starting word in $[k]^N$. ZFC proves the resulting numerical assertion. This also holds for the [whole-table version](woodin-reply-table-relay.md#2-the-stronger-version-with-whole-tables) and for the fixed all-ones start.

The proof combines Benjamin D. Miller's simultaneous graph dichotomy with a symmetry of Cohen forcing. An alternative proof of the symmetry step uses the Baire property under Martin's axiom. The final step uses Borel determinacy. I know no source stating the result for this particular game. The argument is a research draft, independently checkable below.

**Consequence.** Assuming ZFC is consistent, none of these pair principles can imply $\operatorname{Con}(\mathrm{ZFC})$ over PA. Otherwise ZFC would prove its own consistency. We do not get a ZFC bound for lists of unbounded length by this argument.

## 1. A compact space with two forbidden relations

Fix $k\ge2$. First work with an arbitrary infinite board with the same locality rule, all positive labels, and infinite public plays and private inputs. Require success for a **finite** cut $m>k$, with no final upper bound on late replies. Put $X=(2\times 2)^\omega$ and let $I$ be the compact space of starting inputs with entries in $[k]$. A fixed start gives a singleton $I$.

For each side $i\in\{0,1\}$ define

$$
C_i(x,y)\ \Longleftrightarrow\quad
\exists a\in I\ \text{no common finite cut and linked defenses work for }i
\text{ on }(x,y)\text{ from }a.
$$

Each $C_i$ is closed. At a successful cut there are finitely many attack histories to check, each with finitely many relevant row entries. Transfer reads only finitely many earlier entries for any finite set of later addresses. The same witnesses therefore work in an open neighborhood of $(x,y,a)$. Project the closed complement over compact $I$. Allow loops and ordered pairs. A coloring $c:X\to 2$ is valid if

$$
(x,y)\in C_i\ \Longrightarrow\ c(x)\ne i\ \lor\ c(y)\ne i.
$$

We have a **canonical**, possibly non-Borel, valid coloring. Call a side honest at $x$ if against every incoming row of arbitrary positive integers it can choose a private row and a strategy avoiding loss forever. At a fixed pair of rows, open determinacy applied to Blue forcing Red to get stuck gives a defense to at least one side. If both failed honesty, their respective refuting rows would intersect at a cell where neither could defend. Color Blue when Blue is honest and Red otherwise. At two plays of one color, use an honest defense on the first, use its actual output as the input to the second, then take $m$ above $k$ and every reply in the two finite early parts. This proves validity.

We will use two features of this observation.

* The coloring is **defined from the single board code** by a fixed formula. It is recomputed in any forcing extension. The same proof there establishes validity on all plays there.
* The closed relations for the finite-cut tests have codes that agree with their interpretation in any extension. For example, enumerate, from the board, the basic cylinders witnessing success using finite tables and a finite cut. The complementary set of triples is closed with that code. Project over $I$ using a finitely branching tree of prefixes, keeping a pair of prefixes if some input prefix of the same level survives. König's lemma gives the claimed projection in each universe. Use levels that exhaust the finite addresses for tables. This construction uses no infinite defense as a parameter.

The goal is to **replace** the coloring by a Borel one. We may discard an honest designation at a play, as long as exactly one color is chosen and every clause holds. In particular, the new color need not be honest there.

## 2. Implications and compatibility

A literal $p=(x,i)$ means “give $x$ color $i$.” Write $\bar p=(x,1-i)$. Each forbidden pair gives two implications
$$
(x,i)\to(y,1-i),\qquad (y,i)\to(x,1-i).
$$
Write $p\preceq q$ for the reflexive transitive closure, so $p\preceq q$ iff $\bar q\preceq\bar p$. A valid coloring respects every implication. Define
$$
p\perp q\quad\Longleftrightarrow\quad p\preceq\bar q.
$$
This is symmetric. Both reachability and conflict are $F_\sigma$. For a fixed length the path relation is a projection of a closed subset of a finite power of a compact space. Take the countable union. These codes can equally be read in any extension, by the same compact projection argument.

Call a set of literals compatible if no pair in it conflicts, including repetitions. Its upward closure under $\preceq$ is still compatible. Indeed if $p\preceq u$, $q\preceq v$, and $u\preceq\bar v$, then $p\preceq\bar q$.

If $(x,i)\perp(x,i)$, every valid coloring gives $x$ color $1-i$. These forced points of each color make Borel sets. The corresponding true literals are compatible by the canonical coloring. Remove the forced points, obtaining a $G_\delta$ space $Y\subseteq X$. The graphs on $Y$
$$
G_i(x,y)\quad\Longleftrightarrow\quad (x,i)\perp(y,i)
$$
are analytic and loopless. They still use paths through **all** of $X$.

## 3. The countable cover

Apply [B. D. Miller, Theorem 1, pp. 1–2](https://glimmeffros.github.io/publications/E3.pdf#page=2) on $Y$. Take Miller's double sequence $G_{r,j}=G_{r\bmod 2}$, constant in $j$. The following alternatives result.

1. There is a countable Borel cover of $Y$ by sets each independent in one specified $G_i$. Indeed Miller gives a cover by pieces on which the indicated graph has countable Borel chromatic number. Refine by color classes.
2. There is a continuous map $\phi:2^\omega\to Y$ and strings $s_n\in 2^n$ with indices $r_n$ such that, for each $r$ and each finite string $p$, some $s_n$ extends $p$ with $r_n=r$, and
   $$
   G_{r_n\bmod 2}\big(\phi(s_n0z),\phi(s_n1z)\big)
   \quad\text{for every }n\text{ and every }z\in2^\omega .
   $$

**The second alternative is impossible.** Here is a direct ground-universe proof using one Cohen real. Read $\phi$ as a continuous code into $X$. The displayed conflicts persist for new $z$ as well. For any fixed $n$, a counterexample would be a point in a ground-coded Borel set that was empty in the ground universe. Emptiness is absolute by the tree representation and upward absoluteness of well-foundedness. Only the conflict matters here, so no assertion about the range relative to a ground-model set of old points is needed.

Force with finite binary strings ordered by extension. Let $\dot g$ be the generic sequence. Some condition $p$ decides the value $i$ of the canonical color, **as defined in the extension**, at $\phi(\dot g)$. Choose $s_n$ extending $p$ with $r_n\bmod 2=i$. The automorphism flipping bit $n$ (bit positions start at 0) fixes $p$ and all checked parameters, including the board and the continuous code. Hence $p$ also forces the canonical color at $\phi(\operatorname{flip}_n(\dot g))$ to be $i$. The stronger condition $s_n0$ now forces two conflicting literals to be true, contradicting validity in the extension. This is the usual [forcing symmetry lemma, Jech 14.37](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/14-forcing.pdf#page=21).

The argument never treats the old coloring as a function defined on new reals. It uses the same **definition** and checked parameters at both points, within one extension.

**Alternative check.** For the numerical result one can instead first force $\mathrm{MA}+\neg\mathrm{CH}$ over ZFC. In that extension all boldface $\Sigma^1_2$ sets have the Baire property by [Jech, Corollary 26.42](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/26-the_real_line.pdf). The canonical Blue set is $\Pi^1_2$ and its complement is $\Sigma^1_2$, so their continuous preimages under $\phi$ have the Baire property. One is comeager in a basic cylinder $[p]$. Take $s_n$ extending $p$ with the corresponding index parity. The tails giving that color on each of $s_n0z$ and $s_n1z$ form two comeager sets of $z$, which intersect. This again contradicts conflict. One must apply the Baire property to the preimages themselves. An arbitrary continuous preimage of a set with the Baire property need not have it. The final arithmetic assertion is absolute back to the ground universe.

## 4. From a cover to a single Borel coloring

Lift the pieces of alternative 1 to compatible sets of literals by giving each its indicated color. Include the true literals at the forced points from §2. We have countably many compatible Borel sets $A_n$ such that for every $x$, one of its literals appears somewhere.

**Extension lemma.** Every compatible analytic set $A$ of literals lies in a compatible Borel upward closed set.

First, any compatible analytic set $H$ has a compatible Borel enlargement. Let $C[H]$ be the set of all literals conflicting with some member of $H$. Separate the disjoint analytic sets $H$ and $C[H]$ by a Borel set $B$ containing $H$ and missing $C[H]$. By symmetry $C[B]$ misses $H$. Separate $H$ and $C[B]$ once more, getting a Borel set containing $H$ and missing $C[B]$. Its intersection with $B$ is compatible. These two separations use the Lusin separation theorem (Kechris, *Classical Descriptive Set Theory*, 14.7).

Starting with $A$, repeatedly take the upward closure and then a compatible Borel enlargement. Upward closure preserves analyticity and compatibility. The countable union of the successive Borel sets is compatible, Borel and upward closed. This proves the lemma.

Apply the lemma to each $A_n$, giving $U_n$. For $x$ take the first $n$ with one of its literals in $U_n$ and declare that literal true. Both cannot occur since $p\perp\bar p$ by reflexivity. This choice is Borel. If $p$ was chosen at stage $n$ and $p\preceq q$, then $q\in U_n$. An earlier choice of $\bar q$ at stage $j<n$ would have put $\bar p$ in $U_j$, contradicting minimality of $n$. Thus the selected literals respect every implication. The resulting coloring is valid.

## 5. Back to the finite principle

Apply [Martin's Borel determinacy theorem](https://doi.org/10.2307/1971035) to the Blue color class on $X$. Either Blue forces it or Red forces its complement. The resulting strategy ensures success for **every ordered pair** of compatible plays and every starting input, since there is no forbidden pair of that color.

For completeness, suppose at a fixed $k$ that every finite size has a bad board. Restricting a larger bad board to a smaller size preserves badness. A successful smaller strategy extends by arbitrary extra public moves, with the old witnesses and arbitrary padding beyond the needed coordinates. The common cut stays at the old value. All tests use only the old rows through that cut, also after transfer. In the table case retain every address in $S_{m+1}$ needed at cut $m$, as in [the earlier compactness proof](woodin-reply-table-relay.md#4-why-a-single-woodin-proves-the-finite-assertion). Thus the finite bad boards form a finitely branching tree with arbitrarily high levels. A branch gives an infinite board all of whose restrictions are bad.

For the strategy just found, the product of its two sets of compatible plays and $I$ is compact. Around each point there is an open cylinder of success with fixed finite witnesses. Use a finite subcover. Choose $N$ larger than every cut, inspected coordinate, and witness entry needed by those finitely many tests. Every finite pair and input extends to an infinite one. Truncating the winning public strategy and using the corresponding witnesses, filling unused entries arbitrarily, succeeds on the size-$N$ restriction. This contradicts badness. All of this works in ZFC, uniformly in $k$.

**Why this does not contradict the earlier hardness theorem.** The earlier theorem required the Blue acceptance set to contain *every* play where Blue is honest. Here it can lose such points and gain others. The construction guarantees only the clauses. This distinction matters even on the single board in §5 of the [earlier note](woodin-reply-table-relay.md), where assigning every play to Red already works.

## 6. Triple constraints really can occur

The proof relies on a forbidden pair giving implications between *single* literals. The next result shows exactly how little can be assumed about the forbidden tuples of one side.

**Proposition.** Fix $h\ge2$ and $k\ge2$. Use lists of length $h$ and early parameter $k$. For any closed $C\subseteq X^h$ there is an infinite word board whose forbidden Blue tuples are exactly $C$ and whose forbidden Red tuples are empty. The Blue obstruction is the same for every bounded start. A tree code for $C$ suffices as a parameter.

**Proof.** Code $C$ by a prefix-closed tree $P$ on synchronized $h$-tuples of public plays. Let $A=2\times 2$ be the alphabet of public rounds. Use a fixed finite alphabet of integers above $k$ to code all nonempty lists of length at most $h-1$ of members of $A$. Decode all other integers as the empty list. The game reads only the Red private word $w$. Force all Red moves to be 1.

Blue opens with a positive integer $d$. At Blue move $j+1$, for $j\ge1$, decode $w_j$ as a list, append the current public round $x_j$, keep the last $h-1$ symbols, and require Blue to output the code of the resulting list. At move $d+1$ impose this additional condition. If each of $w_1,\ldots,w_d$ decodes to a list of length $h-1$, the synchronized $d$ columns formed from those lists followed by $x_1,\ldots,x_d$ in their respective columns must lie **outside** $P$. If that condition fails Blue has no move. The timing rule holds since only the first $j$ public pairs and input letters are used at move $j+1$.

For a common cut $m$, every successful opening has $d<m$. Each successful game writes the correct first $m-1$ letters into the next word, because all the attacks are 1. Every bounded starting letter decodes as empty. Hence the additional test is inactive in the first $h-1$ games, and in game $h$ tests exactly the actual tuple through column $d$. A tuple in $C$ fails at every cut. Outside $C$, choose a positive $d$ witnessing exit, and take $m$ above $d,k$ and the largest symbol code. These choices work throughout. Red can always defend by playing 1 as long as Blue can move. $\square$

**A concrete obstruction to replacing triples by pairs.** Use $h=3$, and let $C$ require three distinct prescribed first public symbols in order. On three representative plays the only constraint is that all three cannot be Blue. Each assignment with exactly two Blue is valid and the coordinatewise majority of those three assignments is invalid. Every binary Boolean constraint is preserved by majority. For any three allowed input pairs the majority pair agrees with at least one of them, since at least two inputs agree on each output coordinate. Conjunctions and existential auxiliary variables preserve that property. Thus even with auxiliary Boolean variables no system of binary clauses describes exactly these allowed assignments.

The proposition leaves the choice of side trivial. Its purpose is to show why arguments that use only the shape of one side's forbidden tuples are too weak. The question for triples is what the **joint** occurrence of the two forbidden relations on one board forces, or how to obtain a strategy without first producing a coloring.
