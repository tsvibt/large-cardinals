> **Provenance.** Imported 2026-12-31. Source: branch cardinals/greedy-words-swaps, commit 6f395a6d4be8, path jobs/2026-12-30-greedy-words-swaps/swaps.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The chain of implications at the start, proved in sections 1 to 4, is checked by a second reader (Claude, claude-opus-5-6; two reports): over ZFC and for each fixed m, the swap form, its strengthened form and its form with errors are each equivalent to the countable form, and so to GW_m. Everything else, sections 5 and 6 included, is draft. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-gw-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md), for that claim only.

# Proof for the matching formulation

Use the [finite statement and notation](README.md). Write $S_m^-$ for the version with a bound on errors, $S_m^+$ for the simultaneous strengthened version, and $C_m$ for the countable greedy-closure assertion at the start of [quantifiers.md](quantifiers.md). That note proves $\mathsf{GW}_m\leftrightarrow C_m$ without any Vopěnka lower bound. Here we prove, over ZFC,
$$
C_m\ \Longrightarrow\ S_m^+\ \Longrightarrow\ S_m\ \Longrightarrow\ S_m^-\ \Longrightarrow\ C_m.
$$
Each arrow works at the same $m$. No infinite model is required to be externally well-founded.

## 1. Returning from the countable statement

In $C_m$ call the relations obtained as tests available. We use three facts proved in [the countable note](quantifiers.md). First-order definitions with parameters are available, as are greedy kernels on powers. A single jump can preserve a finite list of available relations, including sections with any fixed parameters. There is an available injective pairing $p$ with $p(r,q)$ unbounded as $r$ varies for each fixed $q$.

Work on that order $L$, with its $m-1$ internal cuts and $L$ itself. We build *one* system of matchings before choosing any greedy sets. At a label $a=p(r,\langle u,c,t\rangle)$ consider the section $H(u,-,-)$ up to $t$. Require that this section give a strictly increasing map $f$ there, fixing the part below $c$ and sending $c$ past $t$, where $c\le t$. Require $c,t,f(c),f(t)$ to be in one interval and $f(t)<a$. If so, put precisely the pairs
$$
\{x,f(x)\},\qquad c\le x\le t
$$
in its matching. Otherwise use the empty matching. The tuple code uses a fixed nesting of $p$. These are disjoint pairs of earlier letters, and their relation is available by first-order definitions. Every jump we will need has such a label by unbounded padding.

For each requested test $F$, the graph on the relevant power of $L$ is available. Choose its greedy kernel $K_F$. This is independent, and every excluded word has an earlier neighbor in it. Now choose the stages. Start with the minima, which exist by least sections. At each step add the following to the provisional next stage.

* All previous points and all $s_a(x)$ for $a,x$ in the previous stage.
* For each tested graph and each rejected word over that stage, one earlier neighbor in its kernel.
* For the jumps through the previous maxima from all strictly earlier maxima in their respective intervals, their matching labels.

Choose each stage maximum $b_i$ last in its interval, above the provisional sample there. Except at the final stage choose it to be a good critical point for all the kernels and **all their sections obtained by fixing any coordinates to any letters from $X_{i-1}$**. This is a finite list. At stage zero take no parameters. The definition of a good cut supplies, for each later $b_j$ in the same interval, a jump through $b_j$ with critical point $b_i$. Its matching acts on the prefix exactly as the jump does. It fixes $X_{i-1}$, since the only letters there from that interval are below $b_i$. On words mixing the prefix with those old letters the appropriate section proves invariance. In particular, the older letters above the cut are fixed even when several different ones occur in one word.

Before choosing the very last maxima, close the provisional sample under all the chosen forward block maps on their domains. This closure is finite. Each nontrivial step increases its argument past the whole domain of that map, so a path of strict moves uses each map at most once. The last maxima are then chosen above the results in their respective intervals. They are outside all moving blocks.

Restrict all matchings to the resulting finite set, discarding pairs with an absent endpoint. On triples of retained letters the graph test is unchanged, since only actual swaps of two distinct letters are queried. Every earlier stage still has its required one-step images. Each designated matching is retained on its entire sampled block, and it moves no other letters except their partners. Restriction of the kernels gives independence and both displayed equivalences. This proves $S_m^+$.

### Size and a finite search

For one test let $B=mn^2$, and put
$$
q_0=2m,\qquad q_{i+1}=q_i+m+B+q_i^2+dq_i^d.
$$
A bound for the final alphabet in the preceding construction is
$$
q_n(1+B)^B+m.
$$
Indeed there are at most $B$ forward maps and every strict path has length at most $B$. This bound applies to **thinning any strong witness**. Retain the minima and first maxima. At each round keep the indicated witnesses and next maxima from the given stages, taking the original designated swaps. At the last round close under forward block maps inside the original final alphabet. All graph edges between remaining words are unchanged. Strong independence ensures that including extra words causes no conflict. For several tests replace $dq_i^d$ by the sum over tests. Thus the strengthened assertion has a primitive recursively bounded search. This proves the $\Pi^0_1$ presentation used here. We need no thinning theorem for an arbitrary noisy witness.

## 2. What one set of triple tests can express

Write $D(a,x,y)$ when some two arguments agree or $a$ swaps $x,y$. We only use that swaps are of earlier letters in this section. All constraints to follow are conjunctions of $D$ on positions, with extra unknown letters allowed. We use ten different fixed letters taken from positions of the **source** word. Soundness is needed only on source words with these tags distinct.

**Repeated letters.** The relation
$$
T(x,y,z)=D(x,y,z)\land D(y,x,z)
$$
says that at least two of the three agree. On three distinct letters both $x>y$ and $y>x$ would be needed. Equality of $x,y$ is the conjunction of $T(x,y,p)$ for three distinct tags $p$.

**Either of two equalities.** Partition the ten tags into five pairs $(p,q)$. For each pair separately require a solution $b,u,v$ to
$$
T(p,q,b),\quad T(x,y,u),\quad T(z,w,v),\quad T(u,p,b),\quad T(v,q,b).
$$
The result says precisely $x=y$ or $z=w$. If $x=y$ take $(b,u,v)=(q,p,z)$. If $z=w$ take $(p,x,q)$. If both equalities fail, one tag pair avoids all four arguments. Then $u\in\{x,y\}$ and $v\in\{z,w\}$, while $b\in\{p,q\}$. The last two triples demand opposite values of $b$.

**A conditional test.** To impose $D(a,x,y)$ or $s=t$, introduce $z$ and require
$$
D(a,x,z),\qquad (z=y\ \lor\ s=t).
$$
The disabled case can always use $z=x$. This also shows why the repeated-letter convention is useful.

**All alternatives in one conjunction.** Given finitely many possible transitions, each a conjunction of equalities and $D$ atoms, introduce a chain $v_0,\dots,v_l$ starting and ending at two different tags, one link per transition. For each atom of transition $i$ require that atom or $v_{i-1}=v_i$. At least one link must change. Conversely, one can change at just one successful transition. The empty list can be encoded by equating different tags. All extra unknowns go in a suffix of the **second** word. A position repeated within a resulting $D$ atom makes it tautological, so such triples can be discarded.

## 3. Removing errors in the countable limit

Fix a finite collection of demands on the countable family. We explain the choice of one test $F$ for them in §4. Keep its arity fixed while taking arbitrarily tall witnesses to $S_m^-$ with their common error bound $k$. Use a nonprincipal ultraproduct and let $L$ be the union of its stages at standard indices. Ignore the finitely many insufficient heights for each index. We can pass to a countable model at the end by compactness.

The order, intervals, matchings and $K$ restrict to $L$. In particular $s_a(x)$ for $a,x\in L$ is in $L$ by stage closure. The interval minima persist and the standard records are cofinal in each interval. For every pair $i<j$ of standard indices in an interval there is a designated $a\in X_{j+1}$ whose matching is confined to that interval, fixes everything below $b_i$ and all of $X_{i-1}$, sends $b_i$ past $b_j$ and preserves $K$ with at most $k$ exceptional words on the indicated set in $L$. This follows directly by transfer, including on letters acquired at *later* standard stages. No monotonicity is assumed.

In $L$ at most $k$ words fail the full greedy equation with earlier neighbors taken anywhere in $L$. Otherwise choose $k+1$ failures. For each erroneous member of $K$, include one offending earlier neighbor in $K$. For each erroneous nonmember there is no earlier neighbor in $K$ anywhere in $L$. A common sufficiently late standard stage now sees all these failures against its next stage, impossible.

Reserve an extra tag slot copied along every transition. Use a value for that slot absent there among the at most $k$ erroneous words. Choose it in the bottom interval and take all tag letters below some standard bottom record. No word carrying this value in that slot fails the greedy equation. Tags need not be named in the statement. They are chosen after the limit has been taken.

Independently reserve one **unused suffix position**. For the source words of interest the possible earlier neighbors are independent of the entire source suffix. To see this, the test reads only the source head, and every permitted transition from one of these heads must change the head. Thus lexicographic priority is decided before either suffix. On these sources the greedy equation makes the $K$ bit independent of their suffix. In particular, all $k+1$ choices of a late unused coordinate from below the critical point give the same bit, and the same is true at the moved head. If a designated permutation changed one such bit it would have at least $k+1$ exceptions. Take only records sufficiently late to fix all tags and give this many choices. This yields exact invariance at every intended query. For a moved query head we need only that it still has the correct format and tags, not that the permutation already preserves order or any data tests.

The free tag protects the equation throughout the computation. The unused suffix protects preservation under each permutation. They solve different problems. The uniformity of $k$ before the height is essential to this proof.

## 4. Recovering the greedy-closed family

Here are details justifying the transitions used in §3. They matter because a single graph must serve many different operations, and a recursive equation in an ill-founded external order need not have a unique solution.

Use the ternary letter relation $D$ and order as primitives. The graph of the total permutation $s_a$ is first-order definable from them. On distinct $x,y<a$, the relation $D(a,x,y)$ says exactly that $x,y$ are partners. Fix $x$ if it has no partner. The graph therefore supplies the required ternary $H$ in $C_m$.

First plan all finite constructions using positive alternatives as in §2. A head consists of
$$
(\text{tags},\ \text{phase},\ w,\ \text{gate},\ \text{comparison},\ \text{flag},\ \text{data}).
$$
Here $w$ is a block for a tuple and all blocks are padded to common lengths. Control values are drawn from distinct increasing tags, using at least ten distinct source tags in addition to the free tag. Include the free tag of §3 among the tags. A transition is conditioned on the source phase, gate and flag, copies all tags and prescribes all target positions by equalities, apart from any deliberately free data. It may also test a $D$ atom. Unused slots are set to the least tag. Use fresh tags for distinct gate numbers as needed. Include all these transitions in one set $F$ by §2, with the suffix positions there and one additional unused position. For a correctly formatted source every passing target has a prescribed head up to the explicitly free choices. Conversely each allowed target head has a passing suffix. The head is always different from its source, as detailed next.

Within a phase and with $w$ unchanged, move to smaller gate numbers. A terminal has no outgoing transitions. At a gate the greedy equation computes the negation of the disjunction of the bits of the earlier allowed targets. Two negations pass a bit unchanged. An equality or $D$ test allows a transition to a lower terminal exactly on success. For $x<y$ use a gate with comparison entry $y$ and allow a transition with the same gate and comparison entry $x$ but with a higher terminal flag. This is earlier exactly when $x<y$, with a different head even on a tie. Correct the sign with one negation. Existential quantification leaves a target data position free and negates the resulting bit. Calls to previously constructed relations decrease the phase, so all arguments can be reset to the canonical layout of that relation.

For a greedy operation on a graph already constructed, give $w$ its own phase with a highest root gate $C(w)$. Its potential blockers are the lower gates $B(w,v)$ for arbitrary $v$ in the data. Make the bit at $B$ be the conjunction of the edge test and the assertion that $v<w$ and the bit at $C(v)$ is true. For the latter use a gate below $B$ whose sole target is $C(v)$ and negate its bit. That target, with changed gate, comes earlier just when $v<w$, since the root gate is higher on ties. No transition with an unchanged head occurs. By §3 we can speak of the bit at a head, since its suffix does not matter. Thus the desired greedy equation holds for all tuples, directly from the local equations. We never used external well-founded induction on $L$.

Use canonical heads for final queries, containing only tags and the displayed arguments in appropriate slots. Include queries for order, for the graph of the permutations, and for all relations demanded in a finite fragment. Arbitrary fixed parameters can be treated as additional arguments. To take a greedy kernel with parameters, make disjoint copies indexed by the parameters, placing the parameter tuple first in the vertex order and allowing edges only within each copy. This keeps all internal recursive choices consistent. Specializing parameters at the end gives the desired section.

With the tags fixed and the free suffix duplicated, preservation from §3 holds simultaneously on all inputs through $b_j$ to the selected queries, also using any fixed parameters already in $X_{i-1}$. In particular the query for strict order forces $s_a$ to be increasing on this prefix. It maps the prefix into the desired cut by the restriction on the matching pairs. It fixes everything below $b_i$ and sends $b_i$ past $b_j$. Given finitely many parameters and any bound in an interval, take $b_i$ late enough for them, then take $b_j$ above any subsequently specified endpoint. Restriction of this same permutation to that endpoint witnesses goodness. Notice the order of these two choices.

Finally name each relation constructed in finitely many steps by an expression symbol in a countable first-order language, with extra variables for parameters as above. Give it its defining clauses, including the greedy equation for each selected kernel. Impose goodness for each finite list of tests with arbitrary parameter tuples. Every finite fragment and its dependencies use only one finite list of gates as constructed above. The ten or more tags, unused positions and gates are determined before choosing $k$. Only the *values* of the tags are chosen later. Compactness and the countable model theorem give one family by taking the interpretations and all their sections. The $m-1$ cut points are retained as constants. This proves $C_m$.

## 5. Two further reductions

**A countable question with one graph at a time.** For each $d,F$, ask for a countable linear order split into $m$ successive intervals with minima and no maxima, with the same matchings, and an exact greedy kernel on its words. In each interval, given any finite set $P$ of letters from anywhere, there must be cofinally many $c$ such that for every $t\ge c$ there in that interval, a named matching in that interval fixes $P$ and everything below $c$, sends $c$ past $t$ and preserves kernel membership on words over $P\cup L_{\le t}$. This is equivalent too. Section 1 before sampling supplies it, by taking the countable order and the simultaneous sections. Conversely §§2–4 apply with no errors and with the indicated critical points in place of standard records. Include the order test as before. Thus no sequence of stages or closure family has to occur in this countable presentation.

**Only one implication for the moves.** The entire equivalence still holds if in rule 2 of $S_m^-$ we only ask that membership implies membership after the move, with at most $k$ exceptions. Include queries for each required relation and its negation. One of the two source bits is always true. The unused-position argument makes the corresponding target bit true. Hence the original relation is preserved both ways. No negative oracle was assumed in the finite statement.

## 6. A check on the outside parameters

If the word test in rule 2 of $S_m$ is restricted to the prefix alone, one Vopěnka cardinal suffices for every finite number of intervals. This applies to the base version, in which the selected moves have to stay in their interval and unrelated labels are unrestricted.

Below one Vopěnka cardinal $\lambda$ list all matchings with bounded support at fresh labels above their support, using inaccessibility. Use the triple graph on $\lambda^d$ and its ordinary transfinite greedy set. As in [the upper proof](strength.md), unboundedly many critical points $c$ admit jumps through every later $t$ preserving this set on the prefix. For each such pair choose a jump. Its restriction to $[c,t]$ and the reverse pairs define a listed matching. Take a club of simultaneous closure points for the resulting output bounds as functions of $c,t$, also limit points of the available critical points. One can obtain such bounds above any given ordinal by taking the supremum after countably many rounds of closure, using regularity. Choose the internal interval boundaries there. Then in each interval choose cofinally available critical points inside it. The jumps chosen between two such records move only inside their interval after conversion to matching labels. Section 1's sampling now works. The chosen matching still fixes every old letter, but the word test no longer consults combinations with old external parameters. Restricting the unrelated matching labels to pairs in single intervals after the fact would change the graph, so this argument makes no such claim.

This is an upper bound for the deletion. With the full paper reversal and consistency of the one-cardinal theory, that theory cannot prove the two-interval original. This is the precise sense in which the older parameters retain the multi-cardinal effect.
