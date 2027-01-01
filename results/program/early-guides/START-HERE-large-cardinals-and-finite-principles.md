> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/START-HERE-large-cardinals-and-finite-principles.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 20 links remapped, the opening question and one criteria passage restated, a prompt for a next session replaced by a plain next step, 2 links pointed to the public criteria. Not peer reviewed.

# Large cardinals and finite principles

**Research program · Start here · 25 December 2026**

## 1. What we are looking for

Some questions about ordinary finite operations are as strong as large-cardinal axioms. The program looks for such questions at several heights of the hierarchy. For each one it asks where in the operation the strength sits.

In a Laver table the question is how long a row takes to repeat. In **delayed deletion (DD)**, our leading candidate, it is how many times one can filter a list before it empties. The connection is a rule for copying one operation through another. DD keeps that rule while allowing more freedom about the copies. How much logical strength survives?

**Current status.** The Laver period principle implies DD. We have neither a reversal nor a separation over Peano arithmetic (PA). A proposed large-cardinal lower bound for DD awaits independent review.

### The program

1. **Pick a hypothesis $H$.** Look for mathematics that $H$ makes possible. A consequence several steps removed from its definition may be the best place to start.
2. **Isolate a relationship.** Identify the objects, what one can do with them and why the large cardinal helps. See what happens when results are fed back in as inputs.
3. **Find a finite question $P$.** Ask about a period, an orbit, a growth rate, or some other behavior a mathematician might study independently. Prove $P$ from explicit assumptions and record how much of $H$ the proof used.
4. **Recover strength.** Starting from $P$ over a specified weak base, usually PA, try to prove consistency or arithmetic soundness for a substantial theory. An exact match is ideal. A gap can reveal what was lost in passing to finite objects.

### The test for a candidate

Name the special relationship that the hypothesis provides, the place where the finite object keeps it, and a reason why it could produce the unexpected behavior. **Then delete it.** If the argument survives the deletion, the strength comes from somewhere else.

An earlier approach added searches, witnesses and collection rules until the finite object behaved like a fragment of a universe satisfying set theory. Shortening that description left the simulation intact. Keep model reconstruction in the proof. If the proof needs an extra rule, first explain why the object itself calls for it. See the [program criteria](../../../method/criteria.md).

**Reading guide.** §2 gives the benchmark and other directions. §3 states DD in full. §4 separates the implications we have from those under review. §5 gives the next problems and links to the working notes.

## 2. The Laver benchmark and other directions

### How much can a row period say?

On $1,\ldots,2^n$ with cyclic addition, the classical Laver table is the unique operation satisfying

$$
a*1=a+1,\qquad a*(b*c)=(a*b)*(a*c).
$$

Let $p_n$ be the least positive period of row 1 at level $n$. **LT** says these periods are unbounded. The tables grew out of the algebra of applying elementary embeddings to one another. A question about repetition in a finite row recovers an extraordinary amount of information about that source.

Let $T_H$ be ZFC with one axiom for each standard $n\ge1$ asserting the existence of an $n$-huge cardinal. Different axioms may have different witnesses. In [Boyang Hu’s preprint, Theorem A and §18](https://hexagonmath.org/pdf/2612.03816v1), PA proves

$$
\mathrm{LT}
\ \longleftrightarrow\ \mathrm{RFN}_{\Sigma^0_1}(\mathrm{ZF}+\mathrm{WA}_0)
\ \longleftrightarrow\ \mathrm{RFN}_{\Sigma^0_1}(T_H).
$$

Here $\mathrm{WA}_0$ is a form of the Wholeness Axiom. Uniform arithmetic $\Sigma^0_1$ reflection says that whenever the theory proves a numerical existence claim with a bounded test, a genuine numerical witness exists. This implies consistency. PA can speak about codes of proofs and witnesses without quantifying over large cardinals.

**What to learn from Hu.** In the reverse direction, sufficiently long periods give room for finite trials that extract witnesses from proofs. One delicate step is representing an embedding on arguments supplied after its graph has been named. DD makes that step especially hard. Other candidates may admit quite different proofs.

### What the other investigations taught us

**Mitchell orders and strong cardinals.** [First matches](../../measurable/first-matches/mitchell-order-research.md) and [paired selectors](../../strong/extender-selectors/extender-selectors.md) grew out of measures and extenders. Both ask how a choice can stay valid when new questions appear. The finite versions accumulated machinery for expressing arbitrary tests. Preserve the operations and revisit what they can generate on their own.

**Woodin cardinals and determinacy.** [Flipping and finite games](../../../literature/woodin-hugeness/woodin-hugeness-prior-art.md) led to [insertion and descending subsequences](../../other/arrow-games/arrow-insertion-and-determinacy.md). Ordinal descent appears to explain the finite behavior even after the interaction of measures disappears. A new attempt should identify what depends on that interaction.

**Structural reflection and hugeness.** [Simultaneous filtering](../../laver/simultaneous-filtering/filtering-and-flipping.md) came from selecting ordered sets that preserve several scales at once. Freely chosen binary rows admit an elementary construction. Requiring every answer to serve as a new filter in either role led to DD.

## 3. Delayed deletion, in full

A **mask** is a string of $s>0$ bits. Start with the list $0,1,\ldots,s-1$. Keep the items under 1s, in order, and close up the list. On a shorter list use the corresponding prefix of the mask.

A **board** is a set of masks of one width. It is **complete** if for every ordered pair $A,B$ on it, including $A=B$, there is a mask $C$ on the same board satisfying both rules on the starting list.

1. Applying $A$ then $B$ gives exactly the same list as applying $C$ then $A$.
2. The first item $C$ deletes is the first item that survived $A$ and was then deleted by $B$. If there is no such item, $C$ keeps everything.

> **Delayed deletion (DD).** For every natural number $k$, there is a finite complete board containing a mask beginning with 0 that still leaves a nonempty list after $k$ successive applications of that same mask.

The width and board may depend on $k$. Every answer faces all subsequent challenges in both roles. All tests on a proposed board are finite and decidable, so DD has the arithmetic form $\Pi^0_2$.

### One answer, checked by hand

Take $A=B=$ **01101**. Repeated passes give

$$
(0,1,2,3,4)\ \longrightarrow\ (1,2,4)\ \longrightarrow\ (2,4)\ \longrightarrow\ (4)\ \longrightarrow\ \varnothing.
$$

The second pass first loses item 1. Choose $C=$ **10101**. It first deletes 1 and leaves $(0,2,4)$, on which $A$ keeps $(2,4)$ as required. This checks one pair. The [small-board checker](../../delayed-deletion/statement/check-delayed-deletion.py) completes the example with 26 masks.

### Where the embedding relationship appears

Where application of elementary embeddings is defined, write $j(\ell)$ for the copy of $\ell$ by $j$. The critical point is the least ordinal moved. The two identities are

$$
j(\ell)\circ j=j\circ\ell,\qquad
\operatorname{crit}(j(\ell))=j(\operatorname{crit}(\ell)).
$$

Write $a(i)$ for the original position of the $i$th item retained by $A$, counting from zero. Missing entries, including $a(s)$, equal the marker $s$. Let $d(a)$ be the first index moved, or $s$ for the identity. Filtering by $A$ then $B$ retains $a(b(i))$ at output rank $i$. The two rules and the survival test for a starter $h$ are exactly

$$
\boxed{c\circ a=a\circ b,\qquad d(c)=a(d(b))}
\qquad d(h)=0,\qquad h^k(0)<s.
$$

The first equation copies how $b$ acts onto the positions kept by $a$. The second forces $c$ to fix every earlier position, even those skipped by $a$. This is the latest possible start for deletion.

## 4. How strong is DD?

### What changes when one rule is removed?

Drop the first-deletion requirement. A single mask that deletes only the first item answers its own challenge. The least width for $k$ passes is then $k+1$. With both rules, the least widths for one, two and three passes are $2,3,5$. The [four-pass argument, §5](../../delayed-deletion/laver-reversal-attempts/dd-trimming.md) gives a lower bound of **263** for any successful width. This jump motivates the question. A few widths cannot establish a logical lower bound.

### Direct implication in the project notes

$$
\mathrm{PA}\vdash\mathrm{LT}\ \longrightarrow\ \mathrm{DD}.
$$

The [original DD argument, §2](../../delayed-deletion/statement/delayed-deletion.md) uses a mask for each Laver row. It records the levels where the row’s period doubles. Row multiplication supplies answers, and a visible position stays fixed as the level rises. Under LT we can raise the level enough to see the next step of the starter’s orbit, repeatedly.

### Proposed lower bound · Independent review needed

For $n\ge2$, let $P_n(\kappa)$ say that $\kappa$ is regular uncountable and every two-coloring of its increasing $n$-tuples is constant on the tuples of some stationary subset. Stationary means meeting every closed unbounded subset of $\kappa$. At arity two this is a formulation of ineffability.

Let $T_P$ be ZFC plus, separately for each standard $n\ge2$, the assertion that arbitrarily large $\kappa$ satisfy $P_n$. The [draft proof](../../delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md) proposes

$$
\mathrm{PA}\vdash\mathrm{DD}\ \longrightarrow\ \mathrm{RFN}_{\Sigma^0_1}(T_P).
$$

The draft uses an external elementary shift to test sets one at a time. Collecting its graph as a set would require more. The argument and its uniformity in proof codes still need checking. Treat this as a proposed lower bound throughout.

### The unresolved distinction

**Can DD recover LT over PA?** Each pair needs an answer. DD imposes no left-distributive choice across different pairs. Two ways of copying through successive masks can agree on the retained positions and disagree in the gaps. A reversal would have to recover enough coherence or bypass it.

**Can a weaker theory prove DD?** One sufficient result would be a proof from ZFC plus one fixed order of hugeness, independent of $k$. Then $T_H$ would prove DD. If PA also proved $\mathrm{DD}\Rightarrow\mathrm{LT}$, $T_H$ would prove LT and hence its own consistency by §2. Assuming $T_H$ consistent, Gödel’s second incompleteness theorem rules this out. Finding such a proof remains open.

## 5. Open next steps

In each direction on DD, the next step is the first unproved claim in the linked notes, tested against the known counterexamples. The statement of DD is the one in §3. A result about single boards is weaker than an implication over PA.

### A. Prove DD from a weaker hypothesis

The [upper-bound overview](../../delayed-deletion/upper-bound-attempts/DD-upper-bound-handoff.md) explains the comparison with LT and the failure of the most direct normal-ultrapower construction. The following notes go beyond that overview.

1. [Finite generation](../../delayed-deletion/upper-bound-attempts/DD-generated-filters.md) gives a project argument from almost $h$-hugeness to a finite board with $h+1$ passes. It proves finiteness without left distributivity. The hypothesis still grows with the pass count.
2. [One extra pass](../../delayed-deletion/upper-bound-attempts/DD-extra-pass.md) and [interpolation](../../delayed-deletion/upper-bound-attempts/DD-interpolation.md) study how to extend an existing filter while preserving answers to later challenges. For two-hugeness the immediate goal is a continuation of a specified length $q$.
3. [Beyond the first inaccessible](../../delayed-deletion/upper-bound-attempts/DD-second-interval.md) gives a longer continuation and necessary gaps. A variant reaches the first Mahlo cardinal above the second image of the critical point, still short of $q$. The fourth pass **by this construction** is still open. The ultimate target is a reusable step giving arbitrary lengths at a fixed order.

### B. Audit the lower bound

Start with [the reflection draft](../../delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md), §§3–6 and 8, alongside [Hu](https://hexagonmath.org/pdf/2612.03816v1), §§5–9. Check consistency of answers to questions posed after labels have been fixed, preservation of earlier requirements and extraction of genuine arithmetic witnesses. A stronger direction involving [derived measures](../../delayed-deletion/lower-bound/DD-external-measures.md) depends on this audit.

### C. Try to recover LT

See [the algebraic overview](../../delayed-deletion/laver-reversal-attempts/DD-research-handoff.md), §§4–7, then [the successor approach](../../delayed-deletion/laver-reversal-attempts/dd-successor.md). A width-12 board rules out enlarging every board at its original width while retaining every mask. A reversal can change the width, discard masks and use extra DD passes. One live question is whether different names for the same visible action can support coherent choices.

### D. Look for a different finite phenomenon

Start with the [program criteria](../../../method/criteria.md) and [earlier research map](laver-large-cardinal-research.md). Compare the proposed mechanism with existing Laver and Friedman results before claiming novelty. Record the most elementary version, what happens when the distinctive rule is removed, and the strongest implication actually justified. The broader goal is to find several such examples at different strengths.
