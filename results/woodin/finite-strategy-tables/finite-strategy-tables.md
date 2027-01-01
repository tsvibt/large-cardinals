> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/finite-strategy-tables.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Finite tables of strategies

*Research draft, 23 December 2026. Proposed construction and proof. No independent review or formal verification.*

## 1. Result and motivation

In a finite game with a payoff already assigned to every leaf, one of the two players always has a winning strategy. The important requirement here is **when a strategy has to be available**. A strategy must occur in a small table before many of the plays it has to answer. Its entries are themselves available as moves and parameters in subsequent tests.

I propose three finitary sentences $F_0,F_C,F_1$. Each says that for every positive depth $d$ some finite table passes a primitive recursive test. In all three tests one repeatedly refines colors by asking which sets of colors a player can force. The only change between them is the information the scoring rule can see.

| Test | What can determine the score | Proposed reflection strength |
|---|---|---|
| $F_0$ | Player I's stream alone, or the two opening moves | $T_0=Z_2$ |
| $F_C$ | Add I's opening move together with II's stream | $T_C=Z_2+\mathsf{AC}_\omega$ |
| $F_1$ | Allow both streams together | $T_1=Z_2+\mathrm{PD}$ |

$Z_2$ means axiomatic second-order arithmetic with full comprehension and induction, without a choice scheme. PD denotes the scheme for all formulas of second-order arithmetic, with arbitrary real and number parameters. $\mathsf{AC}_\omega$ here is the scheme of countable choice for definable families of nonempty sets of streams, allowing parameters. I claim no strict arithmetical separation between $T_0$ and $T_C$. Throughout, streams are functions from natural numbers to natural numbers, interdefinable with sets by graph coding and characteristic functions.

The proposed calibration for $e=0,C,1$ is

$$
\mathrm{PA}\ \vdash\ F_e\ \longleftrightarrow\
\mathrm{RFN}_{\Sigma^0_1}(T_e).
$$

The right side asserts the truth of every arithmetic existential sentence with bounded matrix proved by the indicated theory, uniformly in codes. The substantive arguments below are the two proof transformations. Their formalization in PA is an argument on paper. The precision of the uniform formalization and the translation between proof presentations deserve particular scrutiny.

## 2. The entire finite test

Use $[m]=\{0,\ldots,m-1\}$. A word is a function $x:[L]\to[L]$. Its head is $x(0)$ and $\widehat a$ denotes the constant word of value $a$. Use the following injective numbering of prefixes, using ordinary integer arithmetic without wraparound.

$$
p_x(0)=0,\qquad p_x(r+1)=(p_x(r)+x(r))^2+p_x(r)+1.
$$

The pair used in this recurrence can be recovered from the square interval and the offset within it. Zero codes the empty prefix.

### 2.1 The data

At depth $d\ge1$, put $h=3d$. Choose $L$, increasing cutoffs $d+2<n_0<\cdots<n_h<L$, and nested sets of words $D_0\subseteq\cdots\subseteq D_h$. Require the following.

1. Heads in $D_i$ are in $[n_i]$, and all constants from $[n_i]$ belong to $D_i$. Distinct words of $D_i$ differ somewhere before $n_i$.
2. For $i<h$, $n_{i+1}>n_i^2$, and for $x\in D_i$ and $r<n_i$, both $x(r)$ and $p_x(r+1)$ are below $n_{i+1}$.
3. For $x\in D_h$ all $p_x(r)$ with $r\le n_h$ are below $L$.

These conditions give space for actual arithmetic, reading words and naming prefixes. The remaining condition tests games.

### 2.2 The two ways to reply

A strategy is a pair of words $s,t$. Against an opponent word $x$, its own word $y$ is prescribed to the requested length by the following table.

| Side | $y(0)$ | $y(r)$ for $r>0$ |
|---|---|---|
| I | $s(0)$ | $t(p_x(r))$ |
| II | $s(x(0))$ | $t(p_x(r+1))$ |

This is the one-move delay. I moves first. II sees I's current move. Splitting off the first response makes it possible to read the answer to any opening question directly from the word $s$.

Write $u$ for I's word and $v$ for II's. Each test uses one of the following ways of showing the play to the scoring rule.

- **Solo** shows $(u,\widehat 0)$.
- **Opening** shows $(\widehat{u(0)},\widehat{v(0)})$.
- **Question** shows $(\widehat{u(0)},v)$.
- **Full** shows $(u,v)$.

Use Solo and Opening for $F_0$. Add Question for $F_C$. Add Full for $F_1$. In fact $F_1$ can use Full alone, as explained in §5.

### 2.3 Refine the colors

For every tuple $\bar a$ of $k$ words in $D_h$, $k\le 3d$, give it its basic color $c_0(\bar a)$. Record the following bits, for all choices of slots and with repetitions allowed.

- Equality of words. Equality, order, zero, successor, addition and multiplication on heads, with operations recorded by their graphs.
- For slots $x,y,z$, whether $x(y(0))=z(0)$ and whether $p_x(y(0))=z(0)$.

For $r=1,\ldots,d$, put $b_r=h-3r$, with $b_0=h$. Define $c_r$ on tuples $\bar a$ from $D_{b_r}$ with $k+2r\le3d$, including empty tuples. Keep their previous color. Add a bit for each allowed way of showing a play and **each subset $U$ of the previous colors of $(k+2)$-tuples**. I wants

$$
c_{r-1}(\bar a,\text{two words shown})\in U.
$$

II wants the opposite. If $\bar a$ first belongs to $D_i^k$ (take $i=0$ for the empty tuple), say a side passes if there are $s,t\in D_{i+1}$ such that

- for each $j=i+1,\ldots,b_r+2$ and each opponent word $x\in D_j$,
- there is a reply word $y\in D_{j+1}$ agreeing with the strategy table at all positions below $n_{j+1}$, and the side gets the score it wants.

**Exactly one side must pass.** Record which one. Failure anywhere rejects the table. All colors needed in this calculation are already available since $j+1\le b_{r-1}$. The required reply, if present, is unique by prefix separation.

For a fixed enumeration independent of the input data, include unrealized colors as well. Start with all bit vectors of the indicated atomic length. Recursively take the previous palette times the possible lists of winner bits. Testing unrealized colors makes no difference.

This completes the definition. There is no variable ranging over infinite strings, proofs, or unspecified good approximations. Everything can be exhaustively checked. The palette grows extremely fast.

## 3. Why genuine determinacy produces finite tables

Work first at a fixed $d$ in $T_e$. Define ideal colors on infinite streams by the same recursion, using ordinary winning strategies against every opposing stream. The ideal color at any fixed depth and arity is definable by a formula of second-order arithmetic. Indeed the previous color test is a finite disjunction, and winning means existence of a pair of streams with the strategy property for all plays. A player's own previous moves can be reconstructed from the opponent's history, so the strategy format gives the usual perfect-information game.

For Solo, I wins if a suitable stream exists, and otherwise II wins. For Opening the game reduces to a matrix of bits $B(n,m)$. If some row is all ones I can use it. Otherwise II can answer each $n$ with the least $m$ with $B(n,m)=0$, by comprehension. For Question, either some initial $n$ wins against every II stream, or for every $n$ there is a winning II stream. In the latter case countable choice supplies a sequence of streams, and II follows the stream selected by the opening question. Full uses PD. Two genuine winning strategies cannot coexist because they generate a unique play against each other by recursion.

Build the pools of actual streams successively. To pass from pool $i$ to pool $i+1$ retain everything and add the following finite lists.

1. For all eligible games at all depths with parameters already in pool $i$, include both words of a genuine winning strategy.
2. For all strategy pairs and opponents already in pool $i$, add the actual response stream for each side.
3. For all pairs of opposing strategies already in pool $i$, add both streams of their actual play against one another.

Only finitely many selections are needed. For internally finite lists the existence of a coded list of choices is proved by induction on its length, with one more witness appended at each step. This does not invoke countable choice.

At each pool choose its cutoff after these additions. Include all required bounds from the preceding pool, the first entries of the new streams, a first difference for every distinct pair and a place of deviation from the constant of the same head for each nonconstant stream. Then adding all constants below the cutoff preserves separation. Start with a sufficiently large initial interval of constants.

Finally take $L$ larger than every requested prefix length, index and entry at indices used by the checks, including remote indices used for strategy lookups. Restrict to length $L$ and replace any remaining oversized, unused entries by zero. This retains all needed bits and separation.

By induction on depth, the finite colors agree with the ideal ones on the required pools. The ideal winner available at $i+1$ can answer every later test by step 2. For exclusivity suppose two strategy pairs in that pool passed for opposite sides. Their joint play is already in pool $i+2$ by step 3. Test both at $j=i+2$, which is allowed even when $i=b_r$. By separation in pool $i+3$ the two tests see the very same play. Its score cannot be both ways. This proves existence of the required finite table at the fixed depth.

## 4. Reading ordinary quantifiers out of colors

Here and below use a relational presentation, with number variables, stream variables, and graphs as in the basic color. A number is represented by the head of a word. Its other entries are ignored. Function terms are eliminated by graph variables. The prefix graph is a definitional extension by the recursion of §2. It can equivalently be taken as a total, single-valued graph obeying that recursion.

For a formula $\varphi$ of quantifier depth at most $r$ with variables assigned to slots of a $k$-tuple, $k+2r\le 3d$, define its sampled evaluation at stage $i\le b_r$ on tuples from $D_i$. Use actual atomic bits and Boolean operations. For an existential quantifier use words from $D_{i+2}$, evaluating the child at $i+2$ and using heads for number variables. Universals are dual.

**Lemma.** The evaluation is a function of $c_r$ and the indicated variable slots. It is unchanged by admissible changes of stage, unused slots, or representatives of the same numbers. In addition, for an existential formula at stage $i$,

- a true instance has a witness at $i+2$,
- a false instance has no witness even among the words at $b_r+2$, with the child evaluated there.

Here and in using the lemma the variables held fixed keep their values. A witness found at an intermediate stage may therefore be used in the earlier existential statement.

**Proof.** Proceed by formula induction. The atoms and Boolean cases are immediate, using retention of previous colors. In $\exists z\,\psi$, let the Solo game award I a win exactly when $\psi$ holds on its stream $u$ (or its head). This is a subset of the previous colors by the induction hypothesis applied with two extra slots.

If I passes, take a dummy opponent at $j=i+1$. The reply at $i+2$ gives the witness. If II passes, test every potential witness as I's word at $j=b_r+2$. The reply is available at $j+1=b_{r-1}$. The truth of $\psi$ ignores the extra slot and is stage independent by induction, so it is false for every such witness. This proves the two assertions and shows that the winner bit computes the existential.

To compare different representatives or contexts, carry a witness in the affirmative context to the common later stage $b_r+2$. The induction hypothesis on $\psi$ transfers its truth. A negative answer in the other context would exclude this witness. For different available depth bounds first decrease them to the actual depth, since the sampled evaluation itself depends only on the formula, assignment and starting stage. This proves the lemma.

The winning strategy in this argument is chosen at the tuple's first appearance. That is early enough even when the evaluation starts later. Using only answers against opponents present at the time of choice would invalidate the negative half of the proof.

## 5. Why the sampled arithmetic satisfies the axioms locally

Take assignments far enough from the last stage to leave room for the formulas in question. Section 6 gives generous uniform bounds.

**Arithmetic.** On present numbers, successor, addition, multiplication, word evaluation and prefix coding have their actual values available at the next stage. This follows from the growth bounds and the available constant words. The defining equations and uniqueness hold literally. For extensionality, if two present streams differ, the current cutoff already sees a difference. The number intervals have no holes. Consequently induction holds locally for arbitrary formulas. A counterexample to an induction conclusion would occur at some admissible stage. At that same stage take the first failing number in the interval up to it. Stability of the formula and availability of predecessors contradict the base or step. This argument uses induction on a finite predicate in the metatheory.

**Comprehension.** Let $\varphi(n,\bar a)$ be any formula. Use the Opening game in which II should answer I's initial question $n$ with the bit $m$ defined by

$$
(m=1\land\varphi(n,\bar a))\ \lor\
(m=0\land\neg\varphi(n,\bar a)).
$$

Give I the complementary score. This is a legitimate subset of the preceding colors by the lemma. Use one more refinement than needed for the displayed predicate.

I cannot pass. Its opening number is fixed as $s(0)$, and at the first opponent pool one of the constant zero or one words gives the correct answer. The formula ignores every later move. Hence II passes. Its **first strategy word** $s$ is available one stage after the parameters. For every later visible $n$, test it against the constant word of value $n$. The check forces $s(n)$ to be the correct bit. This supplies the comprehension set for the entire range used in the local axiom, including numbers introduced after $s$.

A stream presentation may also demand functions for total single-valued relations $\varphi(n,m)$. Use the same game with II required to satisfy $\varphi(n,m)$ whenever an $m$ exists, with zero as default otherwise. This yields the ordinary passage between sets of pairs and streams. No assumption of a separately supplied comprehension table occurs in the test.

**Choice for the Question test.** For $T_C$ use the equivalent game scheme with I's payoff $\psi(u(0),v)$, allowing parameters. The upper direction was just proved in §3. Conversely, if for every $n$ there is some $v$ with $\varphi(n,v)$, give II this as its objective. I cannot win, since its first move is fixed. A winning strategy for II provides a choice sequence by running it against each constant I stream in turn. The resulting sequence has a single code by comprehension. This equivalence is internal to $Z_2$ and uses no prior choice in the reverse direction. In the sample the game scheme is validated by the next argument, since a parameter standing for $u(0)$ is read only through its head.

**Projective determinacy for the Full test.** Given the formula $\psi(\bar a,u,v)$ for I's payoff, the lemma makes it a subset of lower colors. Use Full and take the passing strategy pair $s,t$. To see that this gives the usual strategic assertion, consider two later words $u,v$ claiming to be a compatible play with the wrong payoff. Let $j$ be a stage containing both words and the strategy, at least one after the parameters' first appearance. Run the check against the opponent word at stage $j$. Its prescribed response $y$ at $j+1$ has the correct payoff. If the purported response differs from $y$, separation in $D_{j+1}$ supplies an actual index below $n_{j+1}$ at which the strategy equation fails. That number and the indices and entries needed to verify the failure are available within a few more stages, by the growth bounds. Thus the sampled universal assertion that the play follows the strategy would be false. If the purported response equals $y$, stability gives the correct payoff directly.

In particular the proof needs both parts of the response test. There must exist a reply inside the sample, and a wrong alternative must be detectably incompatible. A test that merely checks every compatible pair already present can pass vacuously.

**Simplification.** In the stronger version one can discard Solo and Opening altogether. Use Full with the scoring predicate ignoring $v$ for projection, or using just the two heads for comprehension. The same color lemma proves those predicates available. The upper argument also works unchanged. The two special views are useful for isolating the weaker comparison theory.

## 6. From a finite proof to a real arithmetic witness

Here are details of the intended uniformity argument. Use a classical relational sequent calculus with cut, free variables, eigenvariables and equality, with ordinary finite derivations. Use the two-sorted theories in §1 with the graph axioms above. Game axioms use the strategy format of §2.2. Use the Question game presentation of $T_C$ from §5. Replacing ordinary strategy codes by this format or vice versa is elementary in $Z_2$. A strategy that refers to both sides' past moves can reconstruct its own past by finite recursion.

Normalize the desired conclusion to a closed existential sentence with a bounded arithmetic matrix, retaining that matrix also in its original arithmetic notation for the last step. Let $m$ exceed the size of the resulting proof, of the original conclusion and of the expansions of the relevant axiom templates, including any game predicates used in §5. One can use $d\ge 100(m+1)^2$. The constants here are slack, not an optimized bound.

Start at stage zero with a supposedly false end sequent. Follow a false premise toward an initial sequent.

- Boolean rules, structural rules, equality and cut use the color lemma at the current stage. Extra free variables may be given the constant zero word.
- A false universal on the right or true existential on the left supplies its eigenvariable within two stages. The other quantifier rules use the specified instance at the current stage. The negative part of the lemma validates instantiation at a later admissible stage. Relationalization avoids any need to interpret unbounded terms in one step.
- Thus a branch of length at most $m$ reaches an initial sequent by stage $2m$. No more than $m$ variables need be retained at a time. At a nonlogical initial sequent, strip universal closures by the same witness rule. For the verifications in §5 one may use another $2m$ stages for quantifier descents, $2m$ for evaluating graph terms or exhibiting a failure of the strategy equation, and $2m+10$ for extra witnesses and comparisons. All sampled formulas needed there have depth at most $m+2$ and at most $2m+4$ context slots after dropping unused slots. These bounds give $i\le h-3r$ and $k+2r\le3d$ with room to spare. The stage bounds concern evaluation of formulas, not the number of times a bounded finite loop is run.

There is no false initial sequent by §5. Thus the sampled existential conclusion holds. The existential witnesses are actual integers below $L$. To check the remaining bounded arithmetic formula, evaluate each term by its graph using at most one additional stage per operation. For a bounded quantifier advance to an interval containing its bound. Every integer up to it has a constant representative there, and all larger numbers fail the guard. The lemma allows evaluation at that stage. Induction on the original matrix therefore gives actual bounded truth, not merely truth in a sample. This final check costs at most a linear number of additional stages in the original expression size along any branch.

All evaluations are on finite lists, with primitive recursive bounds obtained by iterating the palette construction, enumerating assignments and evaluating subformulas. The argument for uniform reflection uses ordinary PA induction on these finite computations and proof codes. In particular it does not form a model by assuming a coherent infinite sequence of accepting tables.

## 7. In the other direction and a numerical consequence

For each fixed standard depth §3 proves in $T_e$ that a table exists. To use uniform reflection one needs more than separate existence of such proofs. The intended proof generator takes $d$, enumerates the formal palettes by primitive recursion, and writes the formulas for ideal colors by substitution in order of depth. It instantiates the appropriate determinacy, induction and comprehension schemes and concatenates the finite list of pool-extension arguments from §3. Arbitrary pool sizes are handled by an induction axiom within the generated proof. Witnesses can be collected into a single real coding a finite sequence of streams. The terminal conclusion is the ordinary $\Sigma^0_1$ assertion that an accepting table and a terminating successful check exist. Unrolling the palette loops at the fixed depth and using the defining equations of the checker gives that assertion from the construction.

The use of PA here is to check the structure of the generated derivation by induction on depth and finite enumerations. There is no uniform projective truth predicate inside $T_e$. Uniform reflection applied to those proof codes yields $F_e$. This proof-generator argument, together with the bookkeeping of §6, is the part still to be implemented if a formally verified PA theorem is wanted.

Let $B_e(d)$ be the least passing word length $L$. If the proposed reduction is correct, then for every program that $T_e$ proves total, **on all sufficiently large inputs $d$ its output is less than $B_e(d)$**. Indeed take the one fixed proof of totality, present it with a separate existential output and computation certificate and a bounded checking matrix. At large depth the number $d$ is already available at stage zero. Instantiate there and apply the witness argument to any accepting table. The output is an actual standard integer below its length. This uses the particular program whose totality is proved.

## 8. Checks, implications and limits

### Why a delay alone is too weak

For a binary coloring of strings of a fixed length, let two players produce strings in alternating order. I wins if their colors agree. Backward induction supplies either a color-preserving map that must answer before the next input, or a color-reversing map allowed to read that input first. Both cannot exist, since the composite would reverse color and have a fixed point constructed one symbol at a time. This proof works separately at every finite length. There is no need for a large cardinal in that argument.

In the present test, even the opening rule “II must answer $n$ with $n+1$” already forces an early word to give the successor of every later visible number. To rule out a passing I strategy one can test its fixed opening against the appropriate constant one pool later. More generally an opening rule can refer to a color built from previous games. The table must work for all those choices at once. It cannot wait to see a later question and then replace its strategy word.

As a check on the move convention I enumerated all 65,536 payoffs on two rounds with binary moves. Each had exactly one winning side. I also checked unique joint play for all 2,097,152 pairs of deterministic three-round binary strategies, and distinct prefix codes on the five-symbol alphabet through length five. These verify small components only. I did not enumerate the full tables at depth $d$.

### Relation to the literature

- [Olivier Finkel, *The Determinacy of Context-Free Games*](https://arxiv.org/abs/1312.3412) obtains the strength of effective analytic determinacy even with a real-time one-counter Büchi automaton specifying the payoff. The automaton has a finite description and the runs are infinite.
- [Dmytro Taranovsky, *Finitistic Properties of High Complexity*](https://arxiv.org/pdf/1707.05772), Definitions 6.3–6.4, Theorem 6.7 and the discussion at the end of §6, is the closest precedent I found. It relates projective determinacy to finite games using sufficiently good estimators. The semantics of sufficiency quantifies over families of estimators. The paper separately conjectures equiconsistency results for an axiomatization. The test here uses an explicit check of one finite object. I have no reduction establishing that conjecture for the author's own axioms.
- In [D. A. Martin, *Determinacy of Infinitely Long Games*, Chapter 8](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf), the Martin–Steel results give projective determinacy from infinitely many Woodin cardinals for games on natural numbers. In ZFC with that hypothesis, the actual natural numbers and all streams give the interpretation needed in §3.
- [Peter Koellner and W. Hugh Woodin, *Large Cardinals from Determinacy*](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf), Theorem 7.10 in the linked version, obtains a model of ZFC with a Woodin cardinal from second-order arithmetic with boldface $\Delta^1_2$ determinacy. This fragment is covered by $T_1$. The distinction between parameters allowed and forbidden is important.

In particular, accepting the lower argument, $F_1$ implies $\mathrm{Con}(T_1)$ and hence the consistency of ZFC with one Woodin cardinal, using the cited result. Thus ZFC with one Woodin cardinal cannot prove $F_1$ if that theory is consistent. In contrast, ZFC proves the weaker finite tests by working with the actual naturals and all streams. This comparison does not identify an exact number of Woodin cardinals equivalent to the scheme.

### What has and has not been compressed

The checker has no list of set-theory axioms and does not enumerate proofs. Comprehension comes out of game play. However, its basic colors do include arithmetic and prefix access, and passing from colors to every possible way of scoring them deliberately retains a great deal of logical expressive power. This is a candidate for studying finite consequences of determinacy. It is considerably more engineered than a period question about a single sequence of algebras.

