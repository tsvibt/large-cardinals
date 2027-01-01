# Glossary

Written by Claude (claude-opus-5-6) on 2026-12-31 from the index pages of this repository's folders, the pages in `principles/` and `definitions/`, and `AGENTS.md`. Not peer reviewed.

The short codes come first, then all other terms in alphabetical order. Each entry is a reminder in plain words, and its link leads to the page that says more. The linked page is the reference, above all for the exact definitions of the large cardinals. New here? [START-HERE.md](START-HERE.md) gives three reading paths.

## Codes of the principles

All are statements about finite objects, except JI. Unless the last column says otherwise, the principle itself is **open**: no proof from ZFC alone and no refutation is known here. The bounds on its strength are mostly **draft**. [The table of principles](principles/README.md) gives the bounds and the status of each.

| code | name | in plain words | note |
|---|---|---|---|
| [3Q](principles/3q.md) | Three Questions | A form of RW with three yes-or-no questions about a matrix of bits. | equivalent to RW (draft) |
| [A](principles/arrows.md) | A Family of Arrows | In a large family of small conflicting diagrams of arrows, some diagram must behave well at one common scale. | draft |
| [BJ](principles/bj.md) | Blocks of Copying Jumps | Can a list of points be pushed through many blocks of jumps, where each block starts where the one before ended? | no lower bound known |
| [BM](principles/bm.md) | Boolean matrix copies | How far can a graph copy its own matrices of bits? | line stopped: too close to a model of set theory in disguise |
| [CD](principles/cd.md) | Bounded descent in Cᵢ terms | How long can a descending list of terms be when the length of its codes is limited? | no lower bound known |
| Conjecture F | [Simultaneous filtering of Laver rows](principles/laver-filtering.md) | A statement about where the periods of rows in the Laver tables double. | **not** the principle F |
| [CS](principles/cs.md) | Common-Source Copies | One block of points is copied onto every subset of the same size in a larger block, and scores are kept. | needs less than it was aimed at (checked by a second reader) |
| [D](principles/deletion.md) | Deletion | Indices are deleted from a finite table round by round. Some must survive a given number of rounds. | not DD and not D₂; implies UNF (draft) |
| [D₂](principles/root-descent.md) | Square-root descent | A statement about squares and periods in the Laver tables. | no consistency bound known |
| [DD](principles/dd.md) | Delayed deletion | Strings of bits, called masks, delete items from a list. | follows from LT (checked by a second reader); the converse is open |
| [DS](principles/ds.md) | Insertion on disjoint stars | An insertion rule on finite sets of numbers, drawn from work of Harvey Friedman. | upper bound checked by a second reader, assuming a published theorem; lower bound draft |
| [EC](principles/ec.md) | Rank Exact and Cover | A finite board must contain a copy of itself that preserves certain colorings. | needs less than it was aimed at (draft) |
| [ET](principles/et.md) | Extremal trees, also Conflicting Trees | A form of RW without a game, about largest families of conflicting trees. | equivalent to RW (draft) |
| [F](principles/f.md) | Full-Domain Triples | Finite multiplication tables with many marked levels. One row must visit any three marks in turn and stay under control in between. | the most studied principle here; has Lean proofs |
| [FC](principles/fc.md) | Expression Colors | F restated as a coloring of formal expressions. | equivalent to F (draft) |
| [FP](principles/fp.md) | Finite pile | A form of RW in which the scale is chosen after play. | equivalent to RW (draft) |
| [GW](principles/gw.md) | Greedy Words | A scan keeps each word that matches no earlier kept word. Whole intervals of letters must move without changing the result. | draft |
| [JI](principles/ji.md) | One infinite jump system | One countably infinite system of jumps. | not a finite statement; there for comparison |
| [L2](principles/l2.md) | Periods of rows one and two | Is the period of row 1 of a Laver table never larger than that of row 2? | from the literature; open |
| [LP+](principles/lp-plus.md) | Leftmost Paths, two grids plus | A finite game about paths that survive on a board. | draft |
| [LT](principles/lt.md) | The Laver period statement | The periods of the first rows of the Laver tables grow without bound. | from the literature; the project's benchmark |
| [P](principles/p.md) | Bare Triples | F without its second rule. | has an elementary proof: checked by a second reader, assuming parts of earlier notes that are drafts |
| [PF](principles/pf.md) | Partial Functions | F restated with a finite list of partial functions. | equivalent to F: checked by a second reader (AI agents, reported by the source) |
| [PS](principles/partial-swaps.md) | Partial Swaps, also Moving words | Letters are moved past the end of a block, one at a time, while a greedily chosen set of words stays the same. | the sources call it P, but it is not Bare Triples; main bounds checked by a second reader (AI), assuming published theorems |
| [PV](principles/pv.md) | Private Team Prices | Players on a board are offered tokens at prices, and may take only their own. | needs less than it was aimed at (draft) |
| [Q](principles/q.md) | Marked Quadruples | As F, but one row must visit any four marks. | implies F (Lean-checked, reported by the source). In the Lean package `replay`, Q is [another statement](lean/README.md#the-two-principles-in-brief) |
| [RW](principles/rw.md) | Replay Windows | A finite game in which the opponent may replay earlier decisions. | has Lean proofs |
| [S](principles/s.md) | One public game | A simpler relative of RW. | ZFC proves it (draft), so it serves as a control |
| [SH](principles/sh.md) | Shared Team Prices | PV, but a player may also take tokens of others. | needs less than it was aimed at (draft) |
| [UNF](principles/unf.md) | Unique normal forms | A finite system of jumps in which undoing jumps always leads from a point to one final point. | both bounds are checked by a second reader, each assuming a published theorem |
| [XM](principles/xm.md) | Crossed Matchings | A board of words is scored, then copied, and the copying map joins the board. The old scores must still be right. | needs less than it was aimed at (draft) |

## Codes of theories and hypotheses

| code | meaning | more |
|---|---|---|
| B | A hypothesis of this project about embeddings between ranks. It suffices for F. | [rank condition B](definitions/rank-condition-b.md) |
| Con(T) | The theory T proves no contradiction. | [strength statements](definitions/finitary-principle.md#strength-statements) |
| H(2) | The Lean form of a 2-huge cardinal: one measure of 2-huge type. | [principle F](principles/f.md#what-suffices-for-f) |
| I3, I2, I1, I0 | The rank-into-rank axioms, among the strongest large cardinal axioms on these pages. | [rank into rank](definitions/rank-into-rank.md) |
| IΣ₁ | The part of Peano arithmetic with induction only for Σ₁ formulas. | [Peano arithmetic](definitions/peano-arithmetic.md) |
| KW | A theorem of Koellner and Woodin, taken as an unproved hypothesis in the Lean lower bound for RW. | [Lean: not proved](lean/README.md#not-proved-1) |
| PA | Peano arithmetic. | [Peano arithmetic](definitions/peano-arithmetic.md) |
| PD | Projective determinacy, explained below. | [words used for RW](principles/rw.md#words-used) |
| R(T), also 1-Con(T) or RFN(T) | Σ₁ reflection for T: whenever T proves that a mechanical search succeeds, it does succeed. RFN with Π⁰₂ is the same for "for every, there is" statements. | [strength statements](definitions/finitary-principle.md#strength-statements) |
| SRP | The stationary Ramsey scheme. | [its page](definitions/stationary-ramsey-scheme.md) |
| T | In the table of principles: ZFC with the finite subtlety scheme. Elsewhere often just "some theory". | [finite subtlety scheme](definitions/finite-subtlety-scheme.md) |
| T⁺ | A theory of this project with unboundedly many extendible targets for one embedding. | [T⁺](definitions/t-plus.md) |
| T_H | ZFC with one axiom for each n: there is an n-huge cardinal. | [finite hugeness scheme](definitions/finite-hugeness-scheme.md) |
| Tₚ | ZFC with stationary partitions in every finite arity. | [stationary partitions](definitions/stationary-partitions.md) |
| V, V_α | V is the universe of all sets. V_α is the set of sets of rank below the ordinal α. | [conventions](definitions/README.md#conventions-for-the-index) |
| WA₀ | The Wholeness Axiom in a weak form. | [Wholeness Axiom](definitions/wholeness-axiom.md) |
| ZF, ZFC | The usual set theory, without and with the Axiom of Choice. | [ZF and ZFC](definitions/zf-and-zfc.md) |

## Terms

Names of large cardinals are marked with "(cardinal)". In these entries an *embedding of V* means an elementary embedding of the universe V into a transitive class M, and j is its name.

### 0 to 9

- **0♯ ("zero sharp")**: a real number that codes the truth about certain indistinguishable ordinals in Gödel's universe L. "0♯ exists" goes beyond ZFC. [More](definitions/zero-sharp.md)
- **2-huge (cardinal)**: see *n-huge*.

### A

- **All degrees of subtlety**: one axiom saying that for every n there is an n-subtle cardinal. It is stronger than the finite subtlety scheme. [More](definitions/all-subtle-degrees.md)
- **Almost 2-huge (cardinal)**: like 2-huge, but M need only contain the sequences of each length strictly below j(j(κ)). On paper, one such cardinal suffices for F. [More](definitions/almost-2-huge.md)
- **Almost huge (cardinal)**: like huge, but M need only contain the sequences of each length strictly below j(κ). [More](definitions/almost-huge.md)
- **Atlas**: the web site in this repository. It is a map that draws each principle between its bounds. [More](site/README.md)
- **Axiom (in Lean)**: a declaration that adds an unproved assumption to the logic. The project's Lean files declare none, by a text search. Their audits allow only Lean's three usual ones. [More](lean/README.md#sorry-and-axioms)
- **Axiom audit**: a check that lists the axioms behind each Lean theorem. It does not show an assumption that is written into the theorem as a hypothesis. [More](lean/README.md#sorry-and-axioms)

### B

- **Base theory**: the weak theory, usually PA, in which an implication such as "F implies Con(T)" is proved. The weaker the base, the more the implication says. [More](definitions/finitary-principle.md#strength-statements)
- **Bound**: a theorem or claim that limits the strength of a principle from one side. See *upper bound* and *lower bound*.

### C

- **C⁽ⁿ⁾-extendible (cardinal)**: extendible, with the extra demand that the rank at the image of κ gives correct answers to questions of complexity n about V. [More](definitions/c-n-extendible.md)
- **Checked by a second reader**: a status word. A reader who did not write the argument went through the whole of it and found that it holds. So far the recorded readers are AI systems. It is not peer review. [More](AGENTS.md#status-words)
- **Closed unbounded set, or club**: a subset of a cardinal that reaches arbitrarily high and contains its limits below the cardinal. [More](definitions/README.md#conventions-for-the-index)
- **Conditional theorem**: a theorem that takes an unproved statement as a hypothesis. The Lean lower bound for RW is the main case. [More](lean/README.md#words-used-in-the-tables)
- **Consistency**: a theory is consistent if no proof from it ends in a contradiction. Written Con(T). [More](definitions/finitary-principle.md#strength-statements)
- **Consistency strength**: an order between theories. T is at least as strong as S if a weak base theory proves "if T is consistent, then S is consistent". It gives no distance. [More](definitions/finitary-principle.md#strength-statements)
- **Continuous integration, or CI**: automatic builds on a clean machine, here by GitHub Actions. The workflow for the Lean packages built all three of them on 1 January 2027. [More](lean/CI.md)
- **Control**: a variant of a principle that is known to be weak. It shows which rule carries the strength. [Example](principles/s.md)
- **Critical point**: the first ordinal that an elementary embedding moves. Most large cardinals here are critical points. [More](principles/f.md#definitions)

### D

- **Definably Jónsson (cardinal)**: a coloring property asked only for colorings that can be defined in a stated way. The project's statement J(n) builds on it. [More](definitions/definably-jonsson.md)
- **Diagonal Mahlo (cardinal)**: the Mahlo property repeated along the cardinal itself. The strongest Lean lower bound for F is at this level. [More](definitions/diagonal-mahlo.md)
- **Draft**: a status word. Written down, not independently checked. It may be wrong. Most of this repository is draft. [More](AGENTS.md#status-words)

### E

- **Elementary embedding**: a map between two structures that preserves the truth of every first-order statement. [More](principles/f.md#definitions)
- **Elementary proof**: a proof by finite methods. A principle that has one is no measure of large cardinals. [More](history/README.md)
- **Equivalent over PA**: PA proves that each of two statements implies the other. [Example](principles/pf.md)
- **Erdős (cardinal), ω-Erdős**: a coloring property of finite subsets that yields an infinite sequence on which the color depends only on the number of points. The atlas uses a form with *regressive* colorings. [More](definitions/omega-erdos.md)
- **Exact structural reflection**: a scheme about structures that receive embeddings from smaller structures of the same class. It is studied beside *n-superstrong* cardinals. [More](definitions/higher-superstrong-and-esr.md)
- **Extendible (cardinal)**: for every λ above κ, some elementary map takes V_λ into a higher rank, first moves κ, and sends κ above λ. [More](definitions/extendible.md)

### F

- **Finitary principle**: a statement about finite objects in which each single case can be settled by a finite check. [More](definitions/finitary-principle.md#a-finitary-principle)
- **Finite degrees of compactness**: schemes that ask for only a fixed finite amount of strong compactness or supercompactness at a time. [More](definitions/finite-degree-compactness.md)
- **Finite hugeness scheme**: one axiom for each standard n, saying that an n-huge cardinal exists. [More](definitions/finite-hugeness-scheme.md)
- **Finite subtlety scheme**: one axiom for each standard n, saying that an n-subtle cardinal exists. [More](definitions/finite-subtlety-scheme.md)

### G

- **Gate**: the script `tools/check.py`, which every agent runs before a commit or push. It looks for private material and dead links, not for mathematical errors. [More](AGENTS.md#the-gate)

### H

- **Holds as written, holds with repairs named, gap, wrong**: the four possible verdicts of a second reader's report. A verdict is not itself a status. [More](reviews/README.md#the-four-verdicts), and [all reviewed claims](reviews/INDEX.md)
- **Huge (cardinal)**: the critical point κ of an embedding of V such that M contains every sequence of its members of length j(κ). [More](definitions/huge.md)

### I

- **Inaccessible (cardinal)**: an uncountable cardinal that cannot be reached from below by power sets or by short limits. [More](definitions/inaccessible.md)
- **Ineffable, almost ineffable (cardinal)**: every list of sets Aα ⊆ α agrees with one single set at many places. For *ineffable*, "many" means stationarily many. [More](definitions/ineffable.md)
- **Infinitely many Woodins**: an axiom that gives an infinite increasing sequence of Woodin cardinals. It suffices for RW. [More](definitions/infinitely-many-woodins.md)
- **Iterated ineffability**: the test for ineffability, applied again and again to its own answers. [More](definitions/iterated-ineffability.md)

### J

- **Jump**: in UNF and its relatives, an increasing map on the first part of a finite chain that throws its first moved point beyond its own domain. [More](principles/unf.md)

### K

- **Kernel, kernel check**: the kernel is the small program inside Lean that checks every step of a proof. A kernel re-check runs compiled proofs through it again. [More](lean/README.md)

### L

- **Large cardinal**: an infinite cardinal with a property so strong that ZFC, if it is consistent, does not prove that such a cardinal exists. [More](definitions/README.md)
- **Laver tables**: finite multiplication tables of size 2ⁿ, fixed by two laws. They are the model example of this project. [More](definitions/finitary-principle.md#the-benchmark)
- **Lean**: a proof assistant, that is, a program that accepts a theorem only if every step of its proof is checked. [More](lean/README.md)
- **Lean-checked**: a status word. Lean accepts a proof of the named theorem in the named file, with no `sorry` and no added axiom. It covers the formal statement with its hypotheses, not the words around it. At present the word repeats what the sources report. [More](lean/README.md#build-state)
- **Ledger**: short files that say which agent is working on what, and what was learned. [More](ledger/README.md)
- **Left distributive**: the law x(yz) = (xy)(xz). Each row of such a table respects the multiplication. [More](principles/f.md#definitions)
- **Level**: in F, a class of elements that the table ranks as tied. *Marks* are chosen levels. [More](principles/f.md#definitions)
- **Lower bound**: a proof that the principle implies something about a strong theory, for example that it is consistent. It does not say that a large cardinal exists. [More](definitions/finitary-principle.md#related-to-a-large-cardinal)

### M

- **Mahlo (cardinal)**: an inaccessible κ such that every closed unbounded subset of κ contains an inaccessible cardinal. [More](definitions/mahlo.md)
- **Mathlib**: the large library of Lean mathematics, by other people, on which the Lean packages build. [More](lean/README.md#versions)
- **Measurable (cardinal)**: an uncountable κ whose subsets can be split into large and small ones so that fewer than κ large sets always have a large intersection. [More](definitions/measurable.md)
- **Mitchell order**: a measure of how many layers of normal measures a measurable cardinal carries. [More](definitions/mitchell-order.md)
- **Model in disguise**: a finite statement that mostly encodes a piece of a model of set theory. The project avoids such principles when it looks for simple ones. Since 1 January 2027 they may be included if they are visibly marked. [More](method/criteria.md#the-statement-itself)

### N

- **n-huge, 2-huge (cardinal)**: like huge, with the length j(κ) replaced by the n-th image of κ. For 2-huge it is j(j(κ)). [More](definitions/n-huge.md)
- **n-ineffable, n-subtle (cardinal)**: versions of ineffable and subtle for lists indexed by n-tuples. [More](definitions/n-ineffable-and-n-subtle.md)
- **Nonstandard number**: an element of a model of arithmetic that lies beyond all ordinary numbers. Proofs inside PA must cover them too. [Where it matters](lean/README.md#main-theorems)

### O

- **Open**: a status word. Stated, with no proof and no refutation known to the project. [More](AGENTS.md#status-words)
- **Ord is Woodin**: the class of all ordinals behaves like a Woodin cardinal. [More](definitions/ord-is-woodin.md)

### P

- **Peano arithmetic, PA**: the usual first-order theory of the natural numbers, with induction. It is the usual base theory here. [More](definitions/peano-arithmetic.md)
- **Period**: in a Laver table, the length after which a row repeats. [More](principles/lt.md#definitions)
- **Π₁ statement (Pi-1, also Π⁰₁)**: "every number passes a mechanical test". One failed test would refute it. Consistency has this form. [More](definitions/finitary-principle.md#a-finitary-principle)
- **Π₂ statement (Pi-2, also Π⁰₂)**: "for every number there is a number that passes a mechanical test". Most principles here have this form. [More](definitions/finitary-principle.md#a-finitary-principle)
- **Primitive recursive**: computable by a program whose loops have bounds fixed in advance. [Where it is used](principles/f.md#finite-statement)
- **Projective determinacy**: in every infinite game of a wide definable class, one player has a winning strategy. It follows from infinitely many Woodin cardinals. [More](principles/rw.md#words-used)
- **Proper class of, or class-many**: above every ordinal there is one. [More](definitions/README.md#conventions-for-the-index)
- **Provenance header**: the note at the top of an imported file that says where it came from, who wrote it, and its status. [More](results/README.md#how-to-read-a-provenance-header)

### R

- **Ramsey (cardinal)**: every two-coloring of the finite subsets of κ has a set of size κ on which the color depends only on the number of points. [More](definitions/ramsey.md)
- **Rank**: the stage at which a set first appears when the universe is built up. V_α holds the sets of rank below α. [More](definitions/README.md#conventions-for-the-index)
- **Rank-into-rank (cardinal)**: axioms that give an elementary embedding of a rank, or a close relative, into itself. The axiom I3 proves LT (published, Laver). [More](definitions/rank-into-rank.md)
- **Reflection (for a theory)**: whenever the theory proves a statement of a certain simple form, that statement is true. See R(T) in the table above. [More](definitions/finitary-principle.md#strength-statements)
- **Reflection (for a cardinal)**: what holds at the cardinal already holds at some smaller one. This is a different use of the word. [More](definitions/README.md#conventions-for-the-index)
- **Refuted**: a status word. Shown to be false. The refutation has its own status, which may be draft. [More](AGENTS.md#status-words)
- **Retracted**: a status word. Claimed earlier and withdrawn by the side that claimed it. [More](AGENTS.md#status-words)
- **Row**: in a multiplication table, the function that sends y to x∗y for a fixed x. [More](principles/f.md#definitions)

### S

- **Scheme**: an infinite list of axioms, one for each ordinary number n. The single axiom "for every n" is different and stronger. [More](definitions/finitary-principle.md#four-distinctions-that-matter)
- **Shelah (cardinal)**: for every function f from κ to κ, some embedding of V first moves κ and has a target M that contains all sets up to the height j(f)(κ). [More](definitions/shelah.md)
- **Σ₁ statement (Sigma-1, also Σ⁰₁)**: "some number passes a mechanical test", or "this search succeeds". [More](principles/f.md#definitions)
- **`sorry`**: Lean's placeholder for a missing proof. A text search finds none in the project's Lean files. [More](lean/README.md#sorry-and-axioms)
- **Soundness**: what a theory proves is true. On these pages it usually means Σ₁ soundness, which is the same as Σ₁ reflection. It is more than consistency. [More](definitions/finitary-principle.md#strength-statements)
- **Stationary set**: a subset of a cardinal that meets every closed unbounded subset. [More](definitions/README.md#conventions-for-the-index)
- **Status word**: one of six words that say how well a claim is supported: draft, Lean-checked, checked by a second reader, open, refuted, retracted. [More](AGENTS.md#status-words)
- **Strength**: how strong a theory must be to prove a principle, and what the principle gives back. For most principles here only two bounds are claimed, and the exact strength is unknown. [More](definitions/finitary-principle.md#related-to-a-large-cardinal)
- **Strong (cardinal)**: for every height θ, some embedding of V first moves κ, sends it above θ, and has a target M that contains all sets of rank below θ. [More](definitions/strong.md)
- **Strong and Woodin classes**: ZFC with arbitrarily large strong and arbitrarily large Woodin cardinals. It appears in the lower bound for UNF. [More](definitions/strong-and-woodin-classes.md)
- **Strongly compact (cardinal)**: every κ-complete filter on any set extends to a κ-complete ultrafilter. [More](definitions/strongly-compact.md)
- **Strongly unfoldable (cardinal)**: a version of strong for embeddings of small models of size κ. [More](definitions/strongly-unfoldable.md)
- **Strongly uplifting (cardinal)**: V_κ, with any added predicate, is an elementary part of arbitrarily large higher ranks V_γ with γ inaccessible and a suitable predicate. [More](definitions/strongly-uplifting.md)
- **Subtle (cardinal)**: for every list of sets Aα ⊆ α and every closed unbounded set, two of the sets at points of that set agree. [More](definitions/subtle.md)
- **Super almost huge (cardinal)**: almost huge, with arbitrarily large targets j(κ) for the same κ. [More](definitions/super-almost-huge.md)
- **Supercompact (cardinal)**: for every λ, some embedding of V first moves κ, sends it above λ, and has a target M that contains all λ-sequences of its members. [More](definitions/supercompact.md)
- **Superhuge (cardinal)**: huge, with arbitrarily large targets j(κ) for the same κ. [More](definitions/superhuge.md)
- **Superstrong (cardinal)**: some embedding of V first moves κ and has a target M that contains all sets of rank below j(κ). [More](definitions/superstrong.md)

### T

- **Tied to**: in the table of principles, the large cardinal that a principle came from or was aimed at. It is not a claim about strength. [More](principles/README.md#how-to-read-the-tables)
- **Two measurables and a Ramsey**: two measurable cardinals with a Ramsey cardinal above both. It appears in the upper bound for LP+. [More](definitions/two-measurables-and-a-ramsey.md)

### U

- **Ultrafilter, measure**: a way to call each subset of a set either large or small, so that exactly one of a subset and its complement is large. [Where it is used](definitions/measurable.md)
- **Upper bound**: a proof of the principle from a theory, usually ZFC with a large cardinal. It shows that the cardinal is enough, not that it is needed. [More](definitions/finitary-principle.md#related-to-a-large-cardinal)

### V

- **Virtually Woodin (cardinal)**: a weakening of Woodin in which the embeddings may exist only in a forcing extension of the universe. [More](definitions/virtually-woodin.md)
- **Vopěnka (cardinal)**: an inaccessible κ such that, among any κ structures of one kind in V_κ, one embeds elementarily into a different one. The [Vopěnka scheme](definitions/vopenka-scheme.md) says the like about proper classes. [More](definitions/vopenka.md)

### W

- **Weakly compact (cardinal)**: every two-coloring of the pairs from κ is constant on the pairs from some set of size κ. [More](definitions/weakly-compact.md)
- **Weakly supercompact (cardinal)**: a notion for set theory without Choice, given by small embeddings between ranks. [More](definitions/weakly-supercompact.md)
- **Wholeness Axiom**: adds to set theory a symbol for an elementary embedding of the universe into itself, with limits on how it may be used. [More](definitions/wholeness-axiom.md)
- **Woodin (cardinal)**: a δ such that for every A ⊆ V_δ some κ below δ is strong up to δ by embeddings that also preserve A. [More](definitions/woodin.md)

### Z

- **ZFC**: Zermelo-Fraenkel set theory with the Axiom of Choice, the usual axioms of set theory. ZF is the same without Choice. [More](definitions/zf-and-zfc.md)
