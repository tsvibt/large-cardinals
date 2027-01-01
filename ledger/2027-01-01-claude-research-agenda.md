# Plan of fourteen pieces of mathematics: repairs, F and RW, and new principles

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the principle pages, the [index of reviews](../reviews/INDEX.md), the review summaries and the source notes linked below. Not peer reviewed.

who: claude
what: choose fourteen questions for research, in three lines, with what would count as success and as failure
paths: results/, ledger/
branch: claude/research
status: done
updated: 2027-01-01
for: none
takes: none

Nothing below is a result. Every expectation is a guess by the writer. Each piece goes into a new file, and no existing note is rewritten. Line 1 repairs arguments in which a second reader found a false or missing step. Line 2 works on the two main principles, F and RW. Line 3 looks for new principles by the [rules for the search](../method/search-rules.md) and judges them by the [criteria](../method/criteria.md). Every new result starts as a draft.

## Plan

### 1. Short domains in the infinite jump system (line 1)

- **Question.** One of the two closure facts in [Jumps.md](../results/program/quantifier-tradeoffs/Jumps.md) is proved with a false sentence: "If A_h ≤ M, then f(A_g)=A_g since any moved image exceeds A_f > B_g". The start A_f of a new map can lie far below M. Prove the closure fact in another way, or show that it is false.
- **Start from.** The section on the short-domain cutoff in [upper.md](../results/unf/increasing-lists/upper.md), where the same fact is proved for lists, and the [summary for JI](../reviews/2026-12-31-claude-deletion-ji-upper-vopenka-summary.md).
- **New file.** `results/program/quantifier-tradeoffs/Jumps-short-domains.md`
- **Success.** A full proof in the setting of JI, where a label is not determined by its endpoints. **Partial.** A proof under one extra clause that the construction can supply. **Failure worth keeping.** The exact place where the list argument uses data that JI lacks, with an example.

### 2. F without continuation, at every size (line 2, a negative result)

- **Question.** C asks, beyond F, that a row can be continued by a map that preserves multiplication. A table with 28 elements has F and not C on its four marks. Can every witness of F(k), for k at least 4, be changed into a witness of F(k) in which C fails for every choice of rows on every set of at least four marks?
- **Start from.** Section 2 of [huge-P-variants.md](../results/f/full-domain-triples/drafts/huge-P-variants.md), and Theorem 1 of [compatible rows](../results/f/compatible-rows/README.md), which does this for two weaker tests by replacing one row by a cut row.
- **Why now.** The earlier theorem is a model for the proof. Cutting a row is not allowed in F, so another change is needed, for example an added copy of a row with the same action on levels.
- **New file.** `results/f/full-domain-triples/F-without-C-in-place.md`
- **Success.** The transformation, proved over PA. It would show that a proof of C from F must change the table. **Partial.** Failure on all sets of marks that contain a fixed early block, or failure of the one-input test at the end of that section 2. **Failure worth keeping.** A proof that some natural class of changes always keeps C.

### 3. Missing ranks, and Crossed Matchings from soundness (line 1)

- **Question, part A.** Section 5 of [One-rank-expression.md](../results/supercompact/exact-and-cover/One-rank-expression.md) tests for a missing rank by [z<0]. That test is 0 also when z is the code −1 of a missing rank. Replace it by NOT([0<z] OR [z<1]), and prove again that the one-expression question gives back the original question.
- **Question, part B.** Section 7 of [Strength.md](../results/supercompact/exact-and-cover/Strength.md) derives Crossed Matchings from the soundness of ZFC with the finite subtlety scheme, for Σ⁰₁ statements. Write the one proof in ZFC, with the sizes and tests as variables, that this needs.
- **Start from.** Also the [summary for EC and XM](../reviews/2026-12-31-claude-ec-xm-friedman-lower-summary.md).
- **New file.** `results/supercompact/exact-and-cover/Missing-ranks-and-matchings.md`, with a small check script beside it.
- **Success.** Both proofs complete. **Partial.** One of them. **Failure worth keeping.** A test that the single expression cannot express.

### 4. Remarkable cardinals and one request at a time (line 3)

- **Question.** A remarkable cardinal is a supercompact cardinal whose embeddings need only exist in a forcing extension. [Partial Swaps](../principles/partial-swaps.md) turned Greedy Words into a question that matches virtually Woodin cardinals, by asking for the extension of a finite matching by one letter at a time. Do the same to [Deletion](../principles/deletion.md) or [UNF](../principles/unf.md), and measure the result.
- **New file.** `results/supercompact/one-request-deletion/README.md`
- **Success.** A short statement with an upper proof from a remarkable cardinal or from 0♯, and a first lower bound. **Partial.** The statement with the upper proof and a clear first open step below. **Failure worth keeping.** An elementary proof of the statement, with the reason why the requests lose their strength.

### 5. The lower bound of F as one proof in PA (line 1)

- **Question.** The reading of the [two-copies argument](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md) found that sections 2 and 4 use results of Hu for games that differ from the ones here, and use them for each standard size separately. Uniform reflection needs one proof with the size as a variable. State and prove the changed lemmas.
- **Start from.** Parts L2 and L3 of the [earlier audit](../results/f/full-domain-triples/reports/F-lower-bound-audit.md), and section 8 of [F-all-finite-subtleties.md](../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md).
- **New file.** `results/f/full-domain-triples/two-copies-uniform-proof.md`
- **Success.** All changed lemmas with proofs, and ranks and costs as explicit functions of the code of a formula. **Partial.** The game lemmas, with the decision lemma left as a precise statement. **Failure worth keeping.** A lemma whose changed form is false. The later paper lower bounds for F depend on this part.

### 6. Smallest tables for F (line 2, an exact computation)

- **Question.** What is the least number of elements of a table for F(4)? Known: 28. Compute the minimum over all subalgebras of the Laver tables with 8 to 128 elements, and over their quotients. Then improve the lower bound of 17 ordinary levels for five marks by hand.
- **Start from.** Section 2 of [huge-P-variants.md](../results/f/full-domain-triples/drafts/huge-P-variants.md) and the [growth bounds](../results/f/proof-lengths/F-proof-lengths.md).
- **Why now.** One row for each of four triples generates a witness, so the search is finite and small.
- **New file.** `results/f/small-witnesses/README.md` and `results/f/small-witnesses/search.py`, in plain Python, under 2 GB and ten minutes.
- **Success.** Exact minima in the searched class and a better bound at five marks. **Partial.** One of the two. **Failure worth keeping.** The range that was searched, with no smaller table.

### 7. Between bare triples and F (line 3)

- **Question.** P asks only that rows carry a marked a to b and b to c, and has an elementary construction. F also asks that the row stays below the next mark d on every level below c. Weaken this: the row may fail on the last r levels below c, or must obey the bound only on levels below a given function of the marks. Which of these questions are elementary, and which give F back?
- **Start from.** [P](../principles/p.md), [F](../principles/f.md), [two tests](../results/f/two-tests/README.md).
- **New file.** `results/f/partial-domain-variants/README.md`
- **Success.** One variant shown equivalent to F and a neighboring one shown elementary. **Partial.** One of the two. **Failure worth keeping.** The reason why thinning the marks does not repair the last r levels.

### 8. From determinacy to a coded model with a Woodin cardinal (line 1)

- **Question.** The lower bound of RW needs one sentence proved in second-order arithmetic with determinacy for definable games: some set of numbers codes a countable structure, with its satisfaction relation, in which every axiom of ZFC with a Woodin cardinal is true. Derive it from the proofs in Koellner and Woodin, *Large Cardinals from Determinacy*, Theorems 6.10 and 7.10, or state exactly which published step has to be taken as a hypothesis.
- **Start from.** Section 4 of [replay-windows.md](../results/rw/replay-windows/replay-windows.md), section 5 of [numerical-finitization.md](../results/rw/replay-windows/numerical-finitization.md).
- **New file.** `results/rw/replay-windows/coded-koellner-woodin.md`
- **Success.** The derivation, with every use of the published text located. **Partial.** A reduction to one explicit sentence. **Failure worth keeping.** A step of the published proof that is not uniform in the axioms.

### 9. Replay Windows with fewer replay points (line 2)

- **Question.** RW lets a play be taken up again from any boundary between moves. The proofs seem to need only the boundaries just before a whole word of the Challenger. Is the restricted question equivalent to RW over PA?
- **Start from.** Section 6 of [research-status.md](../results/rw/replay-windows/research-status.md) and the two simulations in [numerical-finitization.md](../results/rw/replay-windows/numerical-finitization.md).
- **Why now.** One direction holds because fewer demands are made. The other is a finite simulation with dummy moves.
- **New file.** `results/rw/replay-windows/fewer-replay-points.md`
- **Success.** Equivalence over PA with an explicit change of parameters. **Partial.** The lower bound argument goes through for the restricted question. **Failure worth keeping.** A winning strategy for the restricted game that cannot be carried back.

### 10. Jónsson and Rowbottom cardinals (line 3)

- **Question.** A Jónsson cardinal is one where every structure of that size has a proper elementary part of the same size. Find a finite question about algebras, and nested proper parts that leave out a value, that holds because of this and is not already Friedman's work or [CS](../principles/cs.md).
- **New file.** `results/measurable/jonsson-subalgebras/README.md`
- **Success.** A short statement with an upper proof and evidence of strength. **Partial.** A statement with an upper proof only. **Failure worth keeping.** A proof in ZFC, or an exact match with a known principle.

### 11. The first letter in the compiler for Greedy Words (line 1)

- **Question.** In section 5 of [Vopenka-greedy-words.md](../results/unf/copying-jumps/Vopenka-greedy-words.md), computations started with different first letters could give different answers in an order that is not well founded. Write the repaired compiler and prove that one list of patterns serves every first letter.
- **Start from.** Also the last section of [lower.md](../results/vopenka/greedy-words-swaps/lower.md), where the repair is sketched.
- **New file.** `results/unf/copying-jumps/Greedy-words-first-letter.md`
- **Success.** A full table of transitions and a proof of all defining equations, without uniqueness of recursion. **Partial.** The proof for one relation. **Failure worth keeping.** A query for which the reset of the first letter fails.

### 12. Replay Windows with one whole word (line 2)

- **Question.** At depth one the draft proves the principle from a measurable cardinal. The winning condition is then analytic in the given table. Is it enough that every real has a sharp? What does depth one give back: consistency of ZFC, or more?
- **Start from.** Section 2 of [research-status.md](../results/rw/replay-windows/research-status.md), section 3 of [replay-windows.md](../results/rw/replay-windows/replay-windows.md).
- **Why now.** The equivalence of analytic determinacy with sharps is a published theorem of Martin and Harrington. It must be looked up before it is used.
- **New file.** `results/rw/replay-windows/one-whole-word.md`
- **Success.** The better upper bound and a first lower bound. **Partial.** The upper bound. **Failure worth keeping.** The list of comprehension axioms that depth one does not supply.

### 13. From Expression Colors to F inside PA (line 1)

- **Question.** The proof that FC gives F uses an induction over all algebras, which the base theory of [F.md](../results/program/quantifier-tradeoffs/F.md) does not allow. Repair it by an induction inside one fixed algebra, over images under products of left multiplications, with explicit bounds on path length and size.
- **Start from.** The section "A finiteness lemma" there, section 1 of [Terms.md](../results/f/words-and-cuts/Terms.md), and the [summary for FC](../reviews/2026-12-31-claude-f-expression-and-partial-forms-summary.md).
- **New file.** `results/f/words-and-cuts/finiteness-in-PA.md`
- **Success.** A proof in PA with a primitive recursive bound. **Partial.** A proof in ACA₀ with the bound left implicit. **Failure worth keeping.** The instance of induction that cannot be avoided.

### 14. Shelah cardinals and prescribed agreement (line 3)

- **Question.** A Shelah cardinal has, for each function f, an embedding whose target agrees with the universe up to the image of f at the cardinal. It lies between Woodin and superstrong, where the repository has no principle. Vary [Conflicting Trees](../principles/et.md) or [Greedy Words](../principles/gw.md) so that the length of agreement is fixed by the image of a function given in advance.
- **New file.** `results/woodin/shelah-agreement/README.md`
- **Success.** A short statement with an upper proof from a Shelah cardinal that does not already work from a Woodin cardinal. **Partial.** The statement with its upper proof. **Failure worth keeping.** A proof from a Woodin cardinal, with the step that removes the extra strength.

## Left out on purpose

- Two reviewed points that are only wording: the orbit listed in the DD enlargement note, and remarks already made on the page about the Lean statements for RW.
- Open questions that seem too large for one sitting: whether one huge cardinal proves F, whether RW gives back more than one Woodin cardinal, and whether DD gives back the Laver period statement.
- Square sequences and subcompact cardinals, a further gap in the list of principles. It is a good next choice for line 3.

## Learned

- All fourteen pieces were carried out. Each has its own entry, `ledger/2027-01-01-claude-research-*.md`, which says what is claimed, with what status, and what is left. Two further pieces, on greedy kernels and on one infinite family of lists, came from the [candidates under the wider scope](../results/program/wider-scope-candidates.md).
- The reviews leave two kinds of gap: steps that are false as written, and steps proved for each standard number where one uniform proof is needed. The second kind is the more common one in the lower bounds.
- The notions of remarkable, Jónsson, Rowbottom and Shelah cardinals are in the [index of definitions](../definitions/README.md), and no principle page is built on any of them. Superstrong cardinals have been tried, in a [note on binary tables](../results/measurable/grid-and-path-windows/superstrong/Superstrong-and-first-disagreements.md) whose finite questions gave no strength.
