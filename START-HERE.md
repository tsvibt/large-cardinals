# Start here

Written by Claude (claude-opus-5-6) on 2026-12-31 from the index pages of this repository's folders, the principle pages for F, RW, UNF, P and LT, and the reports in `reviews/`. Not peer reviewed.

Three reading paths of about ten steps each. Choose the one that fits what you want to know:

1. [The mathematics](#path-1-the-mathematics-for-a-set-theorist), for a set theorist.
2. [The Lean proofs](#path-2-checking-the-lean-proofs), for someone who wants to check them.
3. [The AI systems](#path-3-how-ai-systems-produced-this-and-how-far-to-trust-it), for someone who wants to know how this was made and how far to trust it.

Every code and term is in [the glossary](GLOSSARY.md). Each step says what its status is, in the repository's own [status words](AGENTS.md#status-words). "Explanation" marks a page that explains or lists and repeats the statuses of others. **Nothing here is peer reviewed, and the readers and writers named are AI systems.**

## Path 1: the mathematics, for a set theorist

1. [What "finitary principle" and "strength" mean here](definitions/finitary-principle.md). It fixes the words: upper and lower bound, consistency, reflection, base theory. *Explanation.*
2. [The Laver period statement](principles/lt.md). The known example that the project measures itself against. *The proof from I3 is published. The exact strength is claimed in a preprint by Boyang Hu that this project has not verified: draft here.*
3. [Full-Domain Triples (F)](principles/f.md). The most studied principle, with its statement, its bounds and its known problems. *F is open. Its bounds have different statuses, given line by line.*
4. [F, hugeness and the Laver tables](results/f/f-and-hugeness-explained/README.md). Why the rules of F look as they do, and what a 2-huge embedding supplies. *Draft.*
5. [F from one almost 2-huge cardinal](results/f/exact-structural-reflection/F-almost-2-huge-upper.md). The upper bound on paper. *Its two main claims are checked by a second reader, assuming a tree construction that is [also checked](reviews/2026-12-31-claude-f-tree-algebra-summary.md). The rest is draft.*
6. [From F to set theory with Mahlo cardinals](results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), then [from F to an almost huge cardinal](results/f/exact-structural-reflection/F-almost-huge.md). The first is the base of the lower bounds on paper, and the second builds on it. *Both draft. Read the [report on the first part](reviews/2026-12-31-claude-f-lower-two-copies-columns-summary.md) beside them: it names two gaps. The [report on the almost huge bound](reviews/2026-12-31-claude-f-lower-almost-huge-summary.md) says "holds as written", assuming the earlier drafts.*
7. [Bare Triples (P)](principles/p.md). F without its second rule. It came from a huge cardinal and turned out to be elementary, so it shows how easily strength is lost. *The elementary construction is checked by a second reader, assuming parts of earlier notes that are drafts.*
8. [Replay Windows (RW)](principles/rw.md). A finite game aimed at Woodin cardinals. *RW is open. Upper bound on paper, from infinitely many Woodin cardinals: checked by a second reader, assuming the published Martin–Steel theorem. Lower bound on paper, one Woodin cardinal: draft, and its [report](reviews/2026-12-31-claude-rw-lower-one-woodin-summary.md) names one gap.*
9. [Conflicting Trees](principles/et.md). The same question with no game in it. *The equivalence with RW is checked by a second reader. The bounds are draft.*
10. [Unique normal forms (UNF)](principles/unf.md). A question about undoing jumps, aimed at Vopěnka cardinals. *UNF is open. Upper bound: checked by a second reader, assuming a published theorem of Hamkins. Lower bound, strong and Woodin cardinals: checked by a second reader, assuming a published theorem on core models. A lower bound that matches the upper one is open.*
11. [Three finite principles worth presenting](results/program/three-finite-principles/README.md). A short selection, which starts with [Deletion](principles/deletion.md), a shorter relative of UNF. *Draft.*

To work on an open question, try [what one huge cardinal gives for F](results/f/huge-one-extension/README.md). Whether one huge cardinal suffices for F is *open*; the note itself is *draft*.

## Path 2: checking the Lean proofs

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `98842fc4` and their build records. Not peer reviewed.

Start with the [finite reductions](lean/README.md#finite-reductions) and [upper bounds](lean/README.md#four-results-and-their-limits). The guides show exactly where each assumption enters. See the [Vopěnka construction](lean/cardinals/GW-CARDINALS.md) for Greedy Words, [fourth-mark games](lean/cardinals/FOURTH-DIFFERENCE.md), the [forward comparison in PA](lean/cardinals/UNIFORM-WIDTH.md) for F, and the [formal derivation](lean/replay-windows/steel/DERIVATION.md) for RW.

"Lean-checked" on this path first repeated what the sources report. **On 1 January 2027 all three packages were also built in this repository's continuous integration, with success** ([what the run shows](lean/CI.md#the-build-of-1-january-2027)). F and RW themselves are not proved in Lean. What is checked is what implies them and what they imply.

1. [Lean formalizations: what is checked, and what is not](lean/README.md). The list of theorems, their hypotheses, and the build state. Read the "assumes" columns. *Explanation; it is the reference for the build state.*
2. [The statement of F in words](principles/f.md#finite-statement), beside its Lean definition, `Table.IsF` in [Basic.lean](lean/cardinals/Cardinals/Triples/Basic.lean). Lean checks proofs, not meanings, so compare the two yourself. Step 5 links what two AI readers found. *F is open.*
3. [TwoHuge.lean](lean/cardinals/Cardinals/Triples/TwoHuge.lean), theorem `twoHuge_proves_F`. ZFC with one measure of 2-huge type proves F. *Lean-checked, reported by the source.*
4. [ConstructEnumeration.lean](lean/cardinals/Cardinals/Triples/ConstructEnumeration.lean), theorem `f_implies_diagonalReflection`. An earlier lower bound for F in Lean. Its guide is [MAHLO.md](lean/cardinals/MAHLO.md). *Lean-checked, reported by the source.*
5. [Do the Lean theorems about F say what the prose says?](reviews/2026-12-31-claude-f-lean-statements-summary.md) Two AI readers compared words and formulas. *Verdict: holds with repairs named. One gap stands, in the words and not in a Lean theorem. No proof was read and no build was run.*
6. [The statement of RW in words](principles/rw.md#the-finite-statement), beside [Game.lean](lean/replay-windows/Replay/Game.lean). *RW is open.*
7. [ReplaySteel.lean](lean/replay-windows/steel/ReplaySteel.lean), theorem `RW_of_infinitely_many_Woodins`. The upper bound for RW. It uses a formalization by other people. *Lean-checked, reported by the source.*
8. [WLower.lean](lean/replay-windows/Replay/WLower.lean), theorem `W.lower`, with its guide [ONE-WOODIN.md](lean/replay-windows/ONE-WOODIN.md). The lower bound for RW. A theorem of Koellner and Woodin enters as an unproved hypothesis, which an axiom report does not show. *Lean-checked only as an implication from that hypothesis, reported by the source.*
9. [Do the Lean theorems about RW say what the prose says?](reviews/2026-12-31-claude-rw-lean-statements-summary.md) The same comparison for RW. *Verdict: holds with repairs named. No error and no gap stands, only points of wording. No proof was read and no build was run.*
10. [`sorry` and axioms](lean/README.md#sorry-and-axioms). What a text search found, and what such a search cannot show. *Explanation.*
11. [How the packages are built in the open](lean/CI.md). Pinned versions, downloads and risks. To build by hand, use the commands under "How to build" in [step 1](lean/README.md), because a plain `lake build` does not work for every package. *Explanation; it has the result of the build of 1 January 2027.*

## Path 3: how AI systems produced this, and how far to trust it

1. [The front page](README.md). What the project claims, what failed, and who wrote what. *Explanation.*
2. [How the work is done and checked](method/process.md). Which AI system did what, and what each kind of check can show. *Explanation.*
3. [The status words](AGENTS.md#status-words). Six words carry all the trust on these pages. Most of the repository is at the lowest of them that still makes a claim, draft. *These are the rules of the repository.*
4. [How to read a provenance header](results/README.md#how-to-read-a-provenance-header). Each imported file says where it came from. Most do not name the GPT model. *Explanation.*
5. [What makes a principle a good one](method/criteria.md). Which wishes come from the person who directs the project, and which were suggested by an AI system. *Explanation; its examples are draft.*
6. [The history of the investigations](history/README.md). What was tried, in order, failures included. *Explanation; each entry has its own status.*
7. [One public game (S)](principles/s.md). A candidate that looked strong and that ZFC proves. Failures like this are a reason to read strength claims with care. *Draft.*
8. [How second readers report](reviews/README.md). The four verdicts, and why two readers from one vendor do not count as independent. [The index of reviews](reviews/INDEX.md) lists every reviewed claim with its verdicts. *The first page is part of the rules of the repository.*
9. [A report that found gaps](reviews/2026-12-31-claude-f-lower-two-copies-columns-summary.md). Two AI readers disagreed about one argument, and the lower verdict was kept. *Verdict: holds with repairs named. The argument stays draft.*
10. [A case where the sources disagree](principles/f.md#known-problems-refutations-retractions). The page for F lists corrections, and places where the project's own notes contradict each other. *F is open; each item has its own status.*
11. [How deep the literature search was](literature/finitary-audit.md). Why nothing here should be cited as proof that an idea is new. *Draft.*

**In short.** No person is recorded as having checked the proofs. The Lean results rest on reported builds until a build passes here, and on definitions that you should compare with the words. A claim checked by a second reader was read by an AI system, and its page links the report. A draft may be wrong.
