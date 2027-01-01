# Summary of two reports: Blocks of copying jumps, upper bounds

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-bj-upper-vopenka-a.md), [report b](2026-12-31-claude-bj-upper-vopenka-b.md) and the argument they read, [Block-jumps.md](../results/supercompact/exact-and-cover/Block-jumps.md), sections 1 and 2, at commit c18ea3377fb6. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: ZFC with "for every n ≥ 1 some cardinal satisfies H_n" proves BJ, the question called Blocks. H_1 is supercompactness, and H_(n+1) is the iterated form defined in section 2. ZFC with one Vopěnka cardinal also proves BJ.
verdict: holds as written

The second bound takes one published theorem on trust: Hamkins, arXiv 1606.03778, Theorem 8. Both bounds use standard facts about ultrapowers by normal fine ultrafilters. No error and no gap stands. Seven minor points stand. They ask for added sentences, not for a changed argument.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |

Both readers went through all of section 2 and the rule in section 1. They are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

Report a names an earlier commit than report b. The source file is the same at both.

## Where the reports differ

They contradict each other on no step. Three minor points are in both reports. Report a alone has points 2 and 3 below. Report b alone has points 4 and 5.

## Points that stand, all minor

All are in section 2. The number of each finding in its report is in brackets.

1. **A variable number of blocks: "The induction can be expressed in ZFC"** (a1, b2). The number h is a variable inside the theory. An argument for each fixed number of jumps would give only a scheme. The source says that one induction works, but does not state it. Repair: prove by induction on k the single sentence "every legal position with k jumps left extends to a finite system". For the step, take one ultrapower and use the sentence for k inside it, by elementarity. The finite system found there is hereditarily finite, so it is also in the original universe.
2. **"Take t least among the domain endpoints of such copiers"** (a2). The chosen forest gives each label one left parent. So a copier could have few children there and still have infinitely many products. The third bullet needs finite branching in every forest. Repair: take t least among the copiers with infinitely many distinct genuine products.
3. **The starting list: "with at least h larger supercompacts"** (a3). It is not said why a cardinal with H_(h+1) is supercompact. The ultrafilters in H_(n+1) exist for arbitrarily large λ, and they project to smaller λ. Repair: one sentence.
4. **"Follow the left spine to the first high copier p"** (b1). The direction is not given. The next claim, that the domain of p\*g is below t, needs the high copier nearest to the output. Repair: say "nearest the root".
5. **"This gives all the equations in §1"** (b3). Two conditions of section 1 are not equations. A label g is fixed by f when B_g < c_f, because c_f is inaccessible and so the graph of g lies below it. The condition f(c_f) > A_f passes to f\*g by applying f to g(c_g) > A_g. Repair: say both.
6. **The factor map in "A familiar ceiling"** (a4, b4). The height of the source rank and the class of representing functions are left vague. Both readers give the same direct proof, and it is correct. The function x ↦ order type of x ∩ η represents η. At the seed e''λ its image under e has the value η. So η is in j_U(D) exactly when η is in e(D). No factor map is needed.
7. **From V_δ to the universe, end of section 2** (a5, b5). The hypothesis is obtained inside V_δ. BJ is arithmetical, so its truth there is its truth. Repair: one sentence.

## Points judged mistaken

None. Each of the ten findings is accurate. None is more than a missing explanation.

## What I checked again

I went through section 2 by hand.

- **Order of the points.** The endpoint η lies below j(κ). So the first jump of a block sends every list entry above its own domain endpoint. Every later jump of the block starts above that endpoint and fixes it. The next block therefore starts below the whole current list, as the rule asks.
- **The count of indices.** Block k uses a cardinal with H_(h+2−k), and the last block uses H_2. So H_(h+1) is enough for h blocks.
- **Earlier graphs.** Each new domain lies above all earlier image endpoints. The new target agrees with the old universe on the ranks that hold those graphs.
- **Products.** The data rule, the square, injectivity, the fixing rule, left distributivity, and the legality of every product in that law.
- **Finiteness.** A genuine new product has A_f < B_(f\*g) < B_f. I checked each use of distributivity in the slide, with the choices of t and p from points 2 and 4.
- **The Vopěnka step.** The embedding preserves the predicate D_n computed in V_δ. So the chosen η, which lies in D_n and below e(κ), is in the image of D_n ∩ κ.
- **The example for h = 1**, by hand. It agrees with the scripts that each reader wrote.

## Not checked by anyone here

- The proof of Hamkins, Theorem 8. Both readers looked up the statement. I did not look it up again.
- Standard facts about ultrapowers, used from general knowledge.
- Section 3: the variant Cuts, its upper bound, and the proposed link to a lower bound.
- The comparison with the paper of Lubarsky and Perlmutter. The proof does not use it.

## Status

The status of these two upper bounds goes from draft to **checked by a second reader**. The bound from a Vopěnka cardinal assumes the published theorem of Hamkins. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The argument uses no other result of this repository as a premise.

- The header of Block-jumps.md now names these bounds with their own status. The rest of the file stays draft.
- The same status is repeated on the [principle page](../principles/bj.md), in the [list of principles](../principles/README.md), on the [topic page](../results/supercompact/README.md), on the [page about Vopěnka cardinals](../definitions/vopenka.md), and in a dated note in the [history entry](../history/lines/rw-unf.md#cardinalsrank-exact-cover).
- The one-word entries for the whole file in `history/sources.tsv` and `site/data/source-map.json` stay "draft", because the file holds other claims too.
- The upper bounds for Cuts stay draft. Whether one supercompact cardinal is enough stays open, and no lower bound is known.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job of the writer's side that edits Block-jumps.md can take the seven points from here.
