# Summary of two reports: UNF and proper classes of strong and of Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-unf-lower-strong-woodin-a.md), [report b](2026-12-31-claude-unf-lower-strong-woodin-b.md) and the argument they read, [UNF-squares.md](../results/unf/copying-jumps/UNF-squares.md) with the first two parts of [UNF-higher.md, section 6](../results/unf/copying-jumps/UNF-higher.md#6-a-separate-argument-with-choice), at commit d6163e714dbb. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: PA with UNF proves uniform Π⁰₂ reflection for ZFC with a proper class of strong cardinals and a proper class of Woodin cardinals. It proves the same for ZFC with infinitely many Woodin cardinals.
verdict: holds as written

The verdict takes one published theorem on trust: Jensen, Schimmerling, Schindler and Steel, *Stacking mice*, Theorem 0.1. Nobody here saw its printed text. The readers confirmed it only from the abstract, and report a also from a later paper that restates it. The verdict also uses the small embeddings of [UNF-embeddings.md](../results/unf/copying-jumps/UNF-embeddings.md), which have [their own two reports](2026-12-31-claude-unf-lower-small-embeddings-summary.md).

No error and no gap stands. Seven minor points stand. They ask for clearer wording, not for a changed argument.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence, whole claim |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 85 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 6 | about 75 percent |

Both readers went through the whole argument from four W cardinals to the two bounds. Here W(ρ) is the small-embedding property defined in section 1 of UNF-squares.md. The readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Two minor points are in both reports. They differ in confidence, mostly about the two inputs.

## Points that stand, all minor

Sections are those of UNF-squares.md. The number of each finding in its report is in brackets.

1. **The published theorem is cited without its hypotheses: sections 1 and 7** (a1, b5). Section 7 also uses a sharp, by reference to a page of the paper. The abstract promises only an inner model. Repair: print the hypotheses and the conclusion, with the exact sentence about the sharp. Someone with the paper at hand should compare them with the model of section 6.
2. **The lower bound η < crit(i): section 1** (a2, b1). The displayed definition in UNF-embeddings.md lacks this clause. But the text just below that definition states it, and section 7 there proves it. So only a pointer is missing. Both reports also give a short direct proof: put η in the range of i.
3. **Fact 1 is used in a wider form: section 3** (a3). Section 2 states it for a collapse whose lower cardinal is also the bound for dependent choice. Section 3 uses it for a cone in P(α,δ₀), where α > μ and dependent choice is known only below μ. The same proof works, since α is regular. Repair: state fact 1 in that form.
4. **Why W(δ) holds in V[G]: section 4** (b2). The map is taken in V[G]. Fact 3 of section 2 gives it, since P(μ,κ) has rank below δ. Repair: cite fact 3 there.
5. **The letter P: section 3** (b3, first half). In the projection lemma it names both a collapse and a cone in it. Repair: two letters.
6. **The first lift is a set in V[G]: section 5** (a4). The text says that the lift exists in V[G], and why it is well defined. It does not add that i, G₀ and G all lie in V[G], so that the lift on a set of names is a set there. Repair: one clause.
7. **Infinitely many Woodin cardinals: section 7** (b6). The bound needs neither the sharp nor the fifth cardinal. The text has the short proof, but spread over the first and third paragraphs. Repair: give it once, first.

## Points judged mistaken

- **In which universe is the lower cardinal regular?** (b3, second half). The lemma works in one universe, so "regular" means regular there. The paragraph that applies it says "In V[G₀] let P be the collapse P(α,δ₀), where α is now a regular cardinal". Nothing is missing.
- **No reason for the regularity of α in V[G₀][H₀]** (b4). Section 5 gives the reason earlier. The preimage condition forces that α is regular uncountable after both smaller collapses, because the original condition forces this of κ. The report is right that uncountable cofinality would be enough.

## What I checked again

I followed these steps by hand. Both reports call them delicate, or say that an error there would change the verdict.

- **The order of the choices: section 5.** First the condition, then i, then G₀, then H₀ below the preimage of the second condition, then the rest of G, then H. Nothing is used before it is chosen.
- **The quotient: section 3.** A chain of fewer than μ strings in V[G₀][H₀] already lies in V[G₀], since the cone adds no short sequences. The conditions that extend the union of the projected chain, or are incompatible with a member, are dense. So the union is in H₀. The other columns stay closed for the same reason.
- **One column as the tree.** The column must have a rank that contains all names for conditions of P(α,δ₀). Such a column exists below κ, because the source of i has height below κ. The functions on initial segments of μ are dense, and they are the same in V and in V[G₀].
- **The master condition: section 5.** H₀ has size at most μ in V[G]. Its image is directed. Its union has a domain of size below κ, by regularity of κ and the fixed well-order of κ × δ. It extends the second condition.
- **The two descents: section 5.** Cα threads the smaller sequence by coherence. It is a subset of α < κ, so the second collapse did not add it. Two generic copies of a thread agree, because the square of the quotient adds no ω-sequences and α keeps uncountable cofinality. It does no harm that V[G] collapses α to size μ.
- **The upper cardinal: section 4.** The same argument with one lift.
- **The model with Choice: section 6.** The enumerations put the four cardinals at ℵ₁ to ℵ₄. The listed ω-sequences give η^ℵ₀ ≤ ℵ₂ for every η < ℵ₃. Threads are unique, hence definable, hence in the model. Threading at κ⁺ refutes □ at κ.
- **Transfer: section 7.** For infinitely many Woodin cardinals the set model gives one Π⁰₂ sentence, which the earlier bound makes true. For the proper classes the translation goes axiom by axiom.

I ran no program. Neither did the readers: no step has a small finite case that would test it.

## Not checked by anyone here

- The printed text and the proof of Theorem 0.1 of *Stacking mice*, and Theorem 5.17 of Schimmerling's guide.
- A full formal account in PA of the translations. They were checked as a plan.
- The other statements of UNF-squares.md: threading at any finite run of successive cardinals (end of section 6), and the remarks that compare UNF with Replay Windows (section 7). They are not part of this claim.
- The rest of UNF-higher.md, and the other lower bounds for UNF.

## Status

The status of this claim goes from draft to **checked by a second reader**, assuming the published theorem named above. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- The argument uses UNF-higher.md, section 6, "Small forcing and W" and "One collapse". That file is a draft. Both readers read these two parts as parts of this argument. Its own claims have no report, so its header stays as it is, and the status line of UNF-squares.md says so.
- The argument rests on UNF-embeddings.md, which is checked by a second reader. If that status goes down, this one goes down too.
- The header of UNF-squares.md is changed. The status is repeated on the [principle page](../principles/unf.md), in the [list of principles](../principles/README.md), on the [definition page](../definitions/strong-and-woodin-classes.md), on the [topic page](../results/unf/README.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/huge-extendible-supercompact-strong-vopenka.md).
- The one-word entries for the whole file in `history/sources.tsv` and `site/data/source-map.json` stay "draft", because the file holds the other statements named above. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.
- The other lower bounds in the table of the principle page keep their status.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits UNF-squares.md can take the seven points from here.
