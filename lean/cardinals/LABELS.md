> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/LABELS.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 2 links remapped, 2 private links removed, remarks on build runs and branches restated or cut, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# From a proposed record to a unique label

27 December 2026 · [ONE-PAIR.md](ONE-PAIR.md) §§2–4 and §8 · [Project criteria](../../method/criteria.md)

**What changed.** We can build the label table internally in any model of PA. We can also reduce the admission of an entire family of proposed records to checking their present data and local laws. The step from a proposed field assignment to an index is uniform even if the trial has nonstandard length. The [positive-record proof](RECORDS.md) now constructs the flags, proves admission from the unflagged field laws and connects a saved formula request to the qualified label and its later queries.

**Target.** The established reduction is $\mathrm{PA}\vdash F\to C$. The [paper argument](ONE-PAIR.md) aims for $\mathrm{PA}\vdash C\to R(\mathrm{ZF})$ and also gives a route to $R(Z)$, where $Z$ is Zermelo set theory without Choice. Here $R$ is the project's [uniform arithmetic reflection](CHOICE-FREE.md). The corresponding Lean goal for $Z$ still needs `Rise.Builds false`. The new results address part of that construction. They establish no new reflection sentence on their own.

## The finite problem is unchanged

For every $k$, is there a nonempty finite left distributive algebra $x*(y*z)=(x*y)*(x*z)$ with $e*x=x$ and $x*e=e$ as follows? Put $L_x(y)=x*y$. Require $x\le y$ iff $L_x^3(y)=e$ to define a total preorder. Write $\delta(x)$ for the level of $x$ and $x(i)$ for the induced action on levels. Mark $k$ distinct levels below the top.

* For each marked $a<b<c$, some row $x$ with $\delta(x)=a$ sends $a$ to $b$ and $b$ to $c$.
* For each marked $a<b<c<d$, some such row also sends **every** level $i<c$ below $d$. This row may depend on $d$.

In the [31-element example](TRIPLES.md) obtained by deleting label 1 from the classical residue table of size 32, mark $0,1,2,4$. Rows $17,13,3,2$ handle the four triples in lexicographic order. Row 17 handles the quadruple. No labels, proof codes, or interpretations of set theory are requested of this algebra. Everything below takes place in the proof.

## How to use the admission theorem

All names below are in `Cardinals.Triples.Code.Internal.LabelsPA`. A trial $w$ packages the table graph, its unit, the carrier, the fixed base endpoint, and room for further information. The row for time $x$ and label $a$ is $\langle x,a\rangle$. A label is $\langle\text{top},\text{data},\text{slots}\rangle$.

1. Choose a [filter](Cardinals/Triples/LabelPool.lean) $d$. Its arithmetic test can inspect $w$, the earlier part of the table, the current time and the proposed code. The same test must pass at all representatives of the time. Use `d.restricted.ordered.signed.checked` to include the local field tests below. Additional checks in $d$ act on this **same** table. Adding a check changes the recursion and may change earlier domains.
2. Define a [source](Cardinals/Triples/LabelSource.lean). It gives an arithmetic domain $O(x,h)$ for headers, a current pair $V(x,h)$ of top and data, and a new header $f h$ for each action. A header should remember the original parameters and columns, independently of the time of evaluation. Prove `Source.Laws`. The domain is closed under images and changing representatives, with legal times and tops. Peer times have the same view. A same-level image leaves the header unchanged. Fixing below the current time gives the unit image. The source action composes.
3. Verify `Source.Checks` in [LabelAdmission.lean](Cardinals/Triples/LabelAdmission.lean). Suppose a proposed code has view $V(x,h)$ and every reachable slot $(f,y)$ has view $V(y,fh)$. You may assume its array is safe and the strict future slots already realize the image headers in the enumerated domains. Prove the data bound and the chosen test. You have **no** current membership assumption.
4. Apply `Source.admit`. Every allowed header at every time now has an admitted index with those views. `Source.unique` makes the index unique and `Source.index_jump` identifies its slot at $(f,y)$ with the index for $(y,fh)$. `Source.index_def` also applies before admission, with zero as a fallback. Never use its fallback as evidence for membership.

### Why the two inductions work

[LabelStages.lean](Cardinals/Triples/LabelStages.lean) builds a unique finite table for any arithmetic local test with bounded possible rows at each stage, given any earlier table. Arithmetic definability is uniform in $w$. The stage of a row is the bit set of keys preceding its (time, top) key. Later times come first, then smaller tops at the same level. [Strict precedence](Cardinals/Triples/LabelOrder.lean) gives strict numerical inequality by proper inclusion. The bound on stage numbers is independent of the growing codes.

[LabelMaps.lean](Cardinals/Triples/LabelMaps.lean) computes the set of graphs on the carrier realized by allowed words. There is no bound on word length in the definition. There are internally finitely many possible graphs. Equal graphs give one key. Distinct graphs inducing tied level maps may still have distinct keys. A [slot](Cardinals/Triples/LabelSlots.lean) stores an answer only for a strict future target. Tied targets return the original label. The [array check](Cardinals/Triples/LabelGate.lean) enforces exact storage, composition and agreement with extension for actions fixing below the time.

The second induction runs **after** enumeration. First [extensionality](Cardinals/Triples/LabelTrace.lean) reduces equality of admitted labels to equality of present views at every slot. For two strict future values, another observation of either one is an observation of the original label by composition. Apply the induction hypothesis there, then [remove duplicates](Cardinals/Triples/LabelPack.lean) by literal equality of the stored graphs. This argument prevents circularity in the definition of the index.

Now work backwards in time, simultaneously for **all** allowed headers. The strict future values can be [packed](Cardinals/Triples/LabelPack.lean) from the arithmetic index function. The [assembly proof](Cardinals/Triples/LabelAssembly.lean) derives the array laws. In a composite with strict first step, both proposed answers are already admitted realizers of the same future header, so uniqueness applies. With tied first step, use the unchanged header at the peer time. Only the current field checks remain. No choice of a coherent family of future codes is an extra hypothesis.

### How to discharge the same-time clause

Here is a useful short argument for the future header implementation. Suppose an allowed word $f$ takes $x$ at most to $y$, where $y$ is visible and tied to $x$. Extensivity gives $x\le f(x)\le y$, so $x$ is visible. If a letter $z$ of the word began at or below $x$, then $x<z(x)$ by [Table.raise](Cardinals/Triples/Algebra.lean). But [letter_le](Cardinals/Triples/InternalWords.lean) gives $z(x)\le f(x)\le x$. Thus each letter begins strictly above $x$, and `act_fix` gives fixation below $x$. A header with the unit law and the fixation law therefore satisfies `Source.Laws.still`. This paragraph is a proof sketch for discharging that field. The current Lean source interface takes the field as an assumption.

## What the field tests buy

The code uses tags 0 and 1 for the two bits and tags 2 and 3 for the positive and negative readings. A table entry is $\langle i,r,s,u,v\rangle$ for sign $i$, the last two coordinates of the column and the two input labels. The time is the first coordinate. Tag 4 gives the left boundary $p_c$. Tag 5 gives $A^c_0$ for a positive cell and the number for a bottom label. Tags 6 and above are available for the remaining coordinates. The top is stored separately. The full positive format still needs to be enforced.

| Result | Checked content |
|---|---|
| [Filter.bit and Filter.rollback](Cardinals/Triples/LabelFields.lean) | Each bit is a rank-zero test. An action fixing below a cutoff above the input's top, with the cutoff at most the current time and above the base, moves that input below its extension in the all-slot order. |
| [Better.field](Cardinals/Triples/LabelMetadata.lean) | Compared labels have the same singleton metadata. Projection checks uniqueness at the requested tag. Applying the ordinary mapping lookup to the entire data set would be wrong when several readings share a tag. |
| [Filter.reading](Cardinals/Triples/LabelTests.lean) | Both signs are rank-two tests on triples. If either input is outside the lower range, the positive sign is false and the negative sign is true. [Boundary and top covariance](Cardinals/Triples/LabelAnswers.lean) preserve this case without consulting a later enumeration stage. |
| [Filter.increasing](Cardinals/Triples/LabelMonotone.lean) | Each sign is increasing in the pair of arguments for the all-slot comparison. The proof finds replacement arguments in the earlier table via the strict inequality of their tops. The pair comparison is arithmetic and transitive, and rollback applies componentwise. |
| [Filter.old_range](Cardinals/Triples/LabelRollback.lean) | For a positive label, fixation below $A^c_0$ suffices to roll a reading back from the moved label to its extension on a pair below the **old** boundary. Strict later times can use the whole domain at that time. |

The two kinds of rollback have different hypotheses. The first compares the two versions of an **input** at all future slots. The second compares readings of the **record** on a specified old pair. The latter cannot simply be asserted for every new input below the moved cell.

### The exact bottom domain

The project defines $n$ to be present at $x$ if a chain of length $n$ from the truncated base ends with last coordinate below $x$. See [Present](Cardinals/Triples/InternalChains.lean). For the [bound](Cardinals/Triples/LabelPresent.lean), assign each point the bit set of all its strict predecessors in the carrier. This increases strictly with the level, by proper inclusion. Split off the last edge of a support chain and induct in PA. Its length is at most the predecessor code at $x$, hence at most the carrier code. This bound suffices for [the numeral payload](Cardinals/Triples/LabelNumbers.lean).

[Ground.admit](Cardinals/Triples/LabelGround.lean) applies the source theorem for constant observations at the base. Availability can be any arithmetic upward-closed predicate of time. [Ground.exact_domain](Cardinals/Triples/LabelExample.lean) specializes to actual presence. For every carrier time $x$ and internal $n$,

$$
  \mathrm{Present}(x,n)\iff \exists! a\;\mathrm{CodeAt}(x,n,a).
$$

Here $a$ is valid, has literal top equal to the base, and decodes as $n$. The bottom rule checks presence and requires the same view at every visible slot. Its only fields are the second bit, the boundary and the numeral. Each allowed push preserves the decoded number. [Ground.qualified and Ground.answers](Cardinals/Triples/LabelLow.lean) give the low qualification and both signed answers. Rejection of the first bit holds because the bit is absent at **every** allowed image. Every valid label has top at or above the base, so the bottom answers as first argument are always false and true. The positive-cell filter above this base condition remains arbitrary. This last point matters because strengthening the positive-cell checks later should not require a new proof for the bottom. It does not assert that a code computed under one filter is the same code under another.

For this specialization fix the trial, the base column and its height. Use `Ground.policy t H B d` as the extra filter before applying the four field tests. The induction and the number bounds hold in every PA model. The [syntax compiler](SYNTAX.md) works uniformly given primitive trial fields. [Assignments on labels](TUPLES.md) implements the binder guard and raw predecessor relation on one screened enumeration.

## Verification

The source reports one build run on the proof revision. It passed with warnings treated as errors. The kernel replayed all 23 new modules. The focused audit covered 1,670 project declarations reachable from their imports. The full build, examples and separate project audit passed. That audit covered 8,078 project declarations and allowed only `propext`, `Classical.choice` and `Quot.sound`. These counts include earlier work. The audit covers the formal statements with their hypotheses.

From this directory run `bash check.sh` followed by `bash check-labels.sh --replay`. See [LabelsAudit.lean](LabelsAudit.lean) for the declarations printed separately.

## What is still open

1. [Cell.policy](Cardinals/Triples/TupleEligible.lean) now enforces the two row checks and a prefix format for eligibility. Show that the source uses consistent representatives under tied actions and that its data has the intended fields. Extra filters are available to rule out stray entries.
2. Construct the unflagged observation data for §4, verify the [field laws](Cardinals/Triples/RecordData.lean) and prove the [saved-past equations](Cardinals/Triples/RecordRequest.lean). The construction of the two bits, both admission filters and the installation bound now follow from those hypotheses.
3. The [sign calculations](SIGN-BOUNDS.md) now prove both exclusions on checked internal computations, including their use in installation. The [evaluation matrix](MATRIX.md) computes these tests on internal instruction lists. The [syntax compiler](SYNTAX.md) produces those lists for binary relation codes. Complete the translation of the auxiliary syntax, including the full ternary reading. Connect them to the simultaneous rows, names, equality and arithmetic readback in [§8](ONE-PAIR.md#8-formalization-handoff). This is still needed even to obtain the $Z$ target. The relativized comparison for Replacement is a further obligation for ZF.

**Decision.** Continue with F. The full interval condition keeps both copies of an earlier chain visible. Testing only marked positions loses control on intermediate images. Left distributivity transports a fixer past a word, which is what turns the local input check into the all-slot comparison. The closest construction is [Hu §6.1](https://hexagonmath.org/pdf/2612.03816v1) as adapted by the [two-copy draft](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md) and the one-pair argument. This is a formalization step on that route. Neither unprovability in ZFC nor strict separation from LT follows. The [upper proof and comparison with LT](TRIPLES.md) are unchanged.
