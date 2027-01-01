# Report: Full-domain triples from an almost 2-huge cardinal, and from the rank condition B

Written by Claude (claude-fable-5-2) on 2026-12-31 from `results/f/exact-structural-reflection/F-almost-2-huge-upper.md` at commit 281dfd22b6dc. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated by the source)
reader: Claude (claude-fable-5-2)
other vendor: yes
claim: ZFC with one almost 2-huge cardinal proves the finite principle F (the note's Proposed theorem (1)). ZFC with the rank condition B proves F (the note's §7.1), and the almost 2-huge theory proves that B holds in a rank (the note's (16)).
verdict: holds as written

Reviewer: Claude (claude-fable-5-2), an AI system. Not peer review by a person.

This reader changed no status line. The verdict covers the three statements named in the line "claim", and rests on a tree construction whose write-up is a draft (see the last section).

## The claim as I understood it

**F.** For every number $k$ there is a finite set with an element $e$ and an operation $*$ such that $e*x=x$, $x*e=e$ and $x*(y*z)=(x*y)*(x*z)$ (left distributivity). The relation "$x\le y$ if and only if $x*(x*(x*y))=e$" must be a ranking that allows ties. Its classes are the levels, and $k$ levels below the level of $e$ are marked. Rule 1: for all marked $a<b<c$ some $x$ has the levels of $x$, $x*x$, $x*(x*x)$ equal to $a,b,c$. Rule 2: for all marked $a<b<c<d$ some such $x$ also has the level of $x*y$ below $d$ for every $y$ whose level is below $c$. This agrees with [the principle page](../principles/f.md).

**Almost 2-huge.** An elementary embedding $j$ (a map that preserves the truth of every formula) from the universe $V$ into a transitive class $M$, with critical point $\kappa$ (the first ordinal moved), $\lambda=j(\kappa)$, $\nu=j(\lambda)$, such that $M$ contains every sequence of its elements of length below $\nu$. The note turns this into one first-order axiom in its §6.1: a coherent family of ultrafilters on the power sets of the ordinals $\rho$ with $\kappa\le\rho<\nu$.

**E and B.** $V_\alpha$ is the set of all sets of rank below $\alpha$. An inaccessible cardinal is an uncountable regular strong limit cardinal. $E(a,b,c)$ says: there is one function $h$ on $V_b$ such that for unboundedly many inaccessible $\alpha'<c$ there is an elementary map from $V_{\alpha'}$ to some $V_{\beta'}$, with $\beta'$ inaccessible, critical point $a$, sending $a$ to $b$ and $b$ to $c$, and equal to $h$ on $V_b$. $E(a,b,c;d)$ adds $\beta'<d$. B says: there are inaccessible $\kappa<\lambda<\alpha<\nu<\beta$ and an elementary $u:V_\alpha\to V_\beta$ with critical point $\kappa$, $u(\kappa)=\lambda$, $u(\lambda)=\nu$, the values $u(\xi)$ for $\xi<\lambda$ bounded below $\alpha$, and $V_\beta$ satisfying $E(\kappa,\lambda,\nu)$.

**Shape of the proof.** (A) For every $n$ there are $n$ inaccessible marks such that each triple $a<b<c$ of marks has $E(a,b,c;d)$, with $d$ the next mark, or one further inaccessible bound after the last mark (§2 from the embedding, §7.1 from B). (B) A family $\mathcal L_s$ of tree-shaped labels for each ordinal width $s$, with a left distributive product, restriction maps to smaller widths, and finite generation (§3, imported). (C) From $E(a,b,c;d)$, for unboundedly many $r<c$, a label $x_r$ of width below $d$ that moves $a$ to $b$ to $c$, agrees with one of the maps on every input below $r$, and restricts at width $c$ to one fixed tree $B_{abc}$ (§4). (D) Because the restriction at $c$ is fixed in advance, the finitely many levels below $c$ of the final algebra are known before the row for a triple ending at $c$ is chosen. The row is then taken with $r$ above all of them (§5).

## Checked

I went through every step of §§1 to 7 of [the note](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md), and of §U1 and the paragraph "Bounding complete trees" of §U2 in [the upper audit](../results/f/full-domain-triples/reports/F-upper-bound-audit.md). I recomputed each step on paper. No step failed.

- **§2.1.** Both absoluteness remarks. A witness set with all heights below an inaccessible $d>c$ has at most $c$ members of rank below $d$, so it lies in $V_d$. Elementarity between two ranks, inaccessibility and unboundedness below $c$ are decided inside any inaccessible rank that holds the set.
- **§2.2.** Measurability of $\lambda$ in $V$ and of $\nu$ in $M$, inaccessibility of $\nu$ in $V$, and $V_\nu\subseteq M$ follow from closure below $\nu$ as written. Item 1: each $j\restriction V_\alpha$ with $\alpha<\nu$ has fewer than $\nu$ pairs, so it is in $M$, and the common restriction is $j\restriction V_\lambda$. Item 2: the statement about all inaccessible $\gamma$ between $\kappa$ and $\lambda$ is true in $V$ with $j\restriction V_\gamma$, and $j$ turns it into (4) for every inaccessible $\rho$ between $\lambda$ and $\nu$, with target height below $j(\nu)$.
- **§2.3.** The table is complete: a new triple ends in $\nu$ and its first two marks are $(\kappa,\lambda)$, $(p,q)$, $(p,\lambda)$ or $(p,\kappa)$ with $p,q<\kappa$. In the last case the map $k$ of (4) is applied to the statement $E(p,\kappa,\lambda)$ inside $V_\rho$, not to single maps. Its image is $E(p,\kappa,\nu)$ inside $V_\sigma$, with source heights unbounded in $k(\lambda)=\nu$ and the same $h$. All targets stay below $\sigma<j(\nu)$. The induction is on $n$ for one fixed formula, so it is an argument in ZFC.
- **§4.** I rechecked every test for the root with mask $u''r$ and child rule $y\mapsto u(y)$, at each prefix width $t$: the three visible equations at inputs $u(i)$ and at the saturated input, the identity child, products, the count $q_t<t$, the crossing orbit $a,b,c$ then the marker (this uses $r<c$), the case $a<t\le b$ where the prefix is the plain cut, and the identity (8) including $v=a$ and widths $v$ that fall in a gap of the range of $u$. The restriction at width $c$ has mask $h''b$ and children $h(y)$ for $y\in\mathcal L_b\subseteq V_b$, so it depends on $h$ only.
- **§5.** The list that generates $H_c$ is fixed before the rows for triples ending at $c$ are chosen, and (9) holds because restriction is a homomorphism. First moves are clipped by restriction, so $D_c$ is the set of all levels below $c$ of the final algebra. Inequality (10) then gives rule 2 with the next mark as bound. The identification of the ranking with the order of first moves follows from (5), monotone actions, and the fact that only $e$ has first move equal to the marker.
- **§6.1.** The direct limit is well founded and set-like, the seed at stage $\rho$ is $j''\rho$, the two conditions give $j(\kappa)=\lambda$ and $j(\lambda)=\nu$, and sequences shorter than $\nu$ of elements of $M$ are in $M$. The converse direction is also correct.
- **§7.1.** The restriction $u\restriction V_\gamma$ lies in $V_\alpha$ by the bound on $u''\lambda$. The map taken with $\rho=\alpha$ is legitimate because $\lambda<\alpha<\nu$. The four cases go through as in §2.3, and all final heights are below $\alpha$.
- **§6.2, §7.2, §7.3, §7.4.** Read in full, no failing step. The continuity (15) is proved for the direct limit embedding, and the bound $\tau$ is taken for a set chosen inside $M$.
- **The imports of §3.** In U1 I rechecked that the recursion is well founded (first on width, then on the rank of the tree), that restrictions compose, that an old tree is legal at every larger width, that restriction and padding preserve products, that the cuts exist, equations (5), and the finiteness argument. In U2 I rechecked that every label at an inaccessible width already occurs at a smaller width and lies in the rank of that height.

**One remark, not a finding.** §7.2 shows that $M$ satisfies B. B is a sentence without parameters, so $V$ satisfies it too. Hence the almost 2-huge theory proves B itself, not only B in a rank, and §7.1 is a second proof of (1).

## Verified independently

Three small scripts of my own, each running for under two seconds. They are not in the repository.

1. **The tree hierarchy at widths 0 to 5, built from the definition in U1 by exhaustive search** over all well-founded candidate trees. It finds 1, 2, 4, 8, 16, 32 labels. From width four on, a mask no longer determines a label: two masks carry two labels each at width four, as the audit's appendix says. On all labels, pairs and triples I tested: the two laws for $e$, left distributivity, both equations (5), that restriction composes, is onto, preserves products, clips values and first moves and cuts the mask, that every label of a smaller width is legal at the larger width and restricts back to itself, that padding preserves products and ordinary values, and that each length has exactly one cut. The claim of §5 about the ranking held on all 4991 subalgebras generated by up to three labels whose third iterate from the first move is the marker. On the whole width-five algebra it fails for 16 pairs, because one label lacks that property. So the hypothesis is needed and the note uses it.
2. **A miniature of §5 at width five.** With marks 0, 1, 2, 4, the cuts at the marks and one saturating row per triple, all three possible choices give a table that passes both rules of F for $k=4$, tested from the finite statement itself. The levels are the first moves, and the note's shortcut for rule 2 agrees with the direct test.
3. **The example of §1.** In the Laver table of size 32 with label 1 deleted, the third-power relation is a ranking with ties whose levels are the 2-adic valuations, the triples of the marks 0, 1, 2, 4 are witnessed by 17, 13, 3, 2, and row 17 passes rule 2.

These tests say nothing about limit widths, infinite masks or embeddings.

Cited theorems: the two main claims use no published theorem as a black box. The definition of almost 2-huge matches the standard one (Kanamori, *The Higher Infinite*, section 24), which I took from memory. I made no web lookup.

## Not checked

- §U3, §U4, the comparison with the Laver period principle and the appendix script of the upper audit. The note does not use them. I did not run any script from the repository.
- [The note on simultaneous filtering](../results/delayed-deletion/upper-bound-attempts/DD-generated-filters.md): I read §§1 to 3 and compared them with U1. §§4 to 7 are not used here and were only skimmed.
- The definitions $H(1)$ and $H(2)$ of Hu's preprint, used in §6.2 and §7.3, were taken as the audit restates them. The linked pages of Tsaprounis and of Cox and Zeman were not opened.
- The transfinite part of the tree hierarchy was checked by reading only.
- I skimmed the earlier joint review in `results/f/exact-structural-reflection/` after I had my verdict. I did not read any other report on this result.

## Findings

No error (a false step) and no gap (an unjustified step). Three minor points.

1. Place: §3, conclusion 1, against its uses in §4 (the case $a<t\le b$, and (8) at $v=a$) and in §5 (the proof of (9) for a row padded to the final width).
   Problem: minor. These steps use that a padded label restricts to itself at every width from its own width up, and to its old restrictions below. The list of imports does not state this. It is proved in U1, paragraph "Restriction, padding and cuts".
   Repair: add the sentence to conclusion 1.
2. Place: §2.2, first paragraph ("an almost 2-huge ultrapower", "the definable ultrapower").
   Problem: minor. The embedding of §6.1 is a direct limit of ultrapowers along a tower, not one ultrapower. §2 uses only (3), so nothing depends on the word. The note also does not say that elementarity of the limit map is used for finitely many fixed formulas, as the audit says for its ultrapower.
   Repair: say "the direct limit embedding of §6.1" and name the formulas ($W^+$ and the tree recursion).
3. Place: §2.3, "Old triples retain their old witnesses".
   Problem: minor. §2.1 states absoluteness between an inaccessible rank and the universe. Here it is needed between $V$ and $M$. It holds because the witness sets lie in $V_\nu$, which $M$ computes correctly, and $\nu$ is inaccessible in $M$.
   Repair: one sentence.

## Confidence

About 85% that the argument for the three statements is correct as it stands. The remaining doubt is mostly in the tree hierarchy at arbitrary ordinal widths, which is new and was checked by reading and at finite widths only. A smaller part is the chance that I overlooked a slip in §2.3, §4 or §5. What would change this: a formal check of U1 at all ordinal widths; a failure of padding or of the composition of restrictions at a limit width; an error found by another reader in the four cases of §2.3 or in (8).

## What the result depends on

- [Upper audit](../results/f/full-domain-triples/reports/F-upper-bound-audit.md), §U1 and the paragraph "Bounding complete trees" of §U2: draft. Its own verdict is by its writer's side and does not count as a reading here. I read these parts for this report.
- [Simultaneous filtering](../results/delayed-deletion/upper-bound-attempts/DD-generated-filters.md), §§1 to 3, the source of the hierarchy: draft.
- Not used: the quadruple principle Q, the 2-huge argument of the audit, the Lean files, and every lower-bound draft.

If the status is raised on this report, the line should say that it rests on the tree construction of the audit, which is a draft.
