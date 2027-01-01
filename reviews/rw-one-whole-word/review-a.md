# Report: Replay Windows with one whole-word move (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md). The note was not yet committed when it was read. The branch stood at commit 5e7b98c9faaf, and the SHA-256 of the note began with 8c57c70aed04. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate run that took no part in the note and did not see the report of reader b
other vendor: no. Writer and reader are the same model, so they can share blind spots.
claim: Let T_1 be ACA_0 with boldface Sigma^1_1-determinacy for bit games. (1) ACA_0 proves that a coded omega-model of T_1 gives RW_1; ZFC with "every real has a sharp" proves RW_1; T_1 with Sigma^1_3-induction proves RW_1. (2) PA + RW_1 proves every Pi^0_2 theorem of T_1. (3) T_1 proves Pi^1_1 comprehension, countable levels L_delta[b] of ZFC above any countable ordinal, and that every real has a sharp. So PA + RW_1 proves Con(ZFC + "0^(#n) exists") for each standard n. (4) For every d the least N for k = 1 is 2 and for k = 2 is 4.
verdict: holds with repairs named

One repair concerns the order of two choices in the proof of Lemma B (finding 1). It costs one clause and changes no statement. The other findings are about wording and references. I found no error in a statement and no use of an axiom that the stated base theory lacks. The verdict assumes the outside results listed under "Not checked".

## What was read

- The note, every line, and its script.
- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 1 to 4, with sections 3.1 to 3.4 read again at d = 1, and the [definition page for the sharp of zero](../../definitions/zero-sharp.md).
- Sven Manthe, *Sharps in second-order arithmetic*, arXiv 2612.34547v1 (2026), pages 1 to 3 in part and pages 5 to 8.
- Stefan Geschke, *Analytic determinacy and sharps*, note of 31 October 2003, all 9 pages.

## Checked

**Section 2.** The payoff for A is Sigma^1_1 in the board and the start. "sigma wins for B" is Pi^1_1, and "sigma wins for A" is Pi^1_2. The normal form holds in ACA_0. The function c(t) never decreases, since a test that is settled by the first t bits stays settled. It is unbounded exactly when the Pi^0_2 condition holds.

**Theorem 1(a), base theory.** Success passes from length N to N+1, so the lost boards form a tree closed under truncation. Its leftmost path is arithmetical in k, so it is in C. At a Challenger move the sets E_N are nonempty and decreasing. The menu is finite, also when its size is nonstandard, and ACA_0 has the pigeonhole step and the path. The path is arithmetical in the history, so it is in C. Keeper's strategy is only asked to beat opponents in C, and every Challenger move is taken in C. The word z that Keeper needs is in C, because C is a model of the determinacy axiom with its own real quantifier. The induction formula speaks about indices of columns of C and is arithmetical in C. So ACA_0 suffices, for nonstandard k too. Nothing of T_1 is used outside C.

**Theorem 1(b) and (c).** In (b) the finite axiomatizability of T_1 makes the elementary submodel argument a single statement. In (c) the induction formula is: there is a history that is bad (arithmetical) and all its strategies win (a bounded number quantifier over Pi^1_2). This is Sigma^1_3 without any choice principle. The common cut for a nonstandard list of rows needs arithmetical induction only.

**Compatibility with V = L.** "There is a coded omega-model of T_1" is Sigma^1_1, because all quantifiers of T_1 are read inside C. It passes to L. RW_1 is arithmetical, so nothing is lost there.

**Theorem 2.** I worked through sections 3.1 to 3.4 of the source with three tracks x, y, z. The seed forces side A, since two consecutive nonempty intervals cannot both miss the even positions. The clock start forces side A as well, and then the cut is closed under exponentiation. A play on a table start has one word z. On side A the written z is the witness. On side B all internal z are tried from the same saved point. So (D) holds with quantifiers over S on both sides. The derivation of arithmetical comprehension from (D) uses only set induction and bounded comprehension in the cut, which the source supplies. A's bit h is written directly after B's announcing 1, so the order of moves is right. Then the normal form of section 2 is available, and (D) gives determinacy for all Sigma^1_1 payoffs. The order of these two steps is not circular. The number a lies in the cut because a < k.

**Theorem 3(a).** The payoff is arithmetical. The winning strategy's bit h is right in both cases. B sees h before B has to write the path, so a wrong h = 1 loses.

**Lemma A and the cone.** If no coded omega-model of ATR_0 through a were wrong about a well-order, the a-recursive well-orders would be Sigma^1_1 in a. So a pseudo-well-order e exists. A true well-order w in C cannot contain e, so w is a proper initial segment of e. The two Turing degree computations are right, and they give a full cone, as stated.

**Lemma B, retagging.** I rebuilt the negation step. Every child of a node keeps a smaller tag: a node with a tag below omega rho has the same tag on both sides, a new large tag lies in the block [omega rho, omega rho + omega) and falls with length, and the other large tags are copied or infinite. All new tags are below omega gamma'. I also tested the construction by program on 40,000 random quadruples with small ordinals, with all four cases occurring. It never failed.

**Lemma B, the rest.** The rank of phi_eta is at most omega kappa + omega, so retagging at rho* applies to it. Only the phi_eta are retagged, not chi, so the possibly complicated set X does not enter the definition in L_alpha[c]. The sequence of the phi_eta uses only c, kappa and the two numbers i_0 and m. The forcing relation on the set Q_{rho*} is a recursion on rank with quantifiers over that set, which Kripke-Platek set theory allows. The full forcing relation on Q_{beta+1} is used only in the outer theory, where transfinite arithmetical recursion is available.

**Section 5.3 and 5.4.** The two uses of the game, for (b) and then for (c), are in the right order. The bound zeta_1 exists by Pi^1_1 comprehension applied to one countable set of reals. Step (i) uses Sigma_1 collection in the admissible set P, with the canonical order to select g_n. Step (ii) is a recursion of length omega in P, and the satisfaction relation of L_delta[c] is an element of P. Step (iv) is the one place where the pair (b,c) matters. Lemma B at the c-admissible xi bounds the subsets of kappa, and then Collection in L_delta[c] bounds their levels in L[b]. All codes of axioms, also nonstandard ones, are covered, since one satisfaction relation is used.

**Section 6.** In step 2, a well-order of kappa of type alpha in L_delta[b] would be a subset of kappa after coding, since kappa can be taken as a cardinal of L_delta[b]. Lemma B puts it into L_alpha[c], which is impossible. So L_delta[c] is a model of ZFC in which every c-admissible ordinal above omega is a cardinal of L[b]. Geschke's proof of his Theorem 6 runs inside L[a], so it applies to this model. In step 3 the set on the right side is defined from the ordinals alpha_n and b alone, so all large good delta give the same real. Step 4 follows.

**Corollary 4.** The chain is: T_1 proves the consistency, the consistency is Pi^0_1, Theorem 2 moves it to PA + RW_1, and Goedel's second theorem gives the non-provability. The case n = 1 gives the sentence about 0^#, and the last sentence uses Theorem 1(b). No step is circular.

**No conflict with the literature.** Manthe's Theorem 5.2 says that determinacy of one particular lightface game does not give 0^# in second-order arithmetic. T_1 has boldface determinacy, and the note uses the game for b and again for c. Manthe's Proposition 4.2 has the same shape and also needs the boldface form. So there is no contradiction.

**Proposition 5.** At k = 2 and N = 4 the cuts are 3 and 4, and the only test is bit 4 of the first row. A finite game with the whole-word moves included decides it, for every d, also d = 0. For N = 3 there is no room for two cuts.

**Script.** I read it and ran it again (17 seconds). The output agrees with the note. I also wrote a separate minimax that keeps saved plays and resumptions explicitly. On the same sampled boards it finds the same losses: 226, 96, 22, 2 and 0 at N = 6, 7, 8, 9, 10. Each loss at N = 7, 8 or 9 is also a loss after truncation by one bit. So the remark that the least N for k = 3 is at least 10 is confirmed on this family.

**Citations.** The statements taken from Manthe (p. 1, p. 2, Definition 4.1, Proposition 4.2, Theorem 4.6) and from Geschke (Theorems 1 and 6, the tagged trees) are on the pages named, and they say what the note reports.

## Not checked

- Martin's theorem that sharps give analytic determinacy. It was taken on trust. It is used only in Theorem 1(b).
- The facts of Pi^1_1-CA_0 listed in section 5.1. I took them as standard from general knowledge and checked that each is used only in the listed form. I did not open a reference.
- The general theory of sharps inside a model of ZFC (the indiscernibles form a closed unbounded class, and the levels at them are elementary).
- The part of Geschke's Lemma 7 that he takes from Devlin's book.
- The sketch in section 7. The note marks it as open. I read it and saw no obstacle, but I did not verify it.

## Findings

1. Place: section 5.2, proof of Lemma B, "Generic trees" and "Reading off X".
   Problem: the filter is fixed first, so that it meets "the countably many dense sets needed below". The sentences used later, psi_{j,eta}, phi_eta and chi, contain the index i_0 and the number m. These depend on T, so they are not known when the filter is chosen. As written, the order of the choices is circular.
   Repair: for all pairs of numbers (i,m) form the sentences phi_eta^{i,m} and chi^{i,m}, with the fixed c, X and kappa. These are countably many, with countably many subsentences. Choose the filter generic for all of them. Then read off i_0 and m from T. Nothing else changes, because the definition of X in L_alpha[c] uses i_0 and m only as parameters.

2. Place: section 5.1, last standard fact ("mu is countable in L_{mu+3}[b]").
   Problem: the exact offset 3 is given without proof or reference. It depends on how ordered pairs and satisfaction are coded, also at successor mu.
   Repair: say only that mu is countable in L_{omega_1}[b]. The only use, (E2), needs no more.

3. Place: section 5.2, Lemma A, "The part of J built below p is recursive in x and is a copy of L_theta[b]".
   Problem: a hierarchy coded along e can name one set by many numbers. Then the quotient must also be recursive in x if R is to be a structure with true equality. The formulas psi_{j,eta} tolerate repeated names, but the definition of H_b says "isomorphic".
   Repair: require that J also lists one chosen name for each set, for example the least one. C satisfies arithmetical comprehension, so such a J is in C. Say also that R may have a recursive set of numbers as its domain.

4. Place: header, "Depends on", and section 6.
   Problem: the header says that only two outside theorems are used. Section 6, step 3, also uses the standard theory of sharps inside L_delta[c]: the indiscernible with index alpha is alpha, and the levels at indiscernibles are elementary in L[b]. The facts in section 5.1 have no reference either, as the note says itself.
   Repair: add the theory of sharps to the list, and add a textbook reference for each group of facts after opening it.

5. Place: "In short" and the end of section 1, "That hypothesis is compatible with V = L".
   Problem: this is meant conditionally. The argument shows that the hypothesis holds in L if it holds at all.
   Repair: write "compatible with V = L, if it is consistent with ZFC".

6. Place: section 5.4, after (ii), "L_xi[b] is defined inside L_xi[c] by one formula".
   Problem: this needs that L_nu[b] is an element of L_delta[c] for each nu < delta, and that xi and delta are closed enough. The note does not say why.
   Repair: one sentence. delta is closed under ordinal addition, since it is the least ordinal not countable in P, and xi inherits this by elementarity.

## What the result depends on

- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 3.1 to 3.4. The file is a draft, apart from two claims. These sections were read by two readers as part of the claim on the scheme of all RW_d ([summary](../2026-12-31-claude-rw-fixed-depths-projective-determinacy-summary.md)), which is checked by a second reader. I read them again at d = 1 and found them sufficient.
- No other result of this repository is used in a proof.
