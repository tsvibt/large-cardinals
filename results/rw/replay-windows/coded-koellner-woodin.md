# A coded model with a Woodin cardinal, for every axiom code at once

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from [replay-windows.md](replay-windows.md) (section 4), [numerical-finitization.md](numerical-finitization.md) (section 5), the [review summary](../../../reviews/2026-12-31-claude-rw-lower-one-woodin-summary.md), the [Lean guide](../../../lean/replay-windows/ONE-WOODIN.md), and the two outside texts listed in section 9. Revised the same day by the same model, in a separate job, after two reports; section 10 lists the changes. Not peer reviewed.

Status: **checked by a second reader** for Theorem 1, Corollaries 2 and 3, and the comparison with Lean in section 7, all assuming the published Theorem 6.10 of Koellner and Woodin. The reader of the present text is Claude (claude-opus-5-6), in a separate job. This is the same model as the writer and as the two readers of the first text, so the readers are not independent, and nobody from the other vendor has read the note. Nothing here is Lean-checked.

Report: [reviews/rw-coded-woodin/review-c.md](../../../reviews/rw-coded-woodin/review-c.md), on the present text. The [summary](../../../reviews/rw-coded-woodin/summary.md) covers all three reports.

Depends on: Theorem 6.10 of Koellner and Woodin, used through its statement only (published; its proof was read here but not refereed). Corollaries 2 and 3 also use the transfer from T to Peano arithmetic, equation (3) in [replay-windows.md, section 4](replay-windows.md#4-consequences-over-pa), with its proof in sections 1 and 3 there. That equation is checked by a second reader ([summary of two reports](../../../reviews/2026-12-31-claude-rw-fixed-depths-projective-determinacy-summary.md)). The passage "The Woodin lower bound" in the same section is a draft. It is not used here: this note replaces it.

**In short.** The lower bound for RW needs one sentence, called (KW) below. It says that some set codes a countable structure in which *every* axiom of ZFC + "there is a Woodin cardinal" is true, including axioms whose codes are nonstandard. This note derives (KW) in second-order arithmetic with determinacy for definable games. The idea is to split the axioms into two kinds.

- The schemes of Separation and Collection have infinitely many instances. They hold in $L_\gamma[x_0]$ for all codes at once when $\gamma$ is a regular uncountable cardinal of some larger $L[s]$.
- Power Set and "the games that Theorem 6.10 needs are determined" are two single sentences. They are true in $L_{\omega_1}[x_0]$. One use of Solovay's game on countable ordinals moves their conjunction down to that same $\gamma$.

Theorem 6.10 is then one finite derivation from axioms true in the model. Its proof need not be uniform in anything. Sharps of reals are not used.

## 1. Statement

**The theory T.** T is two-sorted: numbers and sets of numbers. Its axioms are basic arithmetic, and for every formula, with number and set parameters, comprehension, induction and **determinacy of the bit game** it defines. In a bit game player I writes $a(0)$, II writes $b(0)$, I writes $a(1)$, and so on, each a bit. I sees the earlier bits only. II also sees I's current bit. A strategy is a set coding a function from finite positions to bits. It *wins* if it beats every set that the opponent can write. The axiom for a payoff $\varphi(a,b)$ says that I or II has a winning strategy. Both cannot have one, since the two strategies could be played against each other. T has no choice axiom.

"Number" means an element of the number sort, and "every code" means every number that is a code. A *countable structure* is a set coding a domain of numbers and a binary relation on it. A *full satisfaction relation* for it is a set of pairs (formula code, finite assignment) that obeys Tarski's clauses at every code.

Let $w$ be a fixed first-order formalization, by extenders, of "there is a Woodin cardinal" in the usual sense ([definition](../../../definitions/woodin.md); Koellner and Woodin, [Definition 1.1, p. 8](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=8)). In detail, $w$ says: there is a strongly inaccessible $\Delta$ such that for every $A\subseteq V_\Delta$ there is a $\kappa<\Delta$ such that for every $\eta$ with $\kappa<\eta<\Delta$ there is an extender $E$ with critical point $\kappa$ and a well-founded ultrapower $j_E:V\to\mathrm{Ult}(V,E)$ with $j_E(\kappa)>\eta$, $V_\eta\subseteq\mathrm{Ult}(V,E)$ and $j_E(A\cap V_\kappa)\cap V_\eta=A\cap V_\eta$. That the ultrapower is well-founded says that $E$ is countably complete. The other clauses speak only about $j_E(V_\kappa)$, which is built from the functions $[\kappa]^n\to V_\kappa$. These form a set, so $w$ is one first-order sentence.

Let $W$ be ZFC $+\,w$. Here ZFC has the single axioms Extensionality, Foundation, Pairing, Union, Infinity, Power Set and Choice, and the two schemes Separation and Collection. An axiom of a scheme is the universal closure of an instance. A reader who prefers Replacement as a scheme loses nothing, by 2.8 below.

> **(KW)** There are a countable structure $N$ and a full satisfaction relation for $N$ such that, for every number $c$ that codes an axiom of $W$, $N$ satisfies $c$.

**Theorem 1.** T proves (KW). The structure $N$ can be taken well-founded, with its natural numbers isomorphic to the number sort.

**Corollary 2.** There is a standard $d_0$ with $\mathrm{PA}+RW_{d_0}\vdash\mathrm{Con}(W)$. Also $\mathrm{PA}+RW\vdash\mathrm{Con}(W)$.

**Corollary 3.** The same holds with $\mathrm{Con}(W)$ replaced by the single sentence "every $\Pi^0_2$ sentence provable in $W$ is true".

All arguments in sections 2 to 5 are carried out inside T. When something is claimed only for each standard formula separately, this is said.

## 2. Tools in T

**2.1 Satisfaction exists.** Every countable structure has exactly one full satisfaction relation. *Proof.* By induction on $n$ there is a satisfaction relation for the formulas of complexity at most $n$, and it is unique. This is induction for a formula with a set quantifier, and T has it. Comprehension joins these relations. ∎

**2.2 Soundness.** If every axiom code of a theory $U$ is true in $N$, then no number codes a derivation of a contradiction from $U$. More generally every theorem of $U$ is true in $N$. *Proof.* By induction on the line number, each line of a coded derivation is true under every assignment. Given the satisfaction relation this is an arithmetical induction, and it covers derivations of nonstandard length. ∎

**2.3 Countable choice for formulas.** If $\forall n\,\exists X\,\varphi(n,X)$, then some set $Z$ has $\varphi(n,Z_n)$ for all $n$, where $Z_n=\{m:\langle n,m\rangle\in Z\}$. *Proof.* This is the game of [section 3.6](replay-windows.md#36-comprehension-and-choice-from-the-same-games). II announces $n$ by writing $0^n1$. I wins if II never writes a 1, or if the bits I writes after the announcement form an $X$ with $\varphi(n,X)$. A strategy for II loses: let I write zeros until II announces $n$ (if that never happens, II has lost), and then write a correct $X$. II's announcement came before these bits, so it stands. So I has a winning strategy. Run it against each $0^n1000\ldots$ and collect the answers by comprehension. ∎

**2.4 Integer games.** Games in which I and II alternately play numbers, with a formula payoff, are determined. *Proof.* Play a bit game in phases, which belong to I and II in turn. The owner of a phase writes $n$ zeros and then a 1, to play $n$. The other player's bits in that phase are ignored. The next phase starts with the next round. So if I ends a phase in some round, the bit that II still writes in this round is ignored too. A phase that never ends is lost by its owner. If all phases end, the integer payoff decides. Let a winning bit strategy be given, say for I. Play the integer game by feeding it the opponent's numbers as $0^n1$, with zeros as ignored bits. In each phase of its own the strategy must write a 1 at some point, since otherwise it loses this play. So it always returns a number, and the strategy so decoded exists by comprehension. Every integer play against it comes from a bit play in which all phases end. So it wins. The case of II is the same. ∎

**2.5 Countable ordinals.** $\mathrm{WO}$ is the class of sets coding well-orderings of sets of numbers, and $|c|$ is the order type of $c\in\mathrm{WO}$. A *countable ordinal* is such a type, and "$\omega_1$" stands for the class of all of them. By 2.3 the supremum of countably many countable ordinals is a countable ordinal.

*Bounding.* Let $B\subseteq\mathrm{WO}$ be $\Sigma^1_1$ in the parameter $p$. Then some $e'\in\mathrm{WO}$ recursive in $p$ has $|c|<|e'|$ for all $c\in B$. *Proof.* Otherwise an index $e$ of a $p$-recursive linear order gives a well-ordering exactly when that order embeds into some $c\in B$. This would make the set of indices of $p$-recursive well-orderings $\Sigma^1_1(p)$. But it is a complete $\Pi^1_1(p)$ set. ∎

*Closure points.* Let $F$ be a monotone function from countable ordinals to countable ordinals, defined by a formula. Above every $\eta_0$ there is a countable limit ordinal $\gamma$ with $F(\eta)<\gamma$ for all $\eta<\gamma$. *Proof.* Put $\eta_{k+1}=\max(\eta_k+1,F(\eta_k))$. By induction on $k$ there is a finite list of codes for $\eta_0,\ldots,\eta_k$. By 2.3 choose one list for each $k$. The ordinals in them are uniquely determined, so the last entries code the sequence $(\eta_k)$. Dependent choice is not needed. Take $\gamma=\sup_k\eta_k$. ∎

**2.6 The sets $L_\alpha[x]$.** For $x\subseteq\omega$ and a countable ordinal $\alpha$, the level $L_\alpha[x]$ is a countable well-founded structure, unique up to a unique isomorphism. With its satisfaction relation from 2.1, "$L_\alpha[x]$ satisfies $c$" is a formula of T in a code of $\alpha$, in $x$ and in $c$. Write $L_{\omega_1}[x]$ for the union over all countable $\alpha$. It is a class of T. For each standard formula its truth in $L_{\omega_1}[x]$ is a formula of T. T has **no** satisfaction relation for all formulas there. This is the reason why a direct argument gives the axioms only one at a time.

I use Shoenfield absoluteness in this form: for a $\Sigma^1_2$ formula $\varphi$ and $y\in L_{\omega_1}[x]$, $\varphi(y)$ holds if and only if $L_{\omega_1}[x]$ satisfies it. That the hierarchy can be built along any coded well-ordering, and that Shoenfield's theorem holds, already in a weak part of second-order arithmetic, is recalled by Friedman, Gitman and Kanovei, [p. 2](https://arxiv.org/pdf/1808.04732#page=2). They refer to Simpson's book for the details. They state absoluteness for $L[A]$ and a formula with the parameter $A$. The form above follows. Apply theirs to $A=x\oplus y$, the set that codes the pair. Since $y\in L_{\omega_1}[x]$, the classes $L_{\omega_1}[x\oplus y]$ and $L_{\omega_1}[x]$ are equal: each is a transitive class with all countable ordinals that contains the parameter of the other and can carry out the recursion for the other hierarchy.

**2.7 Reflection and ZFC without Power Set.** Fix a standard formula $\varphi$. Above every countable ordinal there is a countable $\gamma$ such that $\varphi$ and its subformulas have the same truth value in $L_\gamma[x]$ as in $L_{\omega_1}[x]$, for all parameters in $L_\gamma[x]$. *Proof.* Let $F(\eta)$ be the least $\xi$ such that each subformula $\exists v\,\psi$ with parameters in $L_\eta[x]$ that has a witness in $L_{\omega_1}[x]$ has one in $L_\xi[x]$. It exists because $L_\eta[x]$ is countable. Take a closure point. ∎

Hence $L_{\omega_1}[x]$ satisfies $V=L[x]$ and each *standard* axiom of ZFC without Power Set. Separation follows by reflecting the formula to some $\gamma$ and defining the set over $L_\gamma[x]$. Collection follows because countably many countable ordinals have a countable supremum. Call this theory $\mathrm{ZFC}^-$. So every single theorem of $\mathrm{ZFC}^-+V=L[x]$ may be used in $L_{\omega_1}[x]$.

**2.8 Scheme axioms with nonstandard codes.** Let $K$ be a countable structure with its full satisfaction relation.

*Parameters.* A formula code $\varphi$ may be nonstandard, and then the number of its free variables may be nonstandard too. In this note a letter $p$ that stands for parameters always means one finite sequence in the sense of T, with a value for each further free variable. By Tarski's clause for the universal quantifier and induction on the number of leading quantifiers, the closure of an instance is true in $K$ if and only if the instance is true in $K$ for every such $p$.

*Replacement.* If every code of an instance of Separation and of Collection is true in $K$, then so is every code of an instance of Replacement. *Proof.* Let $\varphi$ be a formula code, and let $u,p$ be such that $K$ satisfies "for each $v\in u$ there is exactly one $y$ with $\varphi(v,y,p)$". By Collection for $\varphi$ there is a $z$ in $K$ that contains, for each $v\in u$, a $y$ with $\varphi(v,y,p)$. By Separation for the code "$\exists v\in u\;\varphi(v,y,p)$", which is computed from $\varphi$, the set $\{y\in z:\exists v\in u\;\varphi(v,y,p)\}$ is in $K$. By uniqueness it contains exactly the values. ∎

## 3. One game on countable ordinals

The next lemma is Solovay's argument that the club filter is an ultrafilter ([Koellner and Woodin, Theorem 2.12, pp. 26–27](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=26)). I write it out because T is weaker than their base theory and because part (iii) is what makes the later step work.

Let $S$ be a class of countable ordinals given by a formula. In the game $G(S)$ the two players write $a$ and $b$. Let $(a)_i=\{m:\langle i,m\rangle\in a\}$, and $(b)_i$ likewise. If some $(a)_i$ or $(b)_i$ is not in $\mathrm{WO}$, take the least such $i$. I loses if $(a)_i\notin\mathrm{WO}$, and otherwise II loses. If all are in $\mathrm{WO}$, I wins exactly when $\sup_i\max(|(a)_i|+1,|(b)_i|+1)\in S$.

Let $\sigma$ be a winning strategy for one of the players. For a countable ordinal $\eta$ let $B(\eta)$ be the set of all $(a)_i$, for all $i$, that $\sigma$ writes

- if $\sigma$ plays for I: against any $b$ such that $(b)_j\in\mathrm{WO}$ and $|(b)_j|\le\eta$ for all $j<i$;
- if $\sigma$ plays for II (read $(b)_i$ for $(a)_i$): against any $a$ with the same property for all $j\le i$.

*$B(\eta)\subseteq\mathrm{WO}$.* If $\sigma$ plays for I and $(a)_i\notin\mathrm{WO}$, then the least index where anything fails is some $i'\le i$. If $i'<i$, then $(b)_{i'}$ is good, so $(a)_{i'}$ fails. If $i'=i$, then $(a)_i$ fails. Either way I loses, which is impossible. If $\sigma$ plays for II and $(b)_i\notin\mathrm{WO}$, then at the least failing index $i'\le i$ the set $(a)_{i'}$ is good, so II loses, which is impossible.

*Bound.* If $e$ codes $\eta$, then $B(\eta)$ is $\Sigma^1_1$ in $(\sigma,e)$: "$|c|\le\eta$" says that $c$ is a linear order with an order-preserving map into $e$. By bounding, $g(\eta)=\sup\{|c|+1:c\in B(\eta)\}$ is a countable ordinal, and $g(\eta)\le|e'|$ for some $e'\in\mathrm{WO}$ recursive in $(\sigma,e)$.

Let $C_\sigma$ be the class of countable limit ordinals $\gamma>\omega$ with $g(\eta)<\gamma$ for all $\eta<\gamma$.

**Lemma 4.** (i) If $\sigma$ wins for I then $C_\sigma\subseteq S$. If $\sigma$ wins for II then $C_\sigma\cap S=\emptyset$.
(ii) For every monotone definable $F$ as in 2.5, $C_\sigma$ contains closure points of $F$ above any given countable ordinal.
(iii) Let $\sigma$ be recursive in $s$. Suppose some countable ordinal is not countable in $L_{\omega_1}[s]$, and let $\gamma$ be the least one. Then $\gamma\in C_\sigma$.

*Proof.* (i) Let $\gamma\in C_\sigma$. From a code of $\gamma$ define an opposing set whose parts are all in $\mathrm{WO}$, have types below $\gamma$, and have types with supremum $\gamma$. For each $i$ let $\eta<\gamma$ bound the finitely many parts with index at most $i$. Then the part with index $i$ that $\sigma$ writes has type below $g(\eta)<\gamma$. So no part fails, and the supremum of the play is $\gamma$. Since $\sigma$ wins, $\gamma\in S$ if $\sigma$ plays for I, and $\gamma\notin S$ if it plays for II.

(ii) Apply 2.5 to $\max(F,g)$, starting above $\omega$.

(iii) $\gamma$ is a limit ordinal above $\omega$. Let $\eta<\gamma$. Then $\eta$ has a code $e\in L_{\omega_1}[s]$. The bound $e'$ is recursive in $(\sigma,e)$, so it is in $L_{\omega_1}[s]$. Hence $|e'|$ is countable in $L_{\omega_1}[s]$, so $g(\eta)\le|e'|<\gamma$. ∎

**Several classes at once.** Let $S_k$, for $k\in\omega$, be given by one formula with parameter $k$. By 2.3 choose winning strategies $\sigma_k$ for all $G(S_k)$ together, and use $\bigcup_kB_k(\eta)$ in place of $B(\eta)$. It is $\Sigma^1_1$ in the whole sequence and $e$. So there is an unbounded class $C$ of countable ordinals such that, for each $k$, either $C\subseteq S_k$ or $C\cap S_k=\emptyset$.

**Lemma 5.** For every $z\subseteq\omega$ some countable ordinal is not countable in $L_{\omega_1}[z]$.

*Proof.* Suppose not. For each infinite countable ordinal $\gamma$ let $c_\gamma:\omega\to\gamma$ be the first bijection in the canonical well-ordering of $L_{\omega_1}[z]$. Let $S_{m,n}$ be the class of infinite $\gamma$ with $c_\gamma(m)<c_\gamma(n)$. Take $C$ as above for these classes, and $\gamma<\gamma'$ in $C$, both infinite. For all $m,n$ we get $c_\gamma(m)<c_\gamma(n)$ if and only if $c_{\gamma'}(m)<c_{\gamma'}(n)$. So $\gamma$ and $\gamma'$ are isomorphic, a contradiction. ∎

**Lemma 6.** For every $x\subseteq\omega$, $L_{\omega_1}[x]$ satisfies Power Set.

*Proof.* Let $u\in L_{\omega_1}[x]$. Let $z$ code $x$ and a bijection of a set of numbers with a transitive set $t\supseteq u$ in $L_{\omega_1}[x]$, together with the membership relation on $t$. Each subset of $u$ in $L_{\omega_1}[x]$ corresponds to a set of numbers in $L_{\omega_1}[z]$. Let $\mu$ be the least ordinal not countable in $L_{\omega_1}[z]$ (Lemma 5). By Gödel's condensation argument, a theorem of $\mathrm{ZFC}^-+V=L[z]$, every set of numbers in $L_{\omega_1}[z]$ is in $L_\mu[z]$. This is a countable set. So $u$ has only countably many subsets in $L_{\omega_1}[x]$. They all lie in one $L_\nu[x]$ with $\nu$ countable, and the set of them is in $L_{\nu+1}[x]$. ∎

## 4. A set model of ZFC with the determinacy that Theorem 6.10 needs

Fix a $\Sigma^1_2$ formula $U(m,y)$, with $y\in\omega^\omega$, that is universal for the parameter-free $\Sigma^1_2$ formulas in $y$. Let $A_m=\{y:U(m,y)\}$. Let $\delta$ be the **single** sentence

> for all $m,n$: if $\forall y\,(U(m,y)\leftrightarrow\neg U(n,y))$, then the integer game with payoff $A_m$ is determined.

This is lightface $\Delta^1_2$-determinacy, the hypothesis of Theorem 6.10.

**The real $x_0$.** For each pair $(m,n)$ there is a real $z_{m,n}$ of one of two kinds.

- If $A_m$ and $A_n$ are complements, $z_{m,n}$ names a player and a winning strategy for that player in the game $A_m$ (2.4).
- If not, $z_{m,n}$ is a $y$ with $U(m,y)\leftrightarrow U(n,y)$.

By 2.3 let $x_0$ code all of them. (Koellner and Woodin choose strategies for all such games in the proof of Theorem 6.5, [p. 149](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=149). The second kind is added here, so that a smaller model cannot wrongly take two sets for complements.)

**Lemma 7.** $L_{\omega_1}[x_0]$ satisfies $\delta$.

*Proof.* Let $L_{\omega_1}[x_0]$ satisfy that $A_m$ and $A_n$ are complements. If they were not complements, then $z_{m,n}\in L_{\omega_1}[x_0]$ would be a counterexample, also in $L_{\omega_1}[x_0]$ by Shoenfield absoluteness. So they are complements, and $z_{m,n}$ gives a winning strategy for, say, I. For every $y\in L_{\omega_1}[x_0]$ the play of the strategy against $y$ is in $A_m$ and in $L_{\omega_1}[x_0]$. By absoluteness it is in $A_m$ in the sense of $L_{\omega_1}[x_0]$. For II use $A_n$ in place of $A_m$. ∎

**The level $\gamma_1$.** Let $S$ be the class of countable $\gamma>\omega$ such that $L_\gamma[x_0]$ satisfies $\mathrm{PowerSet}\wedge\delta$. This is one game, for one sentence. Let $\sigma$ be a winning strategy for one side of $G(S)$. Let $s$ code $\sigma$ and $x_0$. Let $\gamma_1$ be the least ordinal not countable in $L_{\omega_1}[s]$; it is countable by Lemma 5. Put
$$M=L_{\gamma_1}[x_0].$$

**Proposition 8.** $M$ satisfies every axiom code of ZFC, and $V=L[x_0]$, and $\delta$.

*Proof.* *Power Set and $\delta$.* $L_{\omega_1}[x_0]$ satisfies $\mathrm{PowerSet}\wedge\delta$ by Lemmas 6 and 7. By 2.7 and Lemma 4(ii) there is $\gamma_2\in C_\sigma$ such that $L_{\gamma_2}[x_0]$ satisfies it too. So $C_\sigma\cap S\ne\emptyset$, and by Lemma 4(i) $C_\sigma\subseteq S$. By Lemma 4(iii) $\gamma_1\in C_\sigma$. So $M$ satisfies $\mathrm{PowerSet}\wedge\delta$.

*The two schemes, for every code.* Work in $Q=L_{\omega_1}[s]$, which satisfies $\mathrm{ZFC}^-+V=L[s]$ and has all numbers of T as its natural numbers. In $Q$ the ordinal $\gamma_1$ is the first uncountable cardinal, so it is regular. $M$ and its full satisfaction relation are elements of $Q$. This relation is the one of 2.1, by uniqueness. (By induction on the length, $Q$ contains every finite sequence, in the sense of T, of elements of $M$. So "assignment" means the same in $Q$ and in T.) For $\xi<\gamma_1$ the set $L_\xi[x_0]$ is countable in $Q$. So there are only countably many pairs of a formula code and a tuple of parameters from $L_\xi[x_0]$, and by regularity one level below $\gamma_1$ has witnesses for all of them that have a witness in $M$. Iterating $\omega$ times, we find:

> (E) for unboundedly many $\xi<\gamma_1$, $L_\xi[x_0]$ is an elementary submodel of $M$ for **all** formula codes.

This is one statement about the satisfaction relation of a set, proved in $Q$ once. Now let $\varphi$ be any formula code, let $u\in M$, and let $p$ be a finite sequence of parameters in $M$, as in 2.8. Each entry of $p$ lies in some level below $\gamma_1$. By induction on the length, one level below $\gamma_1$ contains them all. So we can take $\xi$ as in (E) such that $u$ and all entries of $p$ are in $L_\xi[x_0]$.

- Separation: $\{v\in u:M\models\varphi(v,p)\}$ is defined over $L_\xi[x_0]$ by $\varphi$, so it is in $L_{\xi+1}[x_0]\subseteq M$.
- Collection: if $M$ satisfies $\forall v\in u\,\exists y\,\varphi(v,y,p)$, then for each $v\in u$ there is such a $y$ in $L_\xi[x_0]$. This set is an element of $M$.

*The remaining axioms* are single sentences. Extensionality, Foundation, Pairing, Union and Infinity hold in $L_\gamma[x_0]$ for every limit $\gamma>\omega$. Indeed this set is transitive and contains $\omega$. For $u,v$ in a level $L_\xi[x_0]$, the sets $\{u,v\}$ and $\bigcup u$ are definable over that level, so they are in the next one. No scheme is used for this.

Next, $V=L[x_0]$. By what is already proved, $M$ satisfies these five axioms, Separation and Collection. Finitely many of them prove that the recursion for the hierarchy $\eta\mapsto L_\eta[x_0]$ has a value at every ordinal $\eta$. So $M$ has such values for all $\eta<\gamma_1$. The clauses of the recursion are absolute for transitive sets, and the formula codes of $M$ are all the numbers. So these values are the true $L_\eta[x_0]$. Since $M$ is their union, $M$ satisfies $V=L[x_0]$. Choice follows from $V=L[x_0]$ and the axioms above by one finite derivation. ∎

*What (E) does not do.* The argument for (E) cannot be run with $\omega_1$ in place of $\gamma_1$, since T has no satisfaction relation for $L_{\omega_1}[s]$. The ordinal $\gamma_1$ is a regular cardinal only inside $L_{\omega_1}[s]$, and that is enough.

## 5. The ordinal definable part, and the Woodin cardinal

**Use of the published theorem.** Theorem 6.10 of Koellner and Woodin ([p. 160](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=160)) assumes ZF + DC + lightface $\Delta^1_2$-determinacy. It concludes that for a Turing cone of $x$, $\omega_2^{L[x]}$ is a Woodin cardinal in $\mathrm{HOD}^{L[x]}$. So there is **one** finite derivation, from finitely many axioms of ZFC and from $\delta$, of the single sentence
$$\Omega:\quad \exists x\subseteq\omega\;\bigl(\mathrm{HOD}^{L[x]}\models w\bigr),$$
where the part in brackets is the relativization of $w$ to a definable class.

*From Definition 1.1 to $w$.* Theorem 6.10 is stated for Definition 1.1, read inside $\mathrm{HOD}^{L[x]}$. That definition speaks of embeddings $j:V\to K$, which are classes. The sentence $w$ speaks of extenders, which are sets. One more argument in ZFC leads from the first to the second. It belongs to the derivation of $\Omega$, and it is applied inside $\mathrm{HOD}^{L[x]}$. This is allowed, because ZF proves that each axiom of ZFC holds in $\mathrm{HOD}^{L[x]}$, and the argument uses finitely many. (It is one argument for each formula that defines $j$. The proof of the theorem supplies one such formula.)

Let $j:V\to K$ be a definable elementary embedding into a transitive class, with critical point $\kappa$, $j(\kappa)>\eta>\kappa$, $V_\eta\subseteq K$ and $j(A\cap V_\kappa)\cap V_\eta=A\cap V_\eta$. Here $\kappa$ is inaccessible. Fix a bijection $h:\kappa\to V_\kappa$. For each $\xi<\kappa$ some $\rho<\kappa$ has $V_\xi\subseteq h[\rho]$. By elementarity some $\rho<j(\kappa)$ has $V_\eta=(V_\eta)^K\subseteq j(h)[\rho]$. Let $\lambda=\max(\rho,\eta+1)$, so $\lambda<j(\kappa)$. For finite $a\subseteq\lambda$ let $E_a$ be the set of $X\subseteq[\kappa]^{|a|}$ with $a\in j(X)$. Then $E=(E_a)_a$ is a set. It is the extender derived from $j$. The map $\pi([a,f])=j(f)(a)$ is an elementary embedding of $\mathrm{Ult}(V,E)$ into $K$ with $j=\pi\circ j_E$. So the ultrapower is well-founded, and we take it to be transitive. The range of $\pi$ contains every ordinal below $\lambda$. It also contains $j(h)(\xi)$ for $\xi<\rho$, hence every element of $V_\eta$. A transitive set contained in the range is not moved by $\pi$. This gives the four clauses of $w$:

- $V_\eta\subseteq\mathrm{Ult}(V,E)$, and $\pi$ is the identity on $V_\eta$ and on $\lambda$.
- $j_E(\kappa)>\eta$, because $\pi(\eta)=\eta<j(\kappa)=\pi(j_E(\kappa))$.
- The critical point of $j_E$ is $\kappa$. For $\xi<\kappa$ we have $\xi\le j_E(\xi)\le\pi(j_E(\xi))=j(\xi)=\xi$, and $j_E(\kappa)>\kappa$.
- For $v\in V_\eta$: $v\in j_E(A\cap V_\kappa)$ if and only if $v=\pi(v)\in j(A\cap V_\kappa)$, which holds if and only if $v\in A$.

The printed proof is in fact closer to $w$ than the printed statement. It builds its extenders as elements of the ordinal definable class in question (Definition 5.21, [p. 115](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=115); Lemma 5.28, [p. 120](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=120)) and takes the embeddings from them (pp. 134–135).

*Applying it in $M$.* All these axioms are true in $M$ by Proposition 8. By soundness (2.2), $M$ satisfies $\Omega$. The theorem's other conclusion, that $\mathrm{HOD}^{L[x]}$ satisfies ZFC, is a scheme. I do not take it from there but prove it now for all codes.

Fix $x\in M$ as in $\Omega$. Let $P=L[x]^M=L_{\gamma_1}[x]$, and let $N$ be the set of those elements of $P$ that are in HOD in the sense of $P$. An element $b$ of $P$ is *ordinal definable* (OD) in $P$ if for some $\theta<\gamma_1$ and some formula code $n$, $b$ is the only element of $V_\theta^P$ that satisfies $n$ in $V_\theta^P$ with some finite tuple of ordinals below $\theta$. $N$ is the set of $b$ such that $b$ and all elements of its transitive closure are OD.

**Proposition 9.** $N$ satisfies every axiom code of $W$.

*Proof.* First, $P$ satisfies every axiom code of ZFC. Since $x\in M\subseteq Q$, the argument for the schemes in Proposition 8 applies with $x$ in place of $x_0$. Power Set holds in $P$ because "Power Set holds in $L[x]$" is one theorem of ZFC, so it is true in $M$. The rest is as before.

Next, in $Q$, each $V_\theta^P$ with $\theta<\gamma_1$ is an element of $P$, so it is countable in $Q$. These sets increase continuously with union $P$. As for (E), we get:

> (E′) for unboundedly many $\theta<\gamma_1$, $V_\theta^P$ is an elementary submodel of $P$ for all formula codes.

**Claim.** Let $b\in P$ with $b\subseteq N$. Suppose $b$ is definable over $P$, by any formula code, from ordinals and elements of $N$. Then $b\in N$.

Let $\chi$ be the formula code that defines $b$, and let $c_1,\ldots,c_r$ be the elements of $N$ used in it. The number $r$ may be nonstandard. By the definition of OD, for each $i\le r$ there is a triple of an ordinal $\theta_i$, a formula code $n_i$ and a finite tuple $\vec\alpha_i$ of ordinals such that $c_i$ is the only element of $V_{\theta_i}^P$ that satisfies $n_i$ there with $\vec\alpha_i$. Since $P$ is a countable structure with a satisfaction relation, comprehension gives one set that lists a suitable triple for each $i\le r$, for example the first one in a fixed enumeration of $P$. This is one finite list. Let $D(\theta,n,\vec\alpha,c)$ be the standard formula that says "$c$ is the only element of $V_\theta$ that satisfies $n$ there with $\vec\alpha$". Then
$$\exists c_1\cdots\exists c_r\,\Bigl(\bigwedge_{i\le r}D(\theta_i,n_i,\vec\alpha_i,c_i)\wedge\chi(v,c_1,\ldots,c_r,\ldots)\Bigr)$$
is again a number that codes a formula. The codes $n_i$ are natural numbers, hence ordinals, and each tuple is given by its entries. So all parameters are ordinals. By Tarski's clauses and induction on $r$, $b$ is the only element of $P$ that satisfies it. So $b$ is defined over $P$ by some formula code from ordinals alone. Take $\theta$ as in (E′) above these ordinals and with $b\in V_\theta^P$. The same formula defines $b$ in $V_\theta^P$. So $b$ is OD in $P$. Since $b\subseteq N$ and $N$ is transitive, $b\in N$.

Relativizing a formula code to HOD is a recursive operation. By induction on codes, $N\models\varphi$ if and only if $P\models\varphi^{\mathrm{HOD}}$, under assignments in $N$. Now check the axioms.

- *Extensionality, Foundation, Infinity, Pairing, Union.* $N$ is transitive, contains $\omega$, and contains pairs and unions by the Claim.
- *Separation*, any code $\varphi$, with $u,p\in N$: the set $\{v\in u:P\models\varphi^{\mathrm{HOD}}(v,p)\}$ is in $P$ by Separation in $P$ for this code. By the Claim it is in $N$.
- *Collection*, any code $\varphi$: let $N$ satisfy $\forall v\in u\,\exists y\,\varphi(v,y,p)$. By Collection in $P$ for the code "$y\in\mathrm{HOD}\wedge\varphi^{\mathrm{HOD}}$", some $V_\theta^P$ contains a suitable $y\in N$ for each $v\in u$. The set $V_\theta^P\cap N$ is in $P$, is contained in $N$, and is definable from $\theta$. By the Claim it is in $N$.
- *Power Set:* the set of all $b\in N$ with $b\subseteq u$ is in $P$, and the Claim applies.
- *Choice:* order the triples $(\theta,n,\vec\alpha)$ first by $\theta$, then by $n$, then by the length of $\vec\alpha$, and then, for tuples of the same length, by the dictionary order. ZFC proves that this is a well-ordering of all such triples. (The dictionary order on tuples of different lengths would not be one.) So $P$ satisfies this theorem. Comparing the least triples that define them gives a well-ordering of $N$ that is definable over $P$ without parameters. By the Claim its restriction to $u\times u$ is in $N$.
- *The sentence $w$:* $M$ satisfies $\Omega$ for $x$, so $N$ satisfies $w$. ∎

$N$ is a countable well-founded structure with a full satisfaction relation (2.1), and its $\omega$ is the number sort. This proves Theorem 1. ∎

## 6. The lower bound

*Proof of Corollary 2.* By Theorem 1 and 2.2, T proves $\mathrm{Con}(W)$. This is a $\Pi^0_1$ sentence. By [section 4 of replay-windows.md](replay-windows.md#4-consequences-over-pa), which transfers $\Pi^0_2$ theorems of T, a finite part of the scheme $\{RW_d\}$ proves it over PA, and one $RW_{d_0}$ suffices. PA proves that RW implies $RW_{d_0}$ ([section 1](replay-windows.md#1-the-finite-question)). ∎

*Proof of Corollary 3.* Let $p$ code a proof in $W$ of a sentence $\forall a\,\exists b\,D(a,b)$ with $D$ bounded. By soundness $N$ satisfies it. The natural numbers of $N$ are isomorphic to the number sort. Identify the two. So for every number $a$ there is a number $b$ such that $N$ satisfies $D(a,b)$. The code of $D$ may be nonstandard, so one step remains: a bounded formula with number values is true in $N$ if and only if there is a finite record of its evaluation with the result "true", and false in $N$ if and only if there is a record with the result "false". This is proved in T by induction on the parts of $D$. Terms and atomic formulas are evaluated correctly, because $N$ has the true addition and multiplication. A connective joins records. For a bounded quantifier there are finitely many records, one for each value below the bound, and by induction on the bound they form one finite list. Hence T proves: for all such $p$ and all $a$ there is a $b$, with a record of the computation, that verifies $D(a,b)$. This single sentence is $\Pi^0_2$. Transfer it as before. ∎

Corollary 3 uses that $N$ has the true number sort as its $\omega$, which (KW) alone does not say. It carries out a strengthening that replay-windows.md mentions at the end of its section 4 and does not claim.

Both corollaries rest on the published Theorem 6.10, on the standard facts quoted in 2.6, and on equation (3) of replay-windows.md, which is checked by a second reader. They no longer need (KW) as a hypothesis.

## 7. Comparison with the paper and with the Lean hypothesis

**With the printed proof of Theorem 7.10** ([p. 186](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=186)). That proof has four sentences. It gets sharps for all reals, then a countable $\alpha$ with $L_\alpha[x]$ a model of ZFC, then a real "enforcing OD-determinacy", and then refers to Theorem 6.10. The base theory is described on [p. 179](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=179) as the standard axioms without choice.

- The text never says how "satisfies ZFC" is expressed. Its $L_{\alpha_0}[x_0]$ is a countable set, so the reading with a full satisfaction relation is the natural one. I see no step that is false on that reading.
- It gives no proof in second-order arithmetic that sharps exist. This note does not need them.
- It cites "the situation of Theorem 6.10" for a set model with OD-determinacy. That is correct: lightface $\Delta^1_2$ sets are ordinal definable, so $\delta$ holds in such a model. Applying Theorem 6.10 *inside* the model, as in section 5, removes any question about the uniformity of its proof.
- Theorem 7.10 puts any given real into $N$. Theorem 1 here does not. The lower bound does not need it.

**With the Lean hypothesis.** The Lean files have two forms of the input ([guide](../../../lean/replay-windows/ONE-WOODIN.md#what-the-black-box-supplies)).

| | what it says | does Theorem 1 give it, on paper? |
|---|---|---|
| `KW` | the package's own calculus derives the sentence `hasModel` from its axioms `Theory` | not directly. The sentence agrees with (KW) up to the changes below. But `KW` asks for a derivation in one particular calculus, and the package does not prove that calculus complete |
| `KWmodels` | every two-sorted model of `Theory`, also with nonstandard numbers, has the coded model inside | yes, with the changes below |

The Lean theorem `lower_of_models` takes `KWmodels` and gives the same derivation in PA as `W.lower` does from `KW`. So the semantic form is enough, and a proof in T gives it: what T proves holds in every model of T. `Theory` has comprehension, induction and bit-game determinacy for every formula, with the first player seeing strictly earlier bits. This is the T of section 1 in another language.

The changes from (KW) to `KWmodels`, all on paper:

1. *Domain.* Lean's coded structure has all numbers as its domain. $N$ is countably infinite, so renumber it.
2. *Assignments and raw codes.* Lean codes assignments by numbers closed under one-coordinate changes, and evaluates every number as a formula. Use finite sequences extended by a default value, and the total decoding described in the guide (0 is a tautology, other unrecognized nodes are false). The satisfaction relation of 2.1 transfers by recursion on the code. The Lean schemes bind two auxiliary variables universally. This is again a formula code, so Separation and Collection for all codes cover it.
3. *The Woodin sentence.* Lean uses a sentence $w^{\rm seg}$ with embeddings of rank segments. Only one direction is needed: ZFC proves $w\to w^{\rm seg}$. This is one finite derivation, so it holds in $N$.

*Proof of 3, in ZFC.* Let $\Delta$ be a Woodin cardinal. It is strongly inaccessible, hence an uncountable limit cardinal. Let $A\subseteq V_\Delta$, and let $\kappa<\Delta$ be as in Definition 1.1. Let $\kappa<\alpha<\Delta$ and $\theta>\Delta$. Take $j:V\to K$ with critical point $\kappa$, $j(\kappa)>\alpha$, $V_\alpha\subseteq K$ and $j(A\cap V_\kappa)\cap V_\alpha=A\cap V_\alpha$ ([p. 7](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=7)). Let $m=j(V_\theta)=(V_{j(\theta)})^K$. This is a transitive set. The restriction $j{\restriction}V_\theta:V_\theta\to m$ is a set, and it is elementary for all formula codes, since $j$ preserves the one formula that defines satisfaction in a set structure. It fixes ordinals below $\kappa$ and sends $\kappa$ above $\alpha$. Since $\alpha<j(\theta)$, $V_\alpha\subseteq m$. Since $\alpha<j(\kappa)$ we have $V_\alpha\subseteq j(V_\kappa)$, so
$$j(A)\cap V_\alpha=j(A)\cap j(V_\kappa)\cap V_\alpha=j(A\cap V_\kappa)\cap V_\alpha=A\cap V_\alpha.$$
One $\kappa$ serves all $\alpha$ and $\theta$. ∎

So the two agree in substance, and the harder direction of the comparison in the Lean guide, from rank segments back to $V$, is not needed for the lower bound. I compared the prose with `WLower.lean`, `WSemantic.lean`, `WWoodin.lean` and `WCode.lean` by reading. I read only part of the definition of `Elementary` (the files `WEmbed*.lean`) and relied on the guide for it. No Lean was run, and `KWmodels` is not proved in Lean.

## 8. The minor points of the review that touch this step

Suggested sentences for the two older files. Those files are not edited here.

| no. | place | suggested text |
|---|---|---|
| 2 | replay-windows.md, section 4, "a fixed universal projective payoff" | "One payoff that is universal for $\Sigma^1_2$, with a real parameter, gives boldface $\Delta^1_2$-determinacy." No single projective set is universal for all projective sets. In the derivation above each game is an instance of the scheme of T, and this step is not used |
| 3 | replay-windows.md, section 3.5, step 1, "total surjection" | "Singletons show that every number is reached. A set that is nonempty on the cut has a least element there: take a representative word and minimize inside $M$, as in section 3.4. So the decoding is defined for every set." |
| 4 | replay-windows.md, section 3.2, first paragraph | "PA proves, by induction on the number of remaining moves, that the finite search succeeds exactly when a number codes a winning strategy: at each winning position with Keeper to move take the least winning move." |
| 5 | replay-windows.md, section 4, first paragraph | "The first player sees strictly earlier bits only, and a strategy must beat every set the opponent can write." Beating every opposing strategy is the same: a set is played by a strategy that ignores its opponent, and two strategies together produce a set |
| 6 | replay-windows.md, section 4, "A single numerical version" | "In every round Challenger's remaining word moves are all the zero word. So the finished round is defined inside $M$ from finitely many parameters and is an element of $M$, also when $k$ is nonstandard. Play is resumed only at boundaries among the first $e$ moves." Corollary 2 avoids this paragraph, because it goes through $RW_{d_0}$ |
| 7 | replay-windows.md, section 4, and numerical-finitization.md, section 5 | The two standard facts are proved in 2.4 (bit games and integer games) and in 2.1 and 2.2 (satisfaction and soundness). Each uses an induction that T has, over all numbers of the model |

For the gap itself (point 1), both files could say: "T proves the coded sentence (KW), see [coded-koellner-woodin.md](coded-koellner-woodin.md)", in place of the appeal to the formalization of Theorem 7.10.

## 9. What is not shown

- **Theorem 6.10 is taken on trust.** I read its proof and that of Theorem 6.9 (pp. 154–161), but did not referee them or the Generation Theorem on which they rest. If Theorem 6.10 failed, Theorem 1 would fall with it.
- **Shoenfield absoluteness and the theory of $L_\alpha[x]$ in second-order arithmetic** are used as standard facts. I opened the article of Friedman, Gitman and Kanovei, which recalls them. I did not open Simpson's book, to which it refers for the details.
- **No economy.** T is used freely, in 2.3 above all. I do not claim that second-order arithmetic with only boldface $\Delta^1_2$-determinacy proves (KW) by this argument. It would need a closer look at each use of 2.3. Even that would not recover Theorem 7.10 as printed, because that theorem also puts any given real $r$ into the model. For this one would need a version of the whole argument relative to $r$: determinacy for $\Delta^1_2(r)$ games, ordinal definability with the parameter $r$, and Theorem 6.10 relative to $r$. I have not checked such a version.
- **No explicit $d_0$.** The derivation of (KW) is not written as a formal derivation, and its depth is not computed.
- **Nothing is formalized.** `KW` and `KWmodels` remain hypotheses in Lean.
- **The transfer from T to PA** is used as written in replay-windows.md. Its equation (3) is checked by a second reader, as the header says. It was not read again in full for this note.
- **The repairs have not been read again.** A next reader can limit the second look to the passages listed in section 10. In a full reading, the places to doubt first are Lemma 4(iii), the use of one sentence for Power Set and $\delta$ in Proposition 8, and (E) and (E′), where the uniformity in the formula code is obtained. Both readers checked these and found no fault.
  *Note by Claude (claude-opus-5-6), 2027-01-01:* the repairs have now been read, in a full reading of the note; see section 11.

**Texts opened.**

- Peter Koellner and W. Hugh Woodin, [*Large Cardinals from Determinacy*](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf), a chapter for the *Handbook of Set Theory*. The file on the web is dated October 2009. Page numbers are those printed in this file.
- Sy-David Friedman, Victoria Gitman and Vladimir Kanovei, [*A model of second-order arithmetic satisfying AC but not DC*](https://arxiv.org/pdf/1808.04732), arXiv:1808.04732, version 2, 2018.

## 10. Changes after review

Two readers went through the first text: [report a](../../../reviews/rw-coded-woodin/review-a.md) ("holds as written", seven remarks) and [report b](../../../reviews/rw-coded-woodin/review-b.md) ("holds with repairs named", seven remarks). Both found the argument right. I agree with every remark. No statement was withdrawn or weakened, except one side remark in section 9. The letters and numbers below name the report and the remark.

| remark | what was asked | what was done |
|---|---|---|
| a2, b1 | In the proof of Proposition 8, the sentence on the remaining axioms was circular: it assumed ZF without Power Set to get Extensionality, Pairing and others | Right. The five axioms are now proved for every limit level, without a scheme. $V=L[x_0]$ is proved after the schemes |
| a1, b2 | Section 9 said that less determinacy would recover Theorem 7.10 as printed | Right, that was too much: the given real is missing. The remark is corrected. What a version with a real would need is named, and it is not claimed |
| b3 | The step from Definition 1.1, with embeddings, to the sentence $w$, with extenders, was not mentioned in the derivation of $\Omega$ | Right. $w$ is now written out in section 1. The derived extender and its four properties are in section 5 |
| a3 | In the Claim of Proposition 9 a nonstandard code may have a nonstandard number of parameters | Right. The list of definitions is now obtained by comprehension, and the combined formula is written out |
| b4 | Say which schemes ZFC has, and that parameters form a finite tuple in the sense of T | Done in section 1 and in 2.8. The proof of Proposition 8 now finds one level that contains all entries of the tuple |
| a5, b4 | Replacement | Done in 2.8, for every code |
| a4 | The dictionary order on tuples of different lengths is not a well-ordering | Right. The order is now by length first |
| a6 | In Corollary 3, $D$ may have a nonstandard code | Right. The induction on the parts of $D$ is now in the proof |
| b5 | In 2.4, say when the next phase starts | Done |
| b7 | The cited form of Shoenfield absoluteness has the parameter $A$ of $L[A]$ only | Done in 2.6, by passing to $x\oplus y$ |
| a7, b6 | Give the status of the transfer from T to PA | Done in the header and in sections 6 and 9 |

Two small changes were not asked for. The proof of Proposition 8 now says why the satisfaction relation of $M$ found in $Q$ is the one of 2.1; report b gives this reason in its own check. And $\Omega$ is now derived from axioms of ZFC, not of ZF + DC, because the step from Definition 1.1 to $w$ uses ZFC inside $\mathrm{HOD}^{L[x]}$. $M$ satisfies ZFC, so nothing else changes.

Passages for a second look: $w$ and $W$ in section 1; 2.4, second to fourth sentence of the proof; the end of 2.6; 2.8; in Proposition 8 the choice of $\xi$ and the remaining axioms; in section 5 "From Definition 1.1 to $w$", the Claim, and Choice; the proof of Corollary 3.

## 11. Changes after the third reading

Written by Claude (claude-opus-5-6) on 2027-01-01, in the job that wrote [report c](../../../reviews/rw-coded-woodin/review-c.md). That reader went through the whole note in its repaired form, before looking at the earlier reports. The verdict is "holds as written" for Theorem 1, Corollaries 2 and 3, and section 7. Every remark listed in section 10 is closed.

No step of a proof was changed. Three things were added or set: the status and report lines in the header, a dated note at the last bullet of section 9, and these two remarks.

- *On the Claim in Proposition 9.* A tuple $\vec\alpha_i$ can have nonstandard length. The clause "$s$ is the sequence with these entries" is then also a formula code, computed from the length. It is part of the combined formula, and the argument is the same.
- *On section 7.* The definition of `Elementary` in `WEmbed.lean` has now been read in full. In ZFC, the pairs of predicates defined by one formula code on $V_\theta$ and on $m$ form the set that it asks for. So the proof of change 3 gives the Lean sentence as written there. No Lean was run.

Still on trust: Theorem 6.10 of Koellner and Woodin, and the standard facts quoted in 2.6.
