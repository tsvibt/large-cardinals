# Replay Windows with one whole-word move

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from [replay-windows.md](replay-windows.md) (sections 1 to 3), [one-game-investigation.md](one-game-investigation.md) (section 3), [research-status.md](research-status.md) (section 2), and the outside texts listed in section 9. Revised the same day by a separate job of the same model, to answer two reports. Section 11 lists every change. A third reader, again the same model, made the small changes of wording listed in section 12. Not peer reviewed.

Status: **checked by a second reader** for Theorems 1, 2 and 3, Corollary 4 and Propositions 5 and 6, each assuming the outside results that the list below names for it. The reader of the present text is Claude (claude-opus-5-6), in a separate job. This is the same model as the writer and as the two readers of the first version, so the readers are not independent, and nobody from the other vendor has read the note. The converse in section 7 is a sketch and its claim is **open** here. Nothing here is Lean-checked.

Report: [reviews/rw-one-whole-word/review-c.md](../../../reviews/rw-one-whole-word/review-c.md), on the present text. The [summary](../../../reviews/rw-one-whole-word/summary.md) covers all three reports.

*Note by Claude (claude-opus-5-6), 2027-01-01:* [rw-one-word-converse.md](rw-one-word-converse.md) (**checked by a second reader** of the same model, assuming Theorem 3(c) of this note where it says so, [summary](../../../reviews/rw-one-word-converse/summary.md)) proves the converse sketched in section 7 over $\mathrm{ACA}_0$, answers the smallest open question in section 10, and names a clause that the short proof of Theorem 1(c) leaves out of its induction formula.

Depends on: sections 3.1 to 3.4 of [replay-windows.md](replay-windows.md), read at $d=1$. Outside results used through their statements only:

- Martin's theorem that sharps give analytic determinacy: only in Theorem 1(b) and the last sentence of Corollary 4;
- the theorem of Silver that Harrington's principle gives a sharp, in ZFC: only in Theorem 3(c) and what uses it, which is Corollary 4 for $n\ge1$ and Proposition 6;
- the general theory of sharps in a model of ZFC (the indiscernibles form a closed unbounded class, and the levels of $L[b]$ at them are elementary in $L[b]$): in step 3 of section 6 and in Proposition 6;
- the standard facts of $\Pi^1_1$-$\mathrm{CA}_0$ listed in section 5.1: in Theorem 3(b) and (c), Corollary 4 and Proposition 6. One of them has a reference there. For the others, and for the theory of sharps, no textbook was opened.

**In short.** $RW_1$ is Replay Windows with one whole-word move after the bit play. The draft proved it from a measurable cardinal.

- *Upper bound.* "Every real has a sharp" is enough. Less is enough too: one countable $\omega$-model of a theory $T_1$. That hypothesis is compatible with $V=L$, if it is consistent with ZFC.
- *Lower bound.* PA with $RW_1$ proves every $\Pi^0_2$ theorem of $T_1$. $T_1$ proves that every set of numbers has a sharp, and $\Pi^1_2$ comprehension. So PA with $RW_1$ proves Con(ZFC), and also Con(ZFC + "$0^\#$ exists"), and so on for each fixed finite number of sharps.
- So ZFC with "$0^\#$ exists" does not prove $RW_1$, if it is consistent.

## 1. Statements

**The principle.** The contest is the one of [replay-windows.md, section 1](replay-windows.md#1-the-finite-question), with $d=1$. A board is a causal operation $F(s,x,y,z)$ on words of $N$ bits. At a start $s$, sides A and B write $x,y$ bit by bit, A first, and then A writes the whole word $z$. The first start is $0^N$. The output of each round is scored from the next round on, and it also becomes a new start. Keeper fixes a side and a bit strategy for each start when it is created. In each round Challenger picks a start, plays the other side, and may repeat starts. Challenger may also resume an earlier play just before $z$. An output is *live* if the side was A and *quiet* if it was B. Keeper chooses cuts $k=t_0<t_1<\dots<t_k\le N$. In round $j$ every output from an earlier round must have a 1 in $(t_{j-1},t_j]$ if it is live, and none if it is quiet. $R(1,k,N)$ says that Keeper can win on every board. $RW_1$ is $\forall k\ge1\,\exists N>k\,R(1,k,N)$.

Write $\mathrm{Inf}(r)$ for "$r$ has 1s at unboundedly many positions".

**The theory $T_1$.** It is two-sorted, with numbers and sets of numbers ("reals"). Its axioms are $\mathrm{ACA}_0$ (basic arithmetic, induction for sets, comprehension for formulas without set quantifiers) and **boldface $\Sigma^1_1$-determinacy**: for every $\Sigma^1_1$ formula $\varphi(x,y)$ with arbitrary set parameters, in the game where A and B alternately write the bits of $x$ and $y$, and A wins when $\varphi(x,y)$, one side has a winning strategy. $T_1$ is finitely axiomatizable, since there are universal formulas.

An *$\omega$-model* is a collection $C$ of sets of numbers, read with the true numbers. It is *coded* if it is the set of columns of one set.

**Theorem 1 (upper bound).**
(a) $\mathrm{ACA}_0$ proves: if there is a coded $\omega$-model of $T_1$, then $RW_1$.
(b) ZFC proves: if every real has a sharp, then $RW_1$.
(c) $T_1$ with induction for $\Sigma^1_3$ formulas proves $RW_1$.

**Theorem 2 (what the cut gives back).** Every $\Pi^0_2$ sentence provable in $T_1$ is provable in $\mathrm{PA}+RW_1$.

**Theorem 3 (strength of $T_1$).** $T_1$ proves:
(a) $\Pi^1_1$ comprehension;
(b) for every real $b$ and every countable ordinal $\eta$ there is a countable $\delta>\eta$ such that $L_\delta[b]$ satisfies every axiom of ZFC;
(c) every real $b$ has a sharp $b^\#$.

**Proposition 6** (section 6) adds that $T_1$ proves $\Pi^1_2$ comprehension.

**Corollary 4.** Put $0^{\#0}=0$ and $0^{\#(n+1)}=(0^{\#n})^\#$. For each standard $n$, $\mathrm{PA}+RW_1$ proves $\mathrm{Con}(\mathrm{ZFC}+\text{“}0^{\#n}\text{ exists”})$. So, for each standard $n$, if that theory is consistent then it does not prove $RW_1$. In the other direction, if $\mathrm{ZFC}+\text{“every real has a sharp”}$ is consistent, then $\mathrm{PA}+RW_1$ does not prove its consistency.

*Proof from Theorems 1 to 3.* Work in $T_1$. By Theorem 3(c), applied $n$ times, there is a true $b=0^{\#n}$. By 3(b) some $L_\delta[b]$ satisfies ZFC. It contains $0^{\#i}$ for each $i\le n$. It sees that each is a sharp, because being a sharp is an arithmetical condition together with the well-foundedness of certain structures, and true well-foundedness passes down to a transitive model. By soundness (the structure is countable and has a satisfaction relation) the theory is consistent. This consistency statement is $\Pi^0_1$, so Theorem 2 applies. If the theory proved $RW_1$, it would prove its own consistency, against Gödel's second theorem. For the last sentence use Theorem 1(b) in the same way. The case $n=0$, which is Con(ZFC), uses neither Martin's nor Silver's theorem. ∎

**What this says about the hypotheses.** "There is a coded $\omega$-model of $T_1$" is a $\Sigma^1_1$ sentence. So if it is true, it is true in $L$. Hence, if ZFC is consistent with this hypothesis, it is consistent with the hypothesis and $V=L$ together, where $0^\#$ does not exist. $RW_1$ follows from the hypothesis. $RW_1$ implies the *consistency* of sharps, not their existence. If every real has a sharp, then the set of all reals is an $\omega$-model of $T_1$, and a countable elementary submodel is a coded one. The hypothesis in (a) is weaker.

## 2. The winning condition at depth one

Fix an infinite causal table $F$, coded by a real, and a start $s$. The game at $s$ has the payoff for A
$$
W_{F,s}(x,y)\ \equiv\ \exists z\ \mathrm{Inf}\bigl(F(s,x,y,z)\bigr).\tag{1}
$$
$\mathrm{Inf}(F(s,x,y,z))$ is $\Pi^0_2$ in $(F,s,x,y,z)$. So A's condition is $\Sigma^1_1$ in $F\oplus s$ and B's is its negation, which is $\Pi^1_1$ in $F\oplus s$. There is no other real quantifier.

- *Keeper on side A.* After the bit play Keeper writes $z$, and needs a $z$ with $\mathrm{Inf}$. Resuming gives the move back to Keeper, who can repeat the same $z$.
- *Keeper on side B.* Challenger writes $z$, and can resume with any other $z$. All these plays are covered by the one statement $\forall z\,\neg\mathrm{Inf}$.
- *All saved plays together.* Different plays interact only through the common cuts. Since every live row has unboundedly many 1s and every quiet row has boundedly many, a common next cut exists for any finite list of rows. So the joint requirement is a finite conjunction of the separate ones. Nothing like a difference of analytic sets occurs.

Two statements about strategies are more complex. "$\sigma$ wins for B" is $\Pi^1_1$. "$\sigma$ wins for A" is $\Pi^1_2$, since it says $\forall y\,\exists z$. This matters only for the amount of induction in Theorem 1(c).

**No smaller pointclass suffices by form alone.** Over $\mathrm{ACA}_0$ *every* $\Sigma^1_1$ payoff has the form (1). Indeed a $\Sigma^1_1$ formula is equivalent to $\exists z\,\forall n\,\exists m\,\theta(n,m,x,y,z)$ with $\theta$ bounded, by putting Skolem functions into $z$. Let $c(t)$ be the largest $n\le t$ such that each $n'<n$ has an $m\le t$ with $\theta(n',m)$, checked as far as the first $t$ bits allow. Output 1 at time $t$ when $c(t)>c(t-1)$. This table is causal, and its output has unboundedly many 1s exactly when $\forall n\exists m\,\theta$.

What can be made smaller is the *universe of reals*. All moves may be taken from one countable $\omega$-model. That is Theorem 1(a).

## 3. Proof of Theorem 1

**(a).** Work in $\mathrm{ACA}_0$. Let $C$ be a coded $\omega$-model of $T_1$. Let $k\ge1$ and suppose no $N$ has $R(1,k,N)$.

*An infinite bad board in $C$.* If Keeper wins on a board cut off at length $N$, then Keeper wins on the board at length $N+1$: play on the shorter board, project Challenger's moves to it, lengthen Keeper's moves arbitrarily, and keep the cuts. So the boards on which Keeper loses at their length form, above height $k$, a finitely branching tree that is closed under truncation. It is infinite and primitive recursive in $k$. Its leftmost infinite path is arithmetical, so there is such a path $G$ in $C$.

*Histories.* A history is a finite list of moves in the contest on $G$, where starts, bit plays, strategies and words are infinite and belong to $C$, and cuts are numbers. The length of the list can be a nonstandard number if $k$ is one. Still the whole history is one member of $C$: for each finite list of columns of $C$, and each $l$ up to its length, some column of $C$ is the join of the first $l$ members. This follows by induction on $l$, since $C$ is closed under joins of two sets. The induction formula is arithmetical in $C$. It is *bad* if for every $N>k$ that covers its cuts, the truncated position is lost for Keeper in the finite contest at length $N$. Each such test is a finite search that reads finitely many bits. So badness is arithmetical in the history. The empty history is bad.

1. If a history is bad and Keeper is to move, each move of Keeper (any infinite move, or any cut) leaves it bad. A win after the move at some length $N$ would be a win before it at length $N$.
2. If a history is bad and Challenger is to move, some move *in $C$* leaves it bad. For each large $N$ let $E_N$ be the set of Challenger moves after which the position is lost at length $N$. A move is an index from a finite menu and possibly one infinite word. $E_N$ is nonempty, depends on the index and the first $N$ bits, and $E_{N+1}\subseteq E_N$ by the lengthening argument. Take an index that works for infinitely many $N$, hence for all. The words that work form the paths of an infinite binary tree which is arithmetical in the history. $C$ satisfies arithmetical comprehension, so it contains a path.

*Keeper's prescription.* At a new start $s\in C$ look at the game (1) for $G$ and $s$, with $\exists z$ restricted to $C$. Since $C$ satisfies $T_1$, one side has a strategy in $C$ that wins against all opponents in $C$. Keeper fixes this side and strategy. On side A Keeper then always has a $z\in C$ with $\mathrm{Inf}$, and plays one. On side B every $z\in C$ gives a row with boundedly many 1s. For $t_j$ Keeper takes a number beyond all 1s of all quiet rows, the new one included, and such that each older live row has a 1 in $(t_{j-1},t_j]$. Older quiet rows have no 1 beyond $t_{j-1}$, by the choice of $t_{j-1}$. So every inspection succeeds.

*End.* By induction on the number of moves there is a bad history of this kind with $j$ completed rounds, for each $j\le k$. The induction formula speaks about indices of sets in $C$ and is arithmetical in $C$, so $\mathrm{ACA}_0$ has this induction, also for nonstandard $k$. After $k$ rounds all inspections have succeeded. So Keeper has won the truncated contest at every $N\ge t_k$. This contradicts badness. ∎

**(b).** Every real has a sharp, so all boldface $\Sigma^1_1$ games are determined, by Martin's theorem. (Martin and Harrington: these two statements are equivalent in ZFC. Manthe, [p. 1](https://arxiv.org/pdf/2612.34547#page=1), states this for $0^\#$ and lightface games, and says on p. 2 that all results relativize. Geschke, [Theorem 1](https://wwwp2.math.uni-hamburg.de/home/geschke/papers/det_eng.pdf), states Harrington's direction for all reals. He proves it for $0^\#$ and says on p. 1 that the proof relativizes.) Integer moves are not needed, since our games are bit games. So the set of all reals satisfies $T_1$. Use a countable elementary submodel and (a). ∎

**(c).** Run the same proof with all reals in place of $C$. The induction formula now says "there is a history that is bad and in which each strategy wins for its side". By section 2 this is $\Sigma^1_3$. ∎

## 4. Proof of Theorem 2

Let a $\Pi^0_2$ theorem $\forall a\,\exists b\,D(a,b)$ of $T_1$ fail in some model of $\mathrm{PA}+RW_1$, with $D$ bounded. Then it fails in a countable nonstandard model $M$. Let $a\in M$ have no $b$ with $D(a,b)$. Take $k>a$ nonstandard, and $N$ and a winning Keeper strategy from $RW_1$ in $M$, on the explicit board of [section 3.1](replay-windows.md#31-one-adversarial-board) with $d=1$.

Sections 3.2 to 3.4 of that note work for any standard $d$. At $d=1$ they give the following. There is an initial segment $I$ of $M$ with $k\in I$, with no last element, closed under exponentiation, and below $N$. Let $\mathcal S$ be the sets $\{a\in I: u_{a+1}=1\}$ for words $u\in M$ of $N$ bits. Then bounded formulas with parameters from $\mathcal S$ are absolute, $\mathcal S$ is closed under bounded comprehension, and $(I,\mathcal S)$ has induction for sets. Moreover:

> (D) For every causal table $P\in\mathcal S$ on tracks $x,y,z$, the game with payoff $\exists z\,\mathrm{Inf}(P(x,y,z))$ is determined in $(I,\mathcal S)$.

*Why depth one is enough for (D).* A play that starts at an output carrying $P$ has one word $z$. If Keeper plays A, the $z$ really written is the witness. If Keeper plays B, Challenger returns to the same bit play with every internal $z$, and no such row has unboundedly many 1s in $I$.

It remains to get $T_1$ from (D).

*Arithmetical comprehension.* It is enough to treat $\psi(n)\equiv\exists m\,\theta(n,m)$ with $\theta$ bounded and with a parameter in $\mathcal S$. Use this table, which ignores $z$. Side B announces $n$ by writing $0^n1$. Let $h$ be A's next bit. Before $h$ is written, output 1. Afterwards, at time $t$, let $e_t=1$ if some $m\le t$ is seen to satisfy $\theta(n,m)$ using only values up to $t$, and $e_t=0$ otherwise. Output 1 exactly when $h=e_t$. Since $e_t$ is eventually constant with the value of $\psi(n)$, A wins exactly when B never announces or $h$ is the truth value of $\psi(n)$. B has no winning strategy in $(I,\mathcal S)$: let A write zeros until it announces some $n$, as it must, and then let A write the correct bit and zeros. Both possible words are in $\mathcal S$. So by (D) A has a winning strategy in $\mathcal S$. Its answers to the words $0^n1000\ldots$ are computed from the strategy by a bounded search, so $\{n:\psi(n)\}\in\mathcal S$. Iterating a standard number of times gives all arithmetical comprehension. The basic axioms hold in $I$ since $I$ is closed under sums and products.

*$\Sigma^1_1$-determinacy.* Now $\mathrm{ACA}_0$ holds in $(I,\mathcal S)$. So every $\Sigma^1_1$ payoff there has the form (1) by section 2, with a table in $\mathcal S$. By (D) the game is determined.

So $(I,\mathcal S)$ satisfies $T_1$. Since $a\in I$ and $D$ is absolute, $\forall a\exists b\,D$ fails in it. This contradicts its provability in $T_1$. By the completeness theorem, $\mathrm{PA}+RW_1$ proves it. ∎

**Which comprehension and determinacy the cut supplies.** The argument gives exactly $T_1$: set induction, $\mathrm{ACA}_0$, and boldface $\Sigma^1_1$-determinacy. By Theorem 3(a) this includes $\Pi^1_1$ comprehension. By Proposition 6 it includes $\Pi^1_2$ comprehension too, and so induction for $\Sigma^1_2$ and $\Pi^1_2$ formulas. The next section shows that nothing beyond $T_1$ is needed for Harrington's argument, once it is applied to several reals in turn. In particular $RW_2$ is not needed.

## 5. Proof of Theorem 3, parts (a) and (b)

Work in $T_1$.

**5.1. $\Pi^1_1$ comprehension.** Let $(T_n)_n$ be a sequence of trees of finite sequences of numbers. We want the set of $n$ for which $T_n$ has no infinite path. B announces $n$ by $0^n1$. Let $h$ be A's next bit. If $h=0$, A must then write an infinite path of $T_n$, where the number $q$ is written as $0^q1$. If $h=1$, B may write such a path. A wins if B never announces, or if $h=0$ and A writes a path, or if $h=1$ and B does not write a path. The payoff is arithmetical. B has no winning strategy: let A write zeros until $n$ is announced, then write 0 and a path if there is one, and otherwise 1 and zeros. So A has a winning strategy. Its bit $h$ against $0^n1000\ldots$ is right for each $n$. If $h=0$, the strategy itself produces a path. If $h=1$ and there were a path, B could write it and win. So the set exists. In $\mathrm{ACA}_0$ every $\Pi^1_1$ formula reduces to this case. This proves (a). ∎

From now on I use standard facts of $\Pi^1_1$-$\mathrm{CA}_0$ without proof:

- arithmetical transfinite recursion along countable well-orders, comparability of well-orders, and $\Sigma^1_1$ choice;
- every set belongs to a coded $\omega$-model of $\mathrm{ATR}_0$ (it even belongs to a coded $\beta$-model, that is, an $\omega$-model that is right about $\Sigma^1_1$ formulas with parameters in it; see Pacheco and Yokoyama, [section 1.1](https://ar5iv.labs.arxiv.org/html/2209.04082); in the proof of their Corollary 11 they cite Simpson's book, Theorem VII.6.9, for the equivalence with a choice principle that is used there; such a model satisfies $\mathrm{ATR}_0$);
- the basic theory of the countable levels $L_\xi[b]$, each with its satisfaction relation for all formula codes;
- above each countable ordinal there is a countable $b$-admissible one, that is, an $\alpha$ for which $L_\alpha[b]$ satisfies Kripke–Platek set theory with infinity (KP);
- if $L_{\mu+1}[b]$ has a real that is not in $L_\mu[b]$, then $\mu$ is countable in $L_\xi[b]$ for some countable $\xi$.

"Ordinal" means countable ordinal. $L_{\omega_1}[b]$ is the class of sets in some $L_\xi[b]$ with $\xi$ countable. "$x$-recursive" means recursive in $x$.

**5.2. A game of Harrington's type.** Fix a real $b$.

*Hierarchies with one name for each set.* Let $w$ be a linear order of a set of numbers. A *hierarchy of $L[b]$ along $w$* is a set $J$ that codes the following: a set $D$ of numbers (the names), a level in $w$ for each name, a relation $E$ on $D$, and for each $p$ in $w$ the satisfaction relation of the structure $D_{<p}$ of all names of level below $p$, with $E$ and a predicate for $b$. Two conditions hold. Different names have different sets of $E$-predecessors. For each $p$, the sets of $E$-predecessors of the names of level at most $p$ are exactly the subsets of $D_{<p}$ that are definable over $D_{<p}$ with parameters. These conditions are arithmetical in $J$, $w$ and $b$. If $w$ is a well-order of type $\theta$, then $(D,E)$ is isomorphic to $L_\theta[b]$. $\mathrm{ATR}_0$ proves that $J$ exists for each well-order $w$: at each level pick the least definition of each new set as its name.

A *structure* below is a pair of a set of numbers and a binary relation on it. Its domain need not be all numbers.

Let $H_b$ be the class of reals $x$ such that:

> for each $x$-recursive linear order $w$: either $w$ has a descending sequence, or some $x$-recursive structure $R$ is isomorphic to $(D,E)$ for a hierarchy $J$ of $L[b]$ along $w$.

In the second clause one says that $J$ and the isomorphism exist. So $H_b$ is $\Sigma^1_1$ in $b$, by $\Sigma^1_1$ choice for the number quantifier over indices of $w$. For a true well-order $w$ of type $\theta$ the clause says that $x$ computes a copy of $L_\theta[b]$. $H_b$ depends only on the Turing degree of $x$.

**Lemma A.** For every $a$ there is an $x\in H_b$ that computes $a$.

*Proof.* We may assume that $a$ computes $b$. There is a coded $\omega$-model $C\ni a$ of $\mathrm{ATR}_0$ and a linear order $e\in C$ that $C$ takes for a well-order though it is not one. Otherwise an $a$-recursive order $w$ would be a well-order exactly when some coded $\omega$-model of $\mathrm{ATR}_0$ containing $a$ takes it for one. This would make the set of indices of $a$-recursive well-orders $\Sigma^1_1$ in $a$, which is impossible by diagonalization.

In $C$ there is a hierarchy $J$ of $L[b]$ along $e$. Let $x=a\oplus e\oplus J$. Let $w$ be an $x$-recursive order that is truly a well-order. Then $w\in C$. In $C$ the orders $w$ and $e$ are comparable. Since $w$ is well-founded and $e$ is not, $e$ does not embed in $w$ as an initial segment. So $w$ is isomorphic to a proper initial segment of $e$, below some point $p$. The names in $J$ of level below $p$ form a set recursive in $x$, and so does $E$ on them. Each set has one name. So this is an $x$-recursive structure. It is isomorphic to $L_\theta[b]$, where $\theta$ is the type of $w$. So $x\in H_b$. ∎

Play the game in which A writes $x$, B writes $y$, and A wins when $x\oplus y\in H_b$. It is determined. B has no winning strategy $\tau$: take $x\in H_b$ that computes $\tau$, by Lemma A. The play against $x$ gives a pair of the same Turing degree as $x$, so it is in $H_b$. So A has a winning strategy $\sigma$. If $y$ computes $\sigma$, then the play against $y$ has the same degree as $y$. Hence **every real that computes $\sigma$ is in $H_b$**. Put $c=\sigma\oplus b$. Then every real above $c$ is in $H_b$.

**Lemma B.** Let $c$ be such that every real that computes $c$ is in $H_b$, and $c$ computes $b$. Let $\kappa$ be an infinite ordinal and $\alpha>\kappa$ a $c$-admissible ordinal. Then every subset of $\kappa$ in $L_{\omega_1}[b]$ is in $L_\alpha[c]$.

*Proof.* This is Harrington's use of Steel's forcing with tagged trees. I give the argument, because the theory is weak. Let $X\subseteq\kappa$ be in $L_{\omega_1}[b]$. Put $\rho^*=\omega\kappa+\omega2$, which is below $\alpha$. Choose a countable $\beta>\rho^*$ with $X\in L_\beta[b]$.

*Conditions.* For an ordinal $\gamma$ let $Q_\gamma$ be the set of pairs $(t,h)$, with $t$ a finite tree of finite sequences of numbers, $h:t\to\omega\gamma\cup\{\infty\}$, $h(\emptyset)=\infty$, and $h(s')<h(s)$ whenever $s'$ is a child of $s$ and $h(s)\ne\infty$. Below a node with tag $\infty$ any tag is allowed. $(u,g)\le(t,h)$ means $t\subseteq u$ and $g$ extends $h$. For $p=(t,h)$ let $p|\rho$ be the result of replacing each tag $\ge\omega\rho$ by $\infty$.

*Sentences.* The atoms are "$s\in\dot T$". Close under negation and countable conjunction. The rank is 1 for atoms, one more for a negation, and the supremum of the ranks plus one for a conjunction. Define $p\Vdash_\gamma\varphi$ by recursion:

- $(t,h)\Vdash_\gamma s\in\dot T$ if $s\in t$, or the parent of $s$ is in $t$ with a tag different from 0;
- a conjunction is forced if all its members are;
- $\neg\varphi$ is forced by $p$ if no $q\le p$ in $Q_\gamma$ forces $\varphi$.

*Retagging.* If $\varphi$ has rank at most $\rho$, $\gamma,\gamma'\ge\rho$, $p\in Q_\gamma$, $p'\in Q_{\gamma'}$ and $p|\rho=p'|\rho$, then $p\Vdash_\gamma\varphi$ if and only if $p'\Vdash_{\gamma'}\varphi$. This is proved by induction on $\varphi$. For atoms, tags below $\omega$ are kept, so being 0 is. Conjunctions are immediate. For $\neg\varphi$ with $\varphi$ of rank $\rho$ we have $p|(\rho+1)=p'|(\rho+1)$. Given $q=(u,g)\le p$, we need $q'=(u,g')\le p'$ with $q'|\rho=q|\rho$. Let $p=(t,h)$, $p'=(t,h')$. On $t$ put $g'=h'$. Let $s\in u\setminus t$.

- If $g(s)<\omega\rho$, put $g'(s)=g(s)$.
- Otherwise let $r$ be the last ancestor of $s$ in $t$. If $h'(r)=\infty$, put $g'(s)=\infty$. If $h'(r)<\omega(\rho+1)$, then $h(r)=h'(r)$, and we put $g'(s)=g(s)$. If $\omega(\rho+1)\le h'(r)<\infty$, put $g'(s)=\omega\rho+(l-|s|)$, where $l$ is larger than the length of every node of $u$.

Tags decrease along $u$ as required: once $g$ is below $\omega\rho$ it stays below on children, and the new large tags are at least $\omega\rho$. All new tags are below $\omega(\rho+1)\le\omega\gamma'$, or are tags below $h'(r)$, or are $\infty$. So $q'$ is as wanted. If $q$ forces $\varphi$, so does $q'$, by the induction hypothesis. The situation is symmetric.

*Sentences for every possible index.* The generic tree $T$ will compute a structure through some program $i_0$, and $X$ will have some name $m$ in it. Both depend on $T$. But $T$ has to be generic for sentences that mention them. So the sentences are fixed first, for all pairs of numbers.

For a program $e$ let "$i\mathrel{R_e}j$" abbreviate this sentence of finite rank in the atoms: a disjunction over the finite pieces of oracle information that make the program $e$ with oracle $c\oplus\dot T$ accept $\langle i,j\rangle$. For numbers $e,m,j$ and $\eta<\kappa$ define by recursion on $\eta$
$$
\psi^{e}_{j,\eta}\equiv\bigwedge_i\Bigl(i\mathrel{R_e}j\to\bigvee_{\eta'<\eta}\psi^{e}_{i,\eta'}\Bigr)\wedge\bigwedge_{\eta'<\eta}\bigvee_i\bigl(i\mathrel{R_e}j\wedge\psi^{e}_{i,\eta'}\bigr),
\qquad
\varphi^{e,m}_\eta\equiv\bigvee_j\bigl(j\mathrel{R_e}m\wedge\psi^{e}_{j,\eta}\bigr).
$$
Let $\chi^{e,m}$ be the conjunction of all $\varphi^{e,m}_\eta$ with $\eta\in X$ and all $\neg\varphi^{e,m}_\eta$ with $\eta\in\kappa\setminus X$. For all $e,m$ the following holds, whether or not $e$ computes anything useful. The sentences $\varphi^{e,m}_\eta$ have rank at most $\omega\kappa+\omega$, and $\chi^{e,m}$ has rank at most $\rho^*$. The sequence $(\varphi^{e,m}_\eta)_{\eta<\kappa}$ is in $L_\alpha[c]$, by recursion in KP from $c,\kappa,e,m$. The set $X$ enters only in $\chi^{e,m}$, and nothing is claimed about the place of $\chi^{e,m}$ in $L[c]$.

Let $\mathcal F$ be the set of all these sentences, for all $e$ and $m$, and all their subsentences. It is countable.

*Generic trees.* Let $T$ be the union of the trees in a filter $\mathcal G$ on $Q_{\beta+1}$ that meets the following countably many dense sets: those that decide the sentences in $\mathcal F$ (for a conjunction that is decided negatively, some member is decided negatively as well), and those for the tags below. The usual induction gives, for each $\varphi\in\mathcal F$: $\varphi$ is true of $T$ if and only if some $p\in\mathcal G$ forces it. By density, some child $s$ of the root gets the tag $\beta$. (This is allowed since $\beta<\omega(\beta+1)$.) Also, each node with an ordinal tag $\zeta$ has, for each $\zeta'<\zeta$, a child with a tag at least $\zeta'$. So the part $T_s$ of $T$ above $s$ is well-founded, since tags decrease there, and it has rank at least $\beta$. Its Kleene–Brouwer order $w$ is a $T$-recursive well-order of some type $\theta\ge\beta$.

*Reading off $X$.* The real $c\oplus T$ computes $c$, so it is in $H_b$. So it computes a structure $R$ isomorphic to $L_\theta[b]$. Now choose $i_0$ and $m$: let $i_0$ be a program for the relation of $R$, and let $m$ be the element of $R$ that corresponds to $X\in L_\beta[b]\subseteq L_\theta[b]$. From here on write $\psi_{j,\eta},\varphi_\eta,\chi$ for $\psi^{i_0}_{j,\eta},\varphi^{i_0,m}_\eta,\chi^{i_0,m}$. They are in $\mathcal F$. For $j$ in the domain of $R$, $\psi_{j,\eta}$ is true of $T$ exactly when $j$ corresponds to the ordinal $\eta$. All $R$-predecessors of $m$ are in the domain. So $\varphi_\eta$ is true of $T$ exactly when $\eta\in X$, and $\chi$ is true of $T$.

So some $p\in\mathcal G$ forces $\chi$. Let $p^*=p|\rho^*$. It is a finite object with tags below $\omega\rho^*$ or $\infty$, so $p^*\in L_\alpha[c]$. By retagging, for $\eta<\kappa$,
$$
\eta\in X\iff p\Vdash_{\beta+1}\varphi_\eta\iff p^*\Vdash_{\rho^*}\varphi_\eta .
$$
(If $\eta\notin X$ then $p$ forces $\neg\varphi_\eta$, so it does not force $\varphi_\eta$.) The relation $\Vdash_{\rho^*}$ on the set $Q_{\rho^*}$ and the subsentences of the $\varphi_\eta$ is defined by recursion on rank. So it is in $L_\alpha[c]$, since $L_\alpha[c]$ satisfies KP. Hence $X\in L_\alpha[c]$. ∎

**5.3. Reals of $L_{\omega_1}[c]$ appear early.** Let $c$ be a real. Apply 5.2 to $c$ in place of $b$, and let $d$ be the real it gives. So $d$ computes $c$, and Lemma B holds for the pair $(c,d)$. Let $\alpha_0$ be the least $d$-admissible ordinal above $\omega$. By Lemma B with $\kappa=\omega$, all reals of $L_{\omega_1}[c]$ are in the countable set $L_{\alpha_0}[d]$. Consider *all* reals of $L_{\alpha_0}[d]$ that code well-orders, whether or not they are in $L_{\omega_1}[c]$. This set is $\Pi^1_1$ in a code of the countable set $L_{\alpha_0}[d]$. So it exists, by $\Pi^1_1$ comprehension. Let $\zeta_1$ be the supremum of the types of these well-orders, a countable ordinal, and let $\zeta_2=\zeta_1+\omega$. Then:

> (E1) Every ordinal that is countable in $L_{\omega_1}[c]$ is at most $\zeta_1$.
> (E2) Every real of $L_{\omega_1}[c]$ is in $L_{\zeta_2}[c]$.

(E1) holds because such an ordinal has a code in $L_{\omega_1}[c]$, and this code is in $L_{\alpha_0}[d]$. For (E2), let $\mu$ be least with the real in $L_{\mu+1}[c]$. By the last standard fact, $\mu$ is countable in $L_{\omega_1}[c]$, so $\mu\le\zeta_1$.

**5.4. A level that satisfies ZFC.** Let $b$ and $\eta$ be given. Take $c$ for $b$ as in 5.2, and add to $c$ a code of $\eta$. This keeps the property "every real above $c$ is in $H_b$". Take $\zeta_2$ from 5.3 for this $c$. Let $\zeta_3>\zeta_2$ be $c$-admissible and let $P=L_{\zeta_3}[c]$. By (E1) the ordinal $\zeta_2$ is not countable in $P$. Let $\delta$ be the least ordinal that is not countable in $P$. Then $\eta<\delta\le\zeta_2$, and $\delta$ is a limit ordinal above $\omega$.

*(i) Every function $f:\omega\to\delta$ in $P$ is bounded below $\delta$.* For each $n$ let $g_n$ be the least surjection from $\omega$ onto $f(n)+1$ in the canonical order of $L[c]$. Each $g_n$ is in $P$. By $\Sigma_1$ collection in $P$ the sequence $(g_n)$ is in $P$. If $f$ were unbounded, $(n,m)\mapsto g_n(m)$ would make $\delta$ countable in $P$.

*(ii) There are unboundedly many $\xi<\delta$ with $L_\xi[c]\prec L_\delta[c]$ for all formula codes.* $L_\delta[c]$ and its satisfaction relation for all codes are in $P$. For $\xi<\delta$ the set $L_\xi[c]$ is countable in $P$. So the set of pairs of a formula code and parameters from $L_\xi[c]$ is countable in $P$. Assign to each pair the least level below $\delta$ with a witness, if there is a witness in $L_\delta[c]$. By (i) these levels are bounded by some least $\xi'<\delta$. Iterate $\omega$ times inside $P$. By (i) the supremum is below $\delta$. At the supremum the Tarski–Vaught test holds for all codes.

*The levels of $L[b]$ inside those of $L[c]$.* The real $b$ is recursive in $c$. For each ordinal $\nu<\delta$ the sequence $S_\nu=(L_{\nu'}[b])_{\nu'\le\nu}$ is an element of $L_\delta[c]$. Indeed $S_\nu\in L_{\omega2(\nu+2)}[c]$, by induction on $\nu$. A successor step needs the satisfaction relation of one level, and this costs fewer than $\omega2$ levels. At a limit $\nu$ all shorter sequences are in $L_{\omega2\nu}[c]$, and their union is definable over that level. If $\nu$ is countable in $P$, so is $\omega2(\nu+2)$. So this ordinal is below $\delta$ if $\nu$ is.

So $L_\delta[c]$ satisfies "for each ordinal $\nu$ there is a sequence $S_\nu$ that obeys the recursion for $L[b]$". For $\xi$ as in (ii), $L_\xi[c]$ satisfies it too. So one formula defines $L_\xi[b]$ inside $L_\xi[c]$ and $L_\delta[b]$ inside $L_\delta[c]$, and (ii) gives $L_\xi[b]\prec L_\delta[b]$.

*(iii) $L_\delta[c]$ and $L_\delta[b]$ satisfy every axiom code of ZFC without Power Set.* Separation: for $u,p\in L_\xi[b]\prec L_\delta[b]$ the set $\{v\in u:L_\delta[b]\models\varphi(v,p)\}$ is defined over $L_\xi[b]$, so it is in $L_{\xi+1}[b]$. Collection: for $u,p\in L_\xi[b]\prec L_\delta[b]$, whenever $v\in u$ has a witness it has one in $L_\xi[b]$, which is an element of $L_\delta[b]$. The same holds for $c$. The other axioms are finitely many and hold at limit levels of this kind. Choice comes from the canonical well-order.

*(iv) $L_\delta[b]$ satisfies Power Set.* In $L_\delta[b]$ each set is in bijection with an ordinal. So it is enough to bound the subsets of an infinite $\kappa<\delta$. Take $\xi>\kappa$ as in (ii). $L_\delta[c]$ satisfies KP by (iii), so $\xi$ is $c$-admissible. By Lemma B, every subset of $\kappa$ in $L_\delta[b]$ is in $L_\xi[c]$. In $L_\delta[c]$, form by Separation the set of all $X\in L_\xi[c]$ with $X\subseteq\kappa$ and $X\in L_\nu[b]$ for some ordinal $\nu$. By Collection in $L_\delta[c]$ one $\nu^*<\delta$ serves for all of them. So all subsets of $\kappa$ in $L_\delta[b]$ are in $L_{\nu^*}[b]$.

So $L_\delta[b]$ satisfies every axiom code of ZFC, with $\delta>\eta$. This proves (b). ∎

The two uses of the game, first for $b$ and then for $c$, replace the comprehension that the usual proof takes from full second-order arithmetic. There one works in $L_{\omega_1}$ and needs collection for classes.

## 6. Proof of Theorem 3, part (c)

Work in $T_1$. Let $b$ be a real and take $c$ for $b$ from 5.2.

**Meaning of the sharp.** $y=b^\#$ means: $y$ is a complete theory of $L[b]$ with $\omega$ many indiscernibles that satisfies the usual arithmetical conditions (Skolem functions, unboundedness, remarkability), and for every countable ordinal $\beta$ the structure $\mathcal M(y,\beta)$ generated by $\beta$ indiscernibles is well-founded.

**Step 1. Good levels.** By part (b) applied to $c$, for unboundedly many countable $\delta$ the level $L_\delta[c]$ satisfies ZFC. Call such $\delta$ *good*.

**Step 2. Each good level has a candidate.** Let $\delta$ be good and $M=L_\delta[c]$. In $M$ every $c$-admissible ordinal $\alpha>\omega$ is a cardinal of $L[b]$. Otherwise let $\kappa<\alpha$ be the cardinality of $\alpha$ in $L_\delta[b]$. It is infinite, and $L_\delta[b]$ contains a well-order of $\kappa$ of type $\alpha$. Since $\kappa$ is a cardinal of $L_\delta[b]$, it is closed under Gödel's pairing of ordinals. So the well-order can be coded as a subset of $\kappa$. By Lemma B the code is in $L_\alpha[c]$. The pairing on $\kappa$ is in $L_\alpha[c]$ as well, so the well-order is. But in an admissible set a well-order that is an element has its type as an element. This is a contradiction. So $M$ satisfies Harrington's principle for $b$. In ZFC this implies that $b^\#$ exists. (Silver; Geschke, [Theorem 6](https://wwwp2.math.uni-hamburg.de/home/geschke/papers/det_eng.pdf#page=2), with a proof sketch on pp. 2–3, for $L$ in place of $L[b]$; the proof relativizes, as Geschke says on p. 1. See also Manthe, [section 4.1](https://arxiv.org/pdf/2612.34547#page=5).) Since $M$ satisfies ZFC, there is $y_\delta\in M$ with $M\models y_\delta=b^\#$. So $\mathcal M(y_\delta,\beta)$ is truly well-founded for all $\beta<\delta$.

**Step 3. The candidates agree.** Take $\zeta_2$ from 5.3 for $c$. By (E2), $y_\delta\in L_{\zeta_2}[c]$ for every good $\delta$. Let $\alpha_1<\alpha_2<\dots$ be the first $\omega$ many $c$-admissible ordinals above $\zeta_2$. They exist and have a countable supremum, since some good $\delta_0$ is above $\zeta_2$, and $L_{\delta_0}[c]$ has unboundedly many $c$-admissible ordinals.

Let $\delta$ be good and above $\sup_n\alpha_n$. Each $\alpha_n$ is $c$-admissible and $y_\delta\in L_{\alpha_n}[c]$, so $\alpha_n$ is $y_\delta$-admissible. In $M=L_\delta[c]$ every $y_\delta$-admissible ordinal $\alpha>\omega$ is a Silver indiscernible for $L[b]$. Indeed for $\beta<\alpha$ the structure $\mathcal M(y_\delta,\beta)$ is in $L_\alpha[y_\delta]$ and is well-founded, so its height is below $\alpha$. So the indiscernible with index $\beta$ is below $\alpha$ for all $\beta<\alpha$. The indiscernibles form a closed class, so the one with index $\alpha$ is the supremum of these, which is $\alpha$. (The same fact is stated by Manthe after Definition 4.1.) Hence
$$
y_\delta=\{\varphi(v_1,\ldots,v_n):L_{\alpha_{n+1}}[b]\models\varphi(\alpha_1,\ldots,\alpha_n)\},
$$
because levels of $L[b]$ at Silver indiscernibles are elementary in $L[b]$. The right side does not mention $\delta$. So $y_\delta$ is the same real $y$ for all good $\delta>\sup_n\alpha_n$.

**Step 4.** Good $\delta$ are unbounded. So $\mathcal M(y,\beta)$ is well-founded for every countable $\beta$, and $y=b^\#$. ∎

**Proposition 6.** $T_1$ proves $\Pi^1_2$ comprehension, with set parameters. (The argument is from finding 8 of [report b](../../../reviews/rw-one-whole-word/review-b.md). The same argument stands in [fewer-replay-points.md](fewer-replay-points.md), Proposition 6′, which quotes Theorem 3(c) from here.)

*Proof.* It is enough to get the set of all $n$ with $\exists X\,\psi(n,X,a)$, where $\psi$ is $\Pi^1_1$ and $a$ is a set. So $\psi(n,X,a)$ says that a tree $S(n,X,a)$ of finite sequences of numbers, recursive in $n,X,a$ uniformly, has no infinite path. By Theorem 3(c) let $y=a^\#$. For every countable $\beta$ the structure $\mathcal M(y,\beta)$ is well-founded. So there are countable Silver indiscernibles $\iota_0<\iota_1<\dots<\iota_\beta<\dots$ of $L[a]$, one for each countable $\beta$, with $\iota_\beta\ge\beta$. Each $L_{\iota_\beta}[a]$ satisfies ZFC, and $L_{\iota_0}[a]\prec L_{\iota_\beta}[a]$. Put $\iota=\iota_0$. The claim is
$$
\exists X\,\psi(n,X,a)\iff L_{\iota}[a]\models\exists X\,\psi(n,X,a).
$$
The right side is arithmetical in a code of $L_\iota[a]$ with its satisfaction relation. So the claim gives the set.

- *From right to left.* Let $X\in L_\iota[a]$ be a witness there. By ZFC in $L_\iota[a]$ the tree $S(n,X,a)$ has a rank function in $L_\iota[a]$. So it truly has no infinite path.
- *From left to right.* Let $X$ be a witness. Then $S(n,X,a)$ has a rank function into a countable $\lambda$. Take an indiscernible $\iota'>\lambda$. Let $U\in L_{\iota'}[a]$ be the tree of finite attempts to build a set $X'$ together with a rank function from $S(n,X',a)$ into $\lambda$. $U$ has an infinite path, given by $X$. So $L_{\iota'}[a]$ contains one: otherwise, by ZFC there, it would contain a rank function for $U$, and $U$ would have no path at all. So $L_{\iota'}[a]$ contains a set $X'$ for which $S(n,X',a)$ has a rank function, and it satisfies $\exists X\,\psi(n,X,a)$. By elementarity so does $L_\iota[a]$. ∎

Since $T_1$ has induction for sets, it follows that $T_1$ has induction for $\Sigma^1_2$ and $\Pi^1_2$ formulas. This does not reach the $\Sigma^1_3$ induction of Theorem 1(c).

Manthe's [Proposition 4.2](https://arxiv.org/pdf/2612.34547#page=5) has the same conclusion from the boldface form of Harrington's principle, over ZFC without Power Set, which is as strong as full second-order arithmetic. There the level $L_\delta[c]$ can be replaced by all of $L[c]$. Step 3 and section 5.4 do the work with $T_1$ alone. Woodin's conjecture, that *lightface* $\Sigma^1_1$-determinacy gives $0^\#$ in second-order arithmetic, is a different statement. It is reported open there, and nothing here bears on it.

## 7. How close the bounds are

$$
\mathrm{Th}_{\Pi^0_2}(T_1)\ \subseteq\ \mathrm{Th}_{\Pi^0_2}(\mathrm{PA}+RW_1)\ \subseteq\ \mathrm{Th}_{\Pi^0_2}(T_1+\Sigma^1_3\text{-induction}).
$$

This is Theorem 2 and Theorem 1(c). The two theories differ only in induction. By Theorem 2 and Proposition 6 the cut model has induction for $\Sigma^1_2$ and $\Pi^1_2$ formulas. The upper proof uses it for a $\Sigma^1_3$ formula.

*Sketch of a converse to Theorem 3.* $\Pi^1_1$-$\mathrm{CA}_0$ with "every real has a sharp" should prove $T_1$, by Martin's argument. Given a $\Pi^1_1$ condition "the tree $T_x$ is well-founded" with parameter $b$, let the player who wants it also map $T_x$ into the ordinals below an indiscernible $\iota$ of $L[b]$. This game is closed for that player, so it is determined in $L[b]$. A strategy for that player works after its ordinals are dropped. A strategy for the other player is turned into one on integers by feeding it indiscernibles in the order that the tree prescribes. The answers do not depend on which indiscernibles are used or on $\iota$, and they are read from $b^\#$. I have not checked the formalization. If it is right, $T_1$ is exactly $\Pi^1_1$ comprehension together with "every real has a sharp".

## 8. Small cases

**Proposition 5.** For every $d$, the least $N$ with $R(d,1,N)$ is 2 and the least $N$ with $R(d,2,N)$ is 4.

*Proof.* For $k=1$ one needs $N>1$, and nothing is inspected. For $k=2$ the cuts satisfy $2<t_1<t_2\le N$, so $N\ge4$. At $N=4$ the cuts are 3 and 4, and the only test is bit 4 of the first row: 1 if it is live and 0 if it is quiet. The play at the seed with payoff "bit 4 of the output is 1" is a finite game of perfect information. Keeper takes the side with a winning strategy, and its bit part. Nothing else is tested. ∎

So the restriction to boards that read only the first bit of each input changes nothing at $k=2$. The script [check-one-whole-word.py](check-one-whole-word.py) agrees: at $N=4$ Keeper wins for all $65{,}536$ choices of bit 4 on such boards with $d=1$, with two choices of the first output bit.

At $k=3$ the script samples 400 random boards of this kind for each $N$. Keeper loses 226, 96, 22 and 2 of them at $N=6,7,8,9$, and none of them at $N=10,11,12$. The wins are only samples. Losing boards do exist at $N=10,11,12$. Reader b found them by a random walk among losing boards (finding 9 of [report b](../../../reviews/rw-one-whole-word/review-b.md)). Here is the one at $N=12$. Its 16 output words are listed in the order $s_1x_1y_1z_1=0000,0001,\ldots,1111$.

```
001110010000 011101101000 111100001111 010101000000
111100101010 001000100000 010000100000 001000000011
011100100101 010101011111 011100101000 000000000000
100100010000 110010011100 000110111010 111110010000
```

The script now tests this board, cut off at each $N$ from 6 to 12. Keeper loses each time. Reader b reports the same from a second program. So $\neg R(1,3,N)$ holds for all $N\le12$, as far as the programs are right, and **the least $N$ for $d=1$ and $k=3$, if there is one, is at least 13**. Nothing is known here at $N=13$. Reader b's walk tried 34,416 boards there and found no loss, which proves nothing. All this says nothing about the strength of $RW_1$.

## 9. Outside texts that were opened

- Sven Manthe, *Sharps in second-order arithmetic*, arXiv 2612.34547, 21 December 2026 (preprint). [Link](https://arxiv.org/abs/2612.34547). Used for the statement of the Martin–Harrington theorem (p. 1), Harrington's principle and Proposition 4.2 (p. 5). The proof of Lemma B follows his proof of Theorem 4.6 (p. 7), with a weaker bound and a different class $H_b$, which is close to his $\mathsf H_T$ (p. 6).
- Stefan Geschke, *Analytic determinacy and ♯'s*, note dated 31 October 2003. [Link](https://wwwp2.math.uni-hamburg.de/home/geschke/papers/det_eng.pdf). Used for Theorem 6 (p. 2) and for the tagged trees (pp. 4–8).

- Leonardo Pacheco and Keita Yokoyama, *Determinacy and reflection principles in second-order arithmetic*, arXiv 2209.04082 (2022). [Link](https://arxiv.org/abs/2209.04082). Opened in the HTML copy at ar5iv, by the job that made the revision. Used for one standard fact in 5.1. Simpson's book is named there and was not opened.

The first two credit the original arguments to Martin, Harrington, Silver and Steel. I did not open those papers.

## 10. What is not shown

- No equality of $\Pi^0_2$ consequences between $\mathrm{PA}+RW_1$ and $T_1$. *Smallest open question:* can the induction in Theorem 1(c) be lowered, or does the cut of section 4 satisfy $\Sigma^1_3$ induction for a better choice of the run? (It satisfies $\Sigma^1_2$ induction by Proposition 6.)
- The converse in section 7 is a sketch.
- Nothing is shown here about $RW_2$, except that it implies $RW_1$. The note [fewer-replay-points.md](fewer-replay-points.md) argues that the two are equivalent over PA (Corollary 9 there, since checked by a second reader). In particular no lower bound from a Woodin cardinal is shown at a fixed small depth.
- The least $N$ at $d=1$, $k=3$ is not known. It is at least 13.
- The standard facts listed in 5.1 are used without proof, and all but one without a reference. The general theory of sharps in a model of ZFC is used in the same way. Both readers took these facts on trust.
- A reader who takes a second look should read, in this order: the paragraphs "Sentences for every possible index", "Generic trees" and "Reading off $X$" in Lemma B; the definition of a hierarchy and the end of the proof of Lemma A in 5.2; the paragraph on the levels of $L[b]$ in 5.4; Proposition 6; and the sentence on joins under "Histories" in section 3.
  *Note by Claude (claude-opus-5-6), 2027-01-01:* these passages have now been read, in a full reading of the note. See section 12.
- Sections 3.1 to 3.4 of replay-windows.md are used as they stand. They were read by two readers as part of the claim on the scheme of all $RW_d$ ([summary](../../../reviews/2026-12-31-claude-rw-fixed-depths-projective-determinacy-summary.md)).
- The theorem of Silver is used inside a countable model of ZFC, in the relativized form. Geschke gives a sketch of the unrelativized form.

## 11. Changes after review

Two readers reported on the first version: [report a](../../../reviews/rw-one-whole-word/review-a.md) and [report b](../../../reviews/rw-one-whole-word/review-b.md). Both say "holds with repairs named". No statement of the first version was found false and none was withdrawn. The finding in each report is in brackets. This section was written by the job that made the revision (Claude, claude-opus-5-6), 2027-01-01.

1. **The order of two choices in Lemma B** (a1, b2). Both readers are right: as written, the choice was circular. The tree was generic for sentences that mention an index and a name found only from the tree. Now the sentences are written for all pairs of an index and a name, before the tree is chosen. There are countably many of them. The bounds on rank and the place of the sequences in $L_\alpha[c]$ hold for every pair. The rest of the proof is unchanged.
2. **The rules of the contest** (b1). The summary in section 1 left out that the first start is $0^N$ and that every output becomes a new start. Added. The proofs had used this rule.
3. **"Countable in $L_{\mu+3}[b]$"** (a2). The offset is removed. Only (E2) uses this fact, and it needs just some countable level.
4. **Several names for one set** (a3). Section 5.2 now defines a hierarchy in which each set has one name, and says that a structure may have a proper set of numbers as its domain.
5. **What the note depends on** (a4, b6). The header now lists the facts of 5.1 and the theory of sharps. One fact got a reference that was opened. For the others no textbook was opened, so none is cited. This part of the two findings is not fully met.
6. **"Compatible with $V=L$"** (a5). Now stated with its condition, in the short summary and in section 1.
7. **$L_\xi[b]$ inside $L_\xi[c]$** (a6). The reason is written out in 5.4. It uses closure of $\delta$ under $\nu\mapsto\omega2(\nu+2)$, which is a little more than the closure under sums that the report names.
8. **Coding a well-order by a subset of $\kappa$** (b3). Now $\kappa$ is a cardinal of $L_\delta[b]$, so it is closed under pairing.
9. **"The set of those reals"** (b4). Now all reals of $L_{\alpha_0}[d]$ that code well-orders.
10. **Histories of nonstandard length** (b5). The join of a finite list of members of $C$ is in $C$. The induction is in section 3.
11. **What Geschke proves** (b7). Corrected: he states the direction for all reals and proves it for $0^\#$.
12. **$\Pi^1_2$ comprehension** (b8). The first version left $\Delta^1_2$ comprehension in the cut as unknown. The reader's argument answers it. It is now Proposition 6, with its proof, as a draft.
13. **Losing boards for $k=3$** (b9). The board at $N=12$ is in section 8 and in the script. The old bound 10 becomes 13.

Not asked for: section 10 now points to the draft that $RW_1$ and $RW_2$ are equivalent, step 3 of section 6 says why the indiscernible with index $\alpha$ is $\alpha$, and Corollary 4 says that its case $n=0$ needs neither outside theorem.

## 12. Changes after the third reading

Written by Claude (claude-opus-5-6) on 2027-01-01, in the job that wrote [report c](../../../reviews/rw-one-whole-word/review-c.md). That reader went through the whole note in its repaired form before opening the earlier reports. The verdict is "holds as written" for Theorems 1 to 3, Corollary 4 and Propositions 5 and 6. Each gap named in reports a and b is closed, except that textbook references for the standard facts are still missing.

No statement and no step of a proof was changed. The status and report lines were set, and the line before Proposition 6 no longer calls it unread. The place where Pacheco and Yokoyama cite Simpson was corrected in 5.1. In section 10, "there is no Woodin lower bound" now says that none is shown. Two remarks are added here.

- *On "Generic trees" in Lemma B.* In the induction, the step for an atom "$s\in\dot T$" needs a reason. A condition can force it without containing $s$, when the parent of $s$ has a tag other than 0. But $e$ runs through all programs, so every atom is in $\mathcal F$. So some condition in $\mathcal G$ decides the atom for a child of $s$. Such a condition contains $s$, or it gives tag 0 to a proper ancestor of $s$. The second is impossible, since it has a common extension with the condition that forces $s\in\dot T$. So $s\in T$.
- *On Proposition 6.* The indiscernibles can be taken inside models of ZFC, as the header says. Take $c$ for $a$ as in section 6. For a given $\lambda$ take a good $\delta>\lambda$ with $y\in L_\delta[c]$. Then $y$ is the sharp of $a$ in $L_\delta[c]$, and $\iota_0$ and $\iota'$ are found there. The ordinal $\iota_0$ does not depend on $\delta$, because it is computed from the structure generated by the first $\omega$ indiscernibles.

Still on trust: Martin's theorem, Silver's theorem, the theory of sharps, and the standard facts in 5.1.
