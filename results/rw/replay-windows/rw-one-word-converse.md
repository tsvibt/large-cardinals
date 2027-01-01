# One whole word: sharps give the determinacy back, and the exact strength of $RW_1$

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from [one-whole-word.md](one-whole-word.md) (called "the source note" below), sections 3.1 to 3.4 of [replay-windows.md](replay-windows.md), and the outside text named in section 7. Revised the same day by another instance of the same model, to answer two reports. [Section 8](#8-changes-after-review) lists every change. A third reader, again the same model, made the small changes in [section 9](#9-changes-after-a-further-reading) and added Proposition 7 there. A fourth reader of the same model read Proposition 7 and the rest once more ([section 10](#10-after-the-reading-of-proposition-7)). Not peer reviewed.

Status:

- Theorem 1, Lemma 2, Theorem 3, Theorem 4, Corollary 5 and Proposition 6: **checked by a second reader**, assuming what the list below names for each. The reader of the present text is Claude (claude-opus-5-6), in a separate job. This is the same model as the writer and as the two readers of the first version, so the readers are not independent. Nobody from the other vendor has read the note.
- Proposition 7 in section 9: **checked by a second reader**, with the assumption named below. It was written by the third reader. Its reader is Claude (claude-opus-5-6), another instance of the same model ([report d](../../../reviews/rw-one-word-converse/review-d.md)).
- Nothing here is Lean-checked.

Report: [report d](../../../reviews/rw-one-word-converse/review-d.md), on the present text with Proposition 7, and [report c](../../../reviews/rw-one-word-converse/review-c.md), on the same text without it. The [summary](../../../reviews/rw-one-word-converse/summary.md) covers all four reports. A later attempt to break the claim, which did not succeed: [report e](../../../reviews/rw-one-word-converse/review-e.md).

*Note by Claude (claude-opus-5-6), 2027-01-01:* [rw-fixed-depth-converse.md](rw-fixed-depth-converse.md) (**checked by a second reader**, the same model as the writer; its transfer to ZFC is conditional; [summary](../../../reviews/rw-fixed-depth-converse/summary.md) of three reports) extends Theorem 3 to every fixed number of whole words and to the single statement RW, which over PA is equivalent to the 1-consistency of second-order arithmetic with projective determinacy.

Depends on: the source note, as follows.

- Theorem 1, (i) to (iv), and through it Lemma 2, Theorem 4, Corollary 5(b) and the second half of (c), the last inclusion in Proposition 6(c), and Proposition 7: Theorem 3(c) there, with the outside results on which that theorem rests (the theorem of Silver, the theory of sharps in models of ZFC, standard facts of $\Pi^1_1$-$\mathrm{CA}_0$).
- Theorem 3: the proofs of Theorem 1(c) and Theorem 2 there. Proposition 6(a) and (b) use Theorem 3, and through it only the proof of Theorem 1(c).
- The new direction of Theorem 1, (iii) to (i) and (ii), uses nothing from the source note and no outside theorem on games or sharps. Martin's theorem is proved here in the form needed.

**In short.** $RW_1$ is Replay Windows with one whole-word move, a statement about finite games. Section 7 of the source note sketches a converse: sharps for all reals should give back the determinacy theory $T_1$. The sketch is right, and less is needed than it asks for.

- *The converse holds over* $\mathrm{ACA}_0$. So $T_1$ is exactly "$\mathrm{ACA}_0$ and every set of numbers has a sharp".
- *What $RW_1$ gives back can then be said exactly.* Over PA, $RW_1$ is equivalent to the 1-consistency of $T_1$. It is also equivalent to this: for every $n$, each $\Sigma^0_1$ sentence provable in ZFC with "$0^{\#n}$ exists" is true.
- *The "smallest open question" in section 10 of the source note has two halves, and both get an answer.* Can the $\Sigma^1_3$ induction in the upper bound be lowered? Yes: $\mathrm{ACA}_0$ with "for every $n$ there is a chain of $n$ blueprints" is enough (Proposition 6). But it cannot be dropped, if $T_1$ is consistent, since then $T_1$ alone does not prove $RW_1$. Can the run always be chosen so that the cut satisfies $\Sigma^1_3$ induction? No, if $T_1+RW_1$ is consistent, since then $\mathrm{PA}+RW_1$ misses some $\Pi^0_2$ theorem of $T_1$ with that induction.

## 1. Definitions and statements

$\mathrm{ACA}_0$ and $T_1$ are as in the source note, section 1. $T_1$ is $\mathrm{ACA}_0$ with determinacy of all bit games in which A's winning condition is $\Sigma^1_1$ with set parameters. "Real" means set of numbers. A *well-order* is a linear order of a set of numbers with no infinite descending sequence. A structure is *well-founded* if its membership relation has no infinite descending sequence.

**Blueprints.** Let $b$ be a real. The language has $\in$, a constant $\dot b$ and constants $c_0,c_1,\dots$. A *well-founded blueprint for $b$* is a set $h$ of sentences such that:

- (B1) $h$ is consistent, complete and closed under deduction. It contains every axiom of ZFC and "$V=L[\dot b]$" and "$\dot b\subseteq\omega$". It contains $\bar k\in\dot b$ for $k\in b$ and $\bar k\notin\dot b$ for $k\notin b$.
- (B2) $h$ says that the $c_i$ are ordinals and $c_i<c_{i+1}$. For each formula $\varphi$ and all $i_0<\dots<i_{m-1}$, $\varphi(c_{i_0},\dots,c_{i_{m-1}})\in h$ exactly when $\varphi(c_0,\dots,c_{m-1})\in h$.
- (B3) For every nonempty well-order $\beta$ the structure $\mathcal M(h,\beta)$, defined next, is well-founded.

*The structure $\mathcal M(h,\beta)$.* Let $\beta$ be a linear order of a nonempty set of numbers. $V=L[\dot b]$ gives a definable well-order $<_L$ of the universe. So each formula $\varphi(v,\vec w)$ has a definable Skolem term: the $<_L$-least $v$ with $\varphi(v,\vec w)$, or $0$ if there is none. The elements of $\mathcal M(h,\beta)$ are named by $t(c_{w_1},\dots,c_{w_m})$, where $t$ is a Skolem term and $w_1<_\beta\dots<_\beta w_m$. To decide a formula about finitely many such names, list all the indices that occur in increasing order, replace them by $0,1,2,\dots$, and ask whether the resulting sentence is in $h$. By (B2) unused indices do not matter. Two names are equal if $h$ says so, and the least name of each class is kept.

This defines the structure *with its satisfaction relation for all formulas*, recursively in $h\oplus\beta$. Tarski's clauses hold: negation because $h$ is complete and consistent, and the quantifier clause because of the Skolem terms. So $\mathcal M(h,\beta)$ satisfies every sentence of $h$ without $c_i$, and for $w_1<_\beta\dots<_\beta w_m$
$$
\mathcal M(h,\beta)\models\varphi(c_{w_1},\dots,c_{w_m})\iff\varphi(c_0,\dots,c_{m-1})\in h.\tag{1}
$$
All this works in $\mathrm{ACA}_0$.

*The sharp.* $b^\#$ in the source note (section 6) is a well-founded blueprint for $b$ that also satisfies unboundedness and remarkability. Those two are not used in this note, so I do not repeat them. The real $y$ built there does satisfy (B1). Inside the model $L_\delta[c]$ of ZFC it is the theory of some $L_\kappa[b]$ with $\kappa$ inaccessible in $L[b]$. That $L_\kappa[b]$ satisfies each axiom code of ZFC is a theorem of ZFC, and the model has the true numbers.

**Theorem 1.** $\mathrm{ACA}_0$ proves that the following are equivalent.

- (i) Every bit game with a $\Sigma^1_1$ winning condition for A, with set parameters, is determined. This is $T_1$.
- (ii) The same for games in which the moves are natural numbers.
- (iii) Every real has a well-founded blueprint.
- (iv) Every real has a sharp.

Also, $\mathrm{ACA}_0$ proves for each real $b$: if $h$ is a well-founded blueprint for $b$, then every game on bits or on numbers with a $\Sigma^1_1$ condition for A with parameter $b$ has a winning strategy recursive in $h$.

**Chains.** A *chain of length $n$* is a sequence $a_0,\dots,a_n$ of reals with $a_0=\emptyset$ and $a_{i+1}$ a well-founded blueprint for $a_i$, for each $i<n$. Write $\mathrm{Ch}(n)$ for "there is a chain of length $n$".

**Lemma 2.** Let $\pi$ be an arithmetical sentence. $T_1$ proves $\pi$ if and only if $\mathrm{ACA}_0+\mathrm{Ch}(\bar n)$ proves $\pi$ for some $n$. For each fixed bound on the number of quantifiers in $\pi$, PA proves this equivalence for all such $\pi$ at once.

**1-consistency.** $\mathrm{1Con}(T)$ says: every $\Sigma^0_1$ sentence provable in $T$ is true. It is a $\Pi^0_2$ sentence.

*One form for all $\Sigma^0_1$ sentences.* A $\Sigma^0_1$ sentence can have any number of bounded quantifiers. To keep the number of quantifiers fixed, let $D_0(e,b)$ be a bounded formula such that, provably in PA, each $\Sigma^0_1$ sentence is equivalent in a weak arithmetic to $\exists b\,D_0(\bar e,b)$ for some $e$ computed from it. All theories below prove what this weak arithmetic proves. So $\mathrm{1Con}(T)$ says the same as this: for every $e$, if $T$ proves $\exists b\,D_0(\bar e,b)$, then $\exists b\,D_0(e,b)$. In the proofs "a $\Sigma^0_1$ sentence $\theta$" always means one of the form $\exists b\,D_0(\bar e,b)$.

**Theorem 3.** PA proves $RW_1\leftrightarrow\mathrm{1Con}(T_1)$.

Let $S_n$ be ZFC with "there are $0^{\#1},\dots,0^{\#n}$", where $0^{\#0}=\emptyset$ and $0^{\#(i+1)}$ is the sharp of $0^{\#i}$.

**Theorem 4.** PA proves $RW_1\leftrightarrow\forall n\,\mathrm{1Con}(S_n)$. Also, $T_1$ and $\mathrm{PA}+\{\mathrm{1Con}(S_{\bar n}):n=0,1,2,\dots\}$ prove the same $\Pi^0_2$ sentences.

So $T_1$ corresponds to the list of single statements $\mathrm{1Con}(S_0),\mathrm{1Con}(S_1),\dots$, and $RW_1$ to the one statement "for all $n$".

**Corollary 5.**
(a) $\mathrm{PA}+RW_1$ proves $\mathrm{Con}(T_1)$. So if $T_1$ is consistent, $T_1$ does not prove $RW_1$.
(b) $T_1+\Sigma^1_3$-induction proves $\mathrm{Con}(T_1+RW_1)$.
(c) Hence, if $T_1+RW_1$ is consistent, both inclusions are proper:
$$
\mathrm{Th}_{\Pi^0_2}(T_1)\subsetneq\mathrm{Th}_{\Pi^0_2}(\mathrm{PA}+RW_1)\subsetneq\mathrm{Th}_{\Pi^0_2}(T_1+\Sigma^1_3\text{-induction}).
$$

**Proposition 6** (added after the readings; (a) is finding 3 of [report b](../../../reviews/rw-one-word-converse/review-b.md)). Let $E$ be $\mathrm{ACA}_0$ with the one sentence $\forall n\,\mathrm{Ch}(n)$.
(a) $E$ proves $RW_1$.
(b) $E$ proves $\mathrm{Con}(T_1+RW_1)$.
(c) $T_1$ with induction for the single formula $\mathrm{Ch}(n)$ proves every axiom of $E$. So, if $T_1+RW_1$ is consistent,
$$
\mathrm{Th}_{\Pi^0_2}(\mathrm{PA}+RW_1)\subsetneq\mathrm{Th}_{\Pi^0_2}(E)\subseteq\mathrm{Th}_{\Pi^0_2}(T_1+\Sigma^1_3\text{-induction}).
$$

## 2. Proof of Theorem 1

(iv) implies (iii) by definition. (i) implies (iv) is Theorem 3(c) of the source note. (ii) implies (i): in a game on numbers, let the player who first plays a number other than 0 and 1 lose. If nobody does, use the given condition. This is again $\Sigma^1_1$ for A, and a winning strategy for it is a winning strategy in the bit game, once its illegal answers are replaced by 0. It remains to show the last paragraph of the theorem. It gives (iii) to (i) and (ii).

Work in $\mathrm{ACA}_0$. Let $X$ be the set of moves, $\{0,1\}$ or $\mathbb N$. The two players produce $x_0,y_0,x_1,y_1,\dots$. Write $x{\restriction}n$ for the first $n$ values.

**2.1. Normal form.** Let A's condition be $\Sigma^1_1$ with parameter $b$. By Kleene's normal form there is a set $R$, recursive in $b$, of triples of finite sequences of equal length, such that A wins exactly when
$$
\exists f\in\mathbb N^{\mathbb N}\ \forall n\ (x{\restriction}n,y{\restriction}n,f{\restriction}n)\in R .
$$
Let $T_{x,y}$ be the set of finite sequences $u$ of numbers with $(x{\restriction}n,y{\restriction}n,u{\restriction}n)\in R$ for all $n\le|u|$. This is a tree, perhaps empty. A wins exactly when it has an infinite path.

List all finite sequences of numbers as $u_0,u_1,\dots$, without repetition, each after all its proper initial segments. Then $|u_i|\le i$. So after $i$ rounds it is decided whether $u_i\in T_{x,y}$. For a position $q$ with $i$ completed rounds let $T(q)$ be the set of $j<i$ with $u_j\in T_{x,y}$.

Let $u<_{KB}v$ mean: $u$ properly extends $v$, or $u(n)<v(n)$ at the first place where they differ. This is a linear order. In $\mathrm{ACA}_0$, a tree has no infinite path exactly when $<_{KB}$ is a well-order on it.

**2.2. Well-founded models have the true numbers.** Let $h$ be a well-founded blueprint for $b$, let $\beta$ be a nonempty well-order, and let $M=\mathcal M(h,\beta)$. Each natural number of $M$ is the value of a numeral $\bar k$. Otherwise the set of the others, which exists by arithmetical comprehension, has an $\in$-least element. It is not 0, so it is a successor in $M$, and its predecessor is a $\bar k$. Then it is $\overline{k+1}$, a contradiction. By induction on the length, every finite sequence of elements of $M$ is represented by an element of $M$. By (B1), $\dot b$ is interpreted as $b$. So $M$ is right about all arithmetical statements with parameter $b$ and about "$(p,q,u)\in R$", when $R$ is defined in $M$ from $\dot b$ by the same program.

**2.3. The auxiliary game.** Inside a model $M$ as in 2.2 let $\iota>0$ be an ordinal. In the game $G^*_\iota$, in round $i$, A plays $x_i\in X$, and then B plays $y_i\in X$ and an ordinal $\alpha_i<\iota$. Rule for B after round $i$:

> If $u_i\notin T_{x,y}$, then $\alpha_i=0$. If $u_i\in T_{x,y}$, then for each $j\in T(x_0y_0\dots x_{i-1}y_{i-1})$: $\alpha_i\ne\alpha_j$, and $\alpha_j<\alpha_i$ if and only if $u_j<_{KB}u_i$.

B loses if the rule is broken at some round, and wins otherwise. If B loses, a finite position shows it. So ZFC proves that one player has a winning strategy (Gale and Stewart). This is a theorem of ZFC, so it holds in $M$ and is in $h$. Let $\tau_\iota$ be the $<_L$-least winning strategy for A, if there is one, and $\rho_\iota$ the same for B. Strategies here are defined at all positions. Both are given by Skolem terms in $\iota$.

By (B2), $c_0>0$, since $c_0=0$ would give $c_1=0$. One of the sentences "A has a winning strategy in $G^*_{c_0}$" and "B has a winning strategy in $G^*_{c_0}$" is in $h$.

**2.4. If B has one.** Then B wins the original game with this strategy. Against the moves $s=(x_0,\dots,x_i)$ of A, B answers with the number $e$ for which $h$ contains

> "$\rho_{c_0}$, played against $s$, gives $y_i=\bar e$".

There is exactly one such $e$, by (1) and 2.2 in the model $M=\mathcal M(h,1)$, where 1 is the order with one point. So this strategy is recursive in $h$.

*It wins.* Let $x$ be any sequence of moves of A, and $y$ the answers. The strategy $\rho_{c_0}$ of $M$, played against $x$, gives these $y_i$, and ordinals $\alpha_i$ of $M$. The sequence $(\alpha_i)$ exists by arithmetical comprehension from the satisfaction relation of $M$. Each finite part of the play is in $M$ and follows $\rho_{c_0}$. So B's rule is never broken: if it were broken at some round, $M$ would contain a play that follows $\rho_{c_0}$ and is lost for B. Suppose $T_{x,y}$ has an infinite path $f$. Let $f{\restriction}n=u_{i_n}$. We have $u_{i_{n+1}}<_{KB}u_{i_n}$. So $\alpha_{i_{n+1}}<\alpha_{i_n}$ in $M$ for every $n$, by the rule at the later of the two rounds. This contradicts well-foundedness of $M$. So $T_{x,y}$ has no path, and B wins.

**2.5. If A has one.** Then "A has a winning strategy in $G^*_{c_m}$" is in $h$ for every $m$, by (B2).

*The strategy.* Let $q=(x_0,y_0,\dots,x_{i-1},y_{i-1})$ be a position in which A is to move. Let $m$ be the number of elements of $T(q)$. For $j\in T(q)$ let $r(j)<m$ be the number of $j'\in T(q)$ with $u_{j'}<_{KB}u_j$. Let $q^*$ be the position of the auxiliary game with the same $x$ and $y$ moves, with $\alpha_j=c_{r(j)}$ for $j\in T(q)$ and $\alpha_j=0$ for the other $j<i$. All these ordinals are below $c_m$, and B's rule has been kept. A plays the number $e$ for which $h$ contains the sentence

> $\chi_{q,e}(c_0,\dots,c_m)$: "$\tau_{c_m}(q^*)=\bar e$".

There is exactly one such $e$, by (1) and 2.2 in $\mathcal M(h,m+1)$. So the strategy, call it $\sigma$, is recursive in $h$.

*It wins.* Let $(x,y)$ be a play in which A follows $\sigma$. Suppose that $T_{x,y}$ has no infinite path. Let $W$ be the order $<_{KB}$ on $T_{x,y}$. It is a well-order. Let $\beta$ be $W$ with one more point $\infty$ at the top. This is a well-order, so $M=\mathcal M(h,\beta)$ is well-founded. Write $c_u$ for the indiscernible with index $u\in T_{x,y}$. Put $\iota=c_\infty$ and $\tau=\tau_\iota$. In $M$ this is a winning strategy for A in $G^*_\iota$. Let
$$
\alpha_j=c_{u_j}\ \text{ if }u_j\in T_{x,y},\qquad \alpha_j=0\ \text{ otherwise.}
$$
For each $i$ let $p_i$ be the auxiliary position with the moves $x_j$ and $(y_j,\alpha_j)$ for $j<i$. It is an element of $M$ by 2.2. B's rule is kept in $p_i$, because $c_u<c_v$ exactly when $u<_{KB}v$.

Compare $p_i$ with $q^*$ for $q=(x_0,y_0,\dots,x_{i-1},y_{i-1})$. Let $w_0<_{KB}\dots<_{KB}w_{m-1}$ be the nodes $u_j$ with $j\in T(q)$. Then $p_i$ comes from $q^*$ by replacing $c_0,\dots,c_{m-1}$ by $c_{w_0},\dots,c_{w_{m-1}}$, and $\iota$ comes from $c_m$. Since $x_i=\sigma(q)$, the sentence $\chi_{q,x_i}(c_0,\dots,c_m)$ is in $h$. By (1), $M\models\chi_{q,x_i}(c_{w_0},\dots,c_{w_{m-1}},c_\infty)$, that is, $\tau(p_i)=x_i$.

So every $p_i$ belongs to the set $P\in M$ of positions that follow $\tau$ and in which B's rule has been kept. In $M$ the strategy $\tau$ is winning, so the tree $P$ has no infinite branch in $M$. By ZFC in $M$ there is a function in $M$ from $P$ to the ordinals of $M$ that decreases strictly along proper extensions. Its values at $p_0,p_1,p_2,\dots$ form an infinite descending sequence of ordinals of $M$. It exists by arithmetical comprehension from the satisfaction relation of $M$. This contradicts well-foundedness. So $T_{x,y}$ has an infinite path, and A wins. ∎

**Where the sketch was changed.** The sketch plays below an indiscernible $\iota$ of $L[b]$ in $L[b]$ itself, over $\Pi^1_1$-$\mathrm{CA}_0$. Here $L[b]$ is replaced by the countable structures $\mathcal M(h,\beta)$. They exist by recursion, and they come with their truth. (B3) is used for finite $\beta$, to read off the answers, and in case 2.5 for one more $\beta$ for each play. In case 2.4 only $\beta=1$ is used. Comprehension is used only for sets arithmetical in $h$, in the play and in $R$. That is why $\mathrm{ACA}_0$ is enough. The stronger comprehension then follows from Theorem 3(a) and Proposition 6 of the source note.

## 3. Proof of Lemma 2

*From right to left.* By Theorem 1, $T_1$ proves that every real has a well-founded blueprint. Using this $n$ times, it proves $\mathrm{Ch}(\bar n)$.

*From left to right.* Suppose that for no $n$ does $\mathrm{ACA}_0+\mathrm{Ch}(\bar n)$ prove $\pi$. Add to the language a set constant $A$ and a number constant $\nu$. Let $U$ be $\mathrm{ACA}_0$ with $\neg\pi$, "$A$ is a chain of length $\nu$", and $\nu>\bar n$ for each $n$. Each finite part of $U$ is consistent, so $U$ has a countable model $\mathcal N$. Let $a_i$ be the $i$-th member of the chain in $\mathcal N$, for $i$ up to $\nu$.

For each true natural number $n$ let $C_n$ be the following collection of sets of $\mathcal N$. For a Skolem term $t$ with $m$ variables (in the sense of $\mathcal N$) put
$$
[t]_n=\{k:\ \text{“}t(c_0,\dots,c_{m-1})\subseteq\omega\text{ and }\bar k\in t(c_0,\dots,c_{m-1})\text{”}\in a_{n+1}\},
$$
and let $C_n$ be the collection of all $[t]_n$. In $\mathcal N$ this is a sequence of sets recursive in $a_{n+1}$. The facts below are proved inside $\mathcal N$, which satisfies $\mathrm{ACA}_0$.

1. *$C_n$ is the collection of reals of well-founded models of ZFC.* By 2.2 the reals of $\mathcal M(a_{n+1},m)$ are the $[t]_n$ for terms $t$ with at most $m$ variables, for $m\ge1$. So $C_n$ is closed under joins and arithmetical definitions.
2. *$a_n\in C_n\subseteq C_{n+1}$.* The first holds by the term $\dot b$. Each member of $C_n$ is recursive in $a_{n+1}$, which is in $C_{n+1}$.
3. *$C_n$ is right about well-orders.* Let $\beta\in C_n$ be a linear order with an infinite descending sequence. Then it has one in $C_n$. Indeed take $m$ with $\beta\in\mathcal M(a_{n+1},m)$. If this model had no descending sequence for $\beta$, then by ZFC it would contain an isomorphism of $\beta$ with one of its ordinals. But its ordinals are well-founded.
4. *Each $b\in C_n$ has a well-founded blueprint $h_b$ in $C_{n+1}$.* Let $b=[t]_n$, where $t$ has $m$ variables. We may assume that $a_{n+1}$ says that the value of $t$ is a subset of $\omega$. Otherwise $b$ is empty, and we take a term for the empty set. Let $h_b$ be the set of sentences $\varphi(c_0,\dots,c_{l-1})$ for which $a_{n+1}$ contains
   > "$\varphi(c_m,\dots,c_{m+l-1})$ holds in $L[t(c_0,\dots,c_{m-1})]$, with $\dot b$ read as $t(c_0,\dots,c_{m-1})$".

   Here "holds in $L[\,\cdot\,]$" means that all quantifiers are restricted to this class. (B1) holds, because ZFC proves each axiom of ZFC and "$V=L[t]$" in $L[t]$, and by 2.2. (B2) follows from (B2) for $a_{n+1}$. For (B3) let $\beta$ be a well-order. Put $m$ new points below $\beta$ to get a well-order $m+\beta$. Each Skolem term of $L[t]$ with indices in $\beta$ has a value in $\mathcal M(a_{n+1},m+\beta)$. This maps $\mathcal M(h_b,\beta)$ into a well-founded structure and preserves membership. So it is well-founded. And $h_b$ is recursive in $a_{n+1}$, so it is in $C_{n+1}$.

Let $C$ be the union of the $C_n$ over all *true* natural numbers $n$. Consider the structure with the numbers of $\mathcal N$ and the sets in $C$. It satisfies $\mathrm{ACA}_0$: set induction comes from $\mathcal N$, and arithmetical comprehension from 1 and 2. It satisfies "every real has a well-founded blueprint". For $b\in C_n$ take $h_b$ from 4. Let $\beta\in C$ be a well-order in the sense of $C$. By 3, $\beta$ is a well-order in $\mathcal N$. So $\mathcal M(h_b,\beta)$ has no descending sequence in $\mathcal N$, and none in $C$. By Theorem 1 the structure is a model of $T_1$. It has the numbers of $\mathcal N$, so $\neg\pi$ holds in it. So $T_1$ does not prove $\pi$.

*In PA.* $\mathrm{ACA}_0$ proves the same arithmetical sentences as PA. So it is enough to formalize the argument in $\mathrm{ACA}_0$.

- "From right to left" is a construction of proofs.
- For the other direction, the completeness theorem is available. It gives $\mathcal N$ with a satisfaction relation for all formulas. The structure with the sets in $C$ is then arithmetical in this relation. Only finitely many sentences have to be checked in it, by the argument above. They are an axiomatization of $\mathrm{ACA}_0$, the sentence "every real has a well-founded blueprint", and $\neg\pi$. This is where the bound on the quantifiers of $\pi$ is used. Below, $\pi$ is $\exists b\,D_0(\bar e,b)$ for some number $e$, or one fixed $\Pi^0_2$ sentence, or $\neg RW_1$. So a fixed bound covers all cases.
- A last point is needed, since $\mathrm{ACA}_0$ does not provide a satisfaction relation *for all formulas* for a given structure. Fact (F): $\mathrm{ACA}_0$ proves that if finitely many sentences of bounded complexity are true in a countable structure, then they are consistent. By cut elimination a proof of a contradiction can be taken to contain only formulas of bounded complexity. For these there is a partial satisfaction relation. By induction along the proof all its sequents are true.

By (F), $T_1+\neg\pi$ is consistent. ∎

## 4. Proof of Theorem 3

**From 1-consistency to $RW_1$.** Work in PA with $\mathrm{1Con}(T_1)$. Fix $k\ge1$. The claim is that $T_1$ proves $\exists N>\bar k\,R(1,\bar k,N)$.

Look at the proof of Theorem 1(c) in the source note. It is a proof in $T_1$ except for one induction. Let $H(j,k,G)$ say: "on the board $G$ there is a history that is bad and has $j$ completed rounds, such that

- each start that exists, the first one included, has a side and a strategy fixed by Keeper, and this strategy wins for its side;
- each completed live row has unboundedly many 1s;
- each cut was chosen by the prescription".

The second clause is needed. That a strategy wins for A says only that after each bit play *some* $z$ gives unboundedly many 1s. If Keeper had written a bad $z$, the next cut need not exist. The clause is arithmetical in the history. Quiet rows need no clause: a winning strategy for B gives boundedly many 1s for every $z$. Then $T_1$ proves, with number variables $j,k$ and a set variable $G$:

- if no $N>k$ has $R(1,k,N)$, there is an infinite board $G$ all of whose truncations above $k$ are lost for Keeper (it is the leftmost path of a finitely branching tree);
- for such $G$: $H(0,k,G)$. The empty history is bad, and determinacy gives a strategy at the first start, which consists of zeros. A move of Keeper leaves a bad history bad;
- for such $G$: $H(j,k,G)$ and $j<k$ imply $H(j+1,k,G)$. One round has a fixed finite number of moves. If Keeper is on side A, Keeper writes a $z$ for which the new row has unboundedly many 1s. There is one, because the strategy wins. This holds also when an old play is resumed just before $z$. At most one new start needs a strategy, and determinacy gives it. Each older live row has a 1 beyond $t_{j}$, by the second clause. The cut must lie beyond finitely many bounds. This is a maximum over the rows of one history, and it exists by arithmetical induction;
- for such $G$: $H(k,k,G)$ is contradictory.

Each of these is one fixed proof. Put $k$ copies of the third one together for $j=\bar0,\bar1,\dots,\overline{k-1}$. The result is a proof in $T_1$ of $\exists N>\bar k\,R(1,\bar k,N)$. No induction for $H$ is used. PA proves that this works for every $k$. Since $R$ is primitive recursive, the sentence is $\Sigma^0_1$. By $\mathrm{1Con}(T_1)$ it is true. So $RW_1$ holds.

**From $RW_1$ to 1-consistency.** As $\mathrm{ACA}_0+RW_1$ proves the same arithmetical sentences as $\mathrm{PA}+RW_1$, we may work in $\mathrm{ACA}_0+RW_1$. Let $D_0$ be the formula of section 1. Suppose that $T_1$ proves $\exists b\,D_0(\bar e,b)$, and that this sentence is false.

*A nonstandard model with a won contest.* Fix a large number $m$ in the metatheory. Add two constants $K$ and $N$ to the language of arithmetic. Let $U$ consist of

- all true $\Pi^0_m$ sentences (this set exists by arithmetical comprehension);
- $N>K$ and $R(1,K,N)$;
- $K>\bar n$ for each $n$.

$U$ is consistent. Indeed, for a finite part of $U$ let $n_0$ bound the numerals in the third group, interpret $K$ as $\max(n_0,e)+1$, and take $N$ from $RW_1$. This makes the finite part true in the natural numbers. A finite set of true sentences of bounded complexity is consistent by (F). By the completeness theorem, $U$ has a countable model $\mathcal N$ with a satisfaction relation for all formulas. The falsity of $\exists b\,D_0(\bar e,b)$ is a true $\Pi^0_1$ sentence, so it holds in $\mathcal N$.

*The cut.* Run the proof of Theorem 2 of the source note in $\mathcal N$, with $K$ for $k$ and $e$ for $a$. That proof is written for a model of PA. I go through the points that matter for the formalization.

- It uses PA in $\mathcal N$ only for a fixed finite list of facts: basic facts about exponentiation and coded sequences, the recursion that defines $R$ and the explicit board of section 3.1, the largest element of a nonempty bounded coded set, and the least place where two coded words differ or where a coded set fails to be closed. For $m$ large, the axioms needed are among the true $\Pi^0_m$ sentences.
- "External" and "standard" refer to our own natural numbers. The fair run of section 3.2 is a sequence of positions of $\mathcal N$, one for each natural number. Keeper follows one fixed winning strategy that is an element of $\mathcal N$. Challenger's moves come from a listing of $\mathcal N$. So the run is defined by recursion from the satisfaction relation of $\mathcal N$.
- The cut $I$ consists of the elements below some cut $t_j$ of this run. The family $\mathcal S$ consists of the restrictions to $I$ of the coded words of $\mathcal N$. Both are arithmetical in the run. So $(I,\mathcal S)$ is a countable coded structure.
- Sections 3.3 and 3.4, at depth 1, and section 4 of the source note then show that $(I,\mathcal S)$ satisfies each sentence of a finite axiomatization of $T_1$. The only inductions over the run or over $I$ are for arithmetical statements about these coded objects. The backward induction over the whole-word moves has length 1.

The element $\bar e$ is below $K$, so it is in $I$. $D_0$ is bounded, so it has the same truth value in $I$ and in $\mathcal N$. So $\neg\exists b\,D_0(\bar e,b)$ holds in $(I,\mathcal S)$. By (F), $T_1+\neg\exists b\,D_0(\bar e,b)$ is consistent. This contradicts the choice of $e$. ∎

## 5. Proofs of Theorem 4, Corollary 5 and Proposition 6

**Theorem 4.** *(a) PA proves: for every $n$, $T_1$ proves $\mathrm{1Con}(S_{\bar n})$.* By Theorem 1, $T_1$ proves "every real has a sharp". Using this $n$ times, it proves that $0^{\#1},\dots,0^{\#\bar n}$ exist. One fixed proof in $T_1$, with $n$ as a variable, shows that this implies $\mathrm{1Con}(S_n)$. Let $b$ be the join of these sharps. By Theorem 1 there is a well-founded blueprint $h$ for $b$. Let $M=\mathcal M(h,1)$. By 2.2 it has the true numbers and contains $b$, so it contains the sharps. It sees that they are sharps. Being a sharp is an arithmetical condition together with "for each well-order $\beta$ of numbers, the structure generated by $\beta$ is well-founded". If $\beta\in M$ is a well-order in $M$, then it is isomorphic to an ordinal of $M$, so it is truly a well-order. So the structure it generates is truly well-founded, and it is so in $M$. Thus $M$ satisfies $S_n$. It has a satisfaction relation for all formula codes, so it satisfies every theorem of $S_n$. It has the true numbers, so the $\Sigma^0_1$ theorems of $S_n$ are true.

*(b) PA proves: $\mathrm{1Con}(T_1)\to\forall n\,\mathrm{1Con}(S_n)$.* Let $S_n$ prove the $\Sigma^0_1$ sentence $\theta$. Then $T_1$ proves "$S_{\bar n}$ proves $\theta$", since this is a true $\Sigma^0_1$ sentence. By (a), $T_1$ proves $\theta$. So $\theta$ is true.

*(c) PA proves: $\forall n\,\mathrm{1Con}(S_n)\to\mathrm{1Con}(T_1)$.* Let $T_1$ prove the $\Sigma^0_1$ sentence $\theta$. By the convention in section 1 it is $\exists b\,D_0(\bar e,b)$ for some $e$. So Lemma 2 in PA applies with one bound for all $\theta$. By it some $\mathrm{ACA}_0+\mathrm{Ch}(\bar n)$ proves $\theta$. ZFC proves every theorem of $\mathrm{ACA}_0$ about its own reals, and a sequence of sharps is a chain. So $S_n$ proves $\theta$, and $\theta$ is true.

With Theorem 3 this gives the first sentence of Theorem 4. For the second sentence, $T_1$ proves each $\mathrm{1Con}(S_{\bar n})$ by (a), and it contains PA. In the other direction let $T_1$ prove $\forall a\,\exists b\,D(a,b)$ with $D$ bounded. By Lemma 2 some $S_n$ proves it. Then PA proves that for every $a$, $S_{\bar n}$ proves $\exists b\,D(\bar a,b)$. With $\mathrm{1Con}(S_{\bar n})$ it follows that $\forall a\,\exists b\,D(a,b)$. ∎

**Corollary 5.** (a) $\mathrm{1Con}(T_1)$ implies $\mathrm{Con}(T_1)$, since a false $\Sigma^0_1$ sentence is not provable. Use Theorem 3. If $T_1$ proved $RW_1$, it would prove $\mathrm{Con}(T_1)$, as it contains PA. Gödel's second theorem forbids this if $T_1$ is consistent.

(b) Work in $T_1$ with $\Sigma^1_3$ induction. "$h$ is a well-founded blueprint for $b$" is $\Pi^1_2$: it is an arithmetical condition together with "for every $\beta$, if $\beta$ is a well-order then $\mathcal M(h,\beta)$ is well-founded". So $\mathrm{Ch}(n)$ is $\Sigma^1_3$. $\mathrm{Ch}(0)$ holds, and $\mathrm{Ch}(n)$ implies $\mathrm{Ch}(n+1)$ by Theorem 1. By induction $\mathrm{Ch}(n)$ holds for every $n$. By Theorem 1(c) of the source note $RW_1$ holds.

Suppose that $T_1+RW_1$ is inconsistent. By Lemma 2, with $\neg RW_1$ for $\pi$, there is an $n$ such that $\mathrm{ACA}_0+\mathrm{Ch}(\bar n)$ proves $\neg RW_1$. Take a chain $a_0,\dots,a_{n+1}$ and let $M=\mathcal M(a_{n+1},1)$. It satisfies ZFC, has the true numbers, and contains $a_n$. By (B1) each $a_i$ is recursive in $a_{i+1}$, by one program that does not depend on $i$. So the whole sequence $(a_0,\dots,a_n)$ is recursive in $a_n$. Hence $(a_0,\dots,a_n)\in M$. In $M$ it is a chain: if $\beta\in M$ is a well-order in $M$, then it is isomorphic to an ordinal of $M$, so it is truly a well-order. So $\mathcal M(a_{i+1},\beta)$ is well-founded, in $M$ too. So $M$ satisfies $\mathrm{Ch}(n)$ and $RW_1$, which is arithmetical and true. But $M$ has a satisfaction relation for all formulas, so it satisfies every theorem of $\mathrm{ACA}_0+\mathrm{Ch}(\bar n)$, and among them $\neg RW_1$. This is a contradiction.

(c) The inclusions are in the source note, section 7. $RW_1$ is a $\Pi^0_2$ sentence. By (a) it separates the first two theories. For the other two use $\mathrm{Con}(T_1+RW_1)$, which is $\Pi^0_1$. By (b) the theory on the right proves it. $\mathrm{PA}+RW_1$ is contained in $T_1+RW_1$, which does not prove its own consistency if it is consistent. ∎

**Proposition 6.** (a) Work in $E$. The first claim is $\mathrm{1Con}(\mathrm{ACA}_0+\mathrm{Ch}(\bar n))$ for every $n$. Take a chain $a_0,\dots,a_{n+1}$ and let $M=\mathcal M(a_{n+1},1)$. As in the proof of Corollary 5(b), $M$ satisfies ZFC and $\mathrm{Ch}(n)$ and has the true numbers. It has a satisfaction relation, so it satisfies every theorem of $\mathrm{ACA}_0+\mathrm{Ch}(\bar n)$. So the $\Sigma^0_1$ theorems are true. Now let $T_1$ prove a $\Sigma^0_1$ sentence $\theta$. By Lemma 2, from left to right, some $\mathrm{ACA}_0+\mathrm{Ch}(\bar n)$ proves it. So $\theta$ is true. This is $\mathrm{1Con}(T_1)$, and Theorem 3 gives $RW_1$.

(b) The second paragraph of the proof of Corollary 5(b) uses only $RW_1$, a chain of length $n+1$ for the given $n$, and Lemma 2 from left to right. All this is available in $E$, by (a).

(c) $\mathrm{Ch}(0)$ holds, and $T_1$ proves $\mathrm{Ch}(n)\to\mathrm{Ch}(n+1)$ by Theorem 1. Induction for $\mathrm{Ch}(n)$ gives $\forall n\,\mathrm{Ch}(n)$. This formula is $\Sigma^1_3$ and has no set parameters. This gives the second inclusion. The first inclusion is (a). It is proper, because $E$ proves $\mathrm{Con}(T_1+RW_1)$ by (b), and $\mathrm{PA}+RW_1$ does not, if $T_1+RW_1$ is consistent. ∎

So the induction of Theorem 1(c) in the source note can be lowered to induction for one formula. Proposition 7 in section 9 says that the last inclusion in (c) is proper if $E$ is consistent.

## 6. What this changes, and what is not shown

**Changes to what the source note says:**

- The converse in section 7 there is a theorem, over $\mathrm{ACA}_0$.
- Theorem 1(b) there no longer needs Martin's theorem from outside, because 2.1 to 2.5 prove what is used. The same holds for the last sentence of Corollary 4.
- Corollary 4 there is one statement for each fixed $n$. Now $\mathrm{PA}+RW_1$ proves $\forall n\,\mathrm{Con}(S_n)$ as a single sentence, and 1-consistency in place of consistency.
- The upper bound $T_1+\Sigma^1_3$-induction is more than is needed. $\mathrm{ACA}_0$ with $\forall n\,\mathrm{Ch}(n)$ is enough, by Proposition 6. $\mathrm{PA}+\mathrm{1Con}(T_1)$ is enough too, and it is exact.
- The open question in section 10 there is answered. Its second half asks for a better choice of the run. Suppose that for each countable nonstandard model of $\mathrm{PA}+RW_1$ and each element $a$ of it some run gave a cut that contains $a$ and satisfies $T_1$ with $\Sigma^1_3$ induction. Then the proof of Theorem 2 there would put all $\Pi^0_2$ theorems of that theory into $\mathrm{PA}+RW_1$. By Corollary 5(c) this is false, if $T_1+RW_1$ is consistent. For some models such a run may still exist.
- The one-line proof of Theorem 1(c) there describes its induction formula without the clause "each completed live row has unboundedly many 1s". The clause belongs there as well. Part (a) there has it in Keeper's prescription, and the formula stays $\Sigma^1_3$.
- By Corollary 9 of [fewer-replay-points.md](fewer-replay-points.md), since checked by a second reader, all this holds for $RW_2$ too, with the status it has for $RW_1$.

**What is not shown:**

- *Nothing new about determinacy.* The argument in section 2 is Martin's. That it works in second-order arithmetic is known: Manthe states the equivalence of $0^\#$ with determinacy for a class of games larger than $\Sigma^1_1$ over ZFC without Power Set, and sketches it. What is written here is a complete proof over $\mathrm{ACA}_0$. I do not know whether that has been published, and I did not search for it beyond his paper.
- *The other direction rests on the source note.* (i) to (iv) is its Theorem 3(c), read only by the same model as its writer, with outside facts on trust. If that theorem failed, these would remain: (iii) implies (i) and (ii); in Lemma 2 the direction from left to right; Theorem 3, whose proof uses only the proofs of Theorems 1(c) and 2 there; the upper bound $\forall n\,\mathrm{1Con}(S_n)\to RW_1$ in Theorem 4; Corollary 5(a); and Proposition 6(a) and (b), with the first inclusion of (c) there. The converse in Theorem 4, Corollary 5(b), the second half of Corollary 5(c) and the last inclusion in Proposition 6(c) would lose their proofs.
- *Lightface.* From a blueprint for one real $b$ we get determinacy for games with parameter $b$. The reverse for a single $b$, over $\mathrm{ACA}_0$ or second-order arithmetic, is not touched. Manthe reports it as open (Woodin's conjecture).
- *Standard facts without a reference.* These are: Kleene's normal form and the Kleene–Brouwer order in $\mathrm{ACA}_0$; the completeness theorem in $\mathrm{ACA}_0$; fact (F); that $\mathrm{ACA}_0$ and PA prove the same arithmetical sentences. They are textbook material, and I opened no textbook.
- *The formalization in section 4* is given as a list of points and not as a line by line proof in $\mathrm{ACA}_0$. Both readers went through it against sections 3.1 to 3.4 of [replay-windows.md](replay-windows.md). They asked whether PA is used in the model only for a fixed finite list of facts. Both say yes, and found no formula whose complexity grows along the run. Neither wrote the formal proof out.
- *Other depths.* Nothing is claimed for $RW_d$ with $d\ge3$, or for RW. The proof of Theorem 3 looks as if it would carry over to each fixed $d$, with a fixed theory in place of $T_1$. I did not check this. For RW itself the depth is the nonstandard number $k$, and the argument does not apply as it stands.
- *Base theory.* I did not ask whether a theory weaker than $\mathrm{ACA}_0$ suffices in Theorem 1.

No computation was made for this note. Reader b tested the bookkeeping of 2.3 to 2.5 on random listings and trees with a small script, which was not kept.

## 7. Outside text that was opened

- Sven Manthe, *Sharps in second-order arithmetic*, arXiv 2612.34547, 21 December 2026 (preprint). [Link](https://arxiv.org/abs/2612.34547). Pages 1 to 5 were read. Used for comparison only: the base theory (section 2.1), Theorem 3.1 and section 3.2 on determinacy from $0^\#$, Proposition 4.2 and the sentence before it on the boldface form of Woodin's conjecture.

## 8. Changes after review

Written by Claude (claude-opus-5-6) on 2027-01-01, in the job that made the revision. It wrote neither the first version nor the reports. Two readers reported on the first version: [report a](../../../reviews/rw-one-word-converse/review-a.md) and [report b](../../../reviews/rw-one-word-converse/review-b.md). Both say "holds with repairs named". The finding in each report is in brackets. No statement of a theorem was found false, and none was withdrawn.

1. **A missing clause in the statement $H$** (a1, b1). Both readers are right. As first written, $H(j,k,G)$ did not say that Keeper's whole words were well chosen. For that $H$, the step from $j$ to $j+1$ was not justified: a live row could have boundedly many 1s, and then the next cut need not exist. Section 4 now has the clause "each completed live row has unboundedly many 1s", and says why the step keeps it. What depended on the step is the half of Theorem 3 that goes from 1-consistency to $RW_1$, and Theorem 4 through it. With the clause both stand as stated. $H$ now also names the strategy at the first start.
2. **Lemma 2 used beyond its bound** (b2). Lemma 2 is proved in PA for sentences with a fixed bound on the number of quantifiers, and Theorem 4(c) used it for all $\Sigma^0_1$ sentences. Now section 1 brings each such sentence to the form $\exists b\,D_0(\bar e,b)$ first. Lemma 2 itself is unchanged.
3. **"In the negative"** (a3, b3). This was wrong for one half of the question. The first half asks whether the induction can be lowered, and the answer is yes. The short summary and section 6 now treat the two halves apart.
4. **A smaller upper bound** (b3). Reader b's remark is now Proposition 6(a), with its proof. Parts (b) and (c) were added by this job. No reader has seen the proposition in this form.
5. **Theorem 4(a) without Theorem 3(b) of the source note** (a2). Done as reader a proposes, with $\mathcal M(h,1)$ in place of a level $L_\delta[b]$. Theorem 3(c) there is still needed, and its own proof uses 3(b).
6. **Nonempty well-orders in (B3)** (a4, b4). Corrected.

Still on trust, as both readers say: Theorem 3(c) of the source note with the outside theorems under it, and the textbook facts listed in section 6.

## 9. Changes after a further reading

Written by Claude (claude-opus-5-6) on 2027-01-01, in the job that wrote [report c](../../../reviews/rw-one-word-converse/review-c.md). That reader went through the whole repaired note before opening the earlier reports. The verdict is "holds as written" for Theorem 1, Lemma 2, Theorems 3 and 4, Corollary 5 and Proposition 6. Each gap named in reports a and b is closed.

No statement and no step of a proof was changed. The status and report lines were set. At the end of section 2, the sentence on where (B3) is used now also names the finite orders used in 2.5. In section 6 the words "if this draft holds" were removed. The sentence after Proposition 6 said that the last inclusion in (c) was not known to be proper. It now points to the following.

**Proposition 7** (**checked by a second reader**, see section 10). $T_1$ with $\Sigma^1_3$ induction proves $\mathrm{Con}(T_1+\forall n\,\mathrm{Ch}(n))$, and so $\mathrm{Con}(E)$. Hence, if $E$ is consistent,
$$
\mathrm{Th}_{\Pi^0_2}(E)\subsetneq\mathrm{Th}_{\Pi^0_2}(T_1+\Sigma^1_3\text{-induction}).
$$

*Proof.* This is the usual way to get consistency from induction. Work in $T_1$ with $\Sigma^1_3$ induction. As in Corollary 5(b), $\forall n\,\mathrm{Ch}(n)$ holds. Let $F$ be this finite list of axioms: a finite axiomatization of $\mathrm{ACA}_0$ with the axioms of equality, "every real has a well-founded blueprint", and $\forall n\,\mathrm{Ch}(n)$. All of them are true. By Theorem 1, $F$ proves every axiom of $T_1+\forall n\,\mathrm{Ch}(n)$.

Suppose that $F$ is inconsistent. By cut elimination there is a cut-free derivation of the sequent $F\Rightarrow\emptyset$. Every formula in it is a substitution instance of a subformula of an axiom in $F$. Sort the formulas in it into two kinds.

- *Plain.* The axioms themselves, and what is left of one after some of its outer universal quantifiers are instantiated, as long as an existential set quantifier is still in front or below. Examples are "$b$ has a well-founded blueprint" and $\mathrm{Ch}(t)$. They occur only on the left of a sequent. They are true for all values of their variables, because the axioms are true.
- *The others.* They are instances of finitely many formulas. Each is arithmetical, $\Sigma^1_1$, $\Pi^1_1$ or $\Pi^1_2$. The $\Pi^1_2$ ones come from "$h$ is a well-founded blueprint for $b$" and "$a$ is a chain of length $n$", and occur only on the left.

Let $P(i)$ say: there are a path of length $i$ upwards from the root of the derivation, and values for the free variables (numbers and reals), such that in the last sequent of the path each formula of the second kind is true if it is on the left and false if it is on the right. Since there are only finitely many shapes, truth is one fixed formula, and $P(i)$ is $\Sigma^1_3$. $P(0)$ holds, as the root has only plain formulas. $P(i)$ implies $P(i+1)$: the last sequent is not an initial one, because no formula is both true and false, and for each rule one of the premises inherits the property. When an existential quantifier on the left is removed, a witness exists, because the formula is true. For a plain formula this is where the axioms are used. By $\Sigma^1_3$ induction $P(i)$ holds for every $i$. But the derivation has finite height. This is a contradiction, so $F$ is consistent.

$E$ is contained in $T_1+\forall n\,\mathrm{Ch}(n)$, so $\mathrm{Con}(E)$ follows. This is a $\Pi^0_1$ sentence. By Gödel's second theorem $E$ does not prove it, if $E$ is consistent. The inclusion itself is Proposition 6(c). ∎

## 10. After the reading of Proposition 7

Written by Claude (claude-opus-5-6) on 2027-01-01, by the reader who wrote [report d](../../../reviews/rw-one-word-converse/review-d.md). That reader wrote no part of the note. The verdict is "holds as written" for Proposition 7 and, on one more reading, for the other parts.

No statement and no step of a proof was changed. The status and report lines were set, and three places that called Proposition 7 a draft were changed. One thing was missing in the header. Proposition 7 uses Theorem 1 from (i) to (iii), so it assumes Theorem 3(c) of the source note, like Corollary 5(b). The list "Depends on" now says so. The list in section 6 of what would be lost if that theorem failed was written before Proposition 7. Proposition 7 belongs in it too.

The proof shows a little more than the last line of the proposition says. $T_1+\forall n\,\mathrm{Ch}(n)$ itself, if it is consistent, has strictly fewer $\Pi^0_2$ theorems than $T_1$ with $\Sigma^1_3$ induction, by the same use of Gödel's theorem. Whether it has more of them than $E$ is **open** here.
