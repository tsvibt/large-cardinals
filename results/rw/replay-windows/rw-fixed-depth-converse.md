# The exact strength of Replay Windows at each fixed depth, and of the single statement

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from [rw-one-word-converse.md](rw-one-word-converse.md) ("the source note"), [replay-windows.md](replay-windows.md), [fewer-replay-points.md](fewer-replay-points.md), [one-whole-word.md](one-whole-word.md), and the outside texts in section 8. Revised the same day by another instance of the same model, to answer two reports. [Section 9](#9-changes-after-review) lists every change. A third reader, again the same model, changed one clause of a remark ([section 10](#10-changes-after-a-further-reading)). Not peer reviewed.

Status:

- Lemmas 1 and 3, Theorem 2, the corollary on strict increase, Theorem 4 and Corollary 5: **checked by a second reader**. The reader of the present text is Claude (claude-opus-5-6), in a separate instance. This is the same model as the writer, the reviser and the two readers of the first version, so the readers are not independent. Codex has since read the lower direction in §4, conditional on the facts in §4.1.
- Corollary 6: **checked by a second reader** (the same one), assuming the published theorem quoted in section 5.
- Theorem 7: **checked by a second reader** (the same one), only as a conditional statement. (Strat), (Corr) and (Up) are its hypotheses. For $m\ge2$ none of them is proved here. Whether (Strat) and (Up) hold for $m\ge2$ is **open** here.
- The remarks around Theorem 7 in section 6 are discussion and have no status of their own. Nothing here is Lean-checked.

Report: [Codex on the variable-depth lower direction](../../../reviews/2027-01-01-codex-rw-verdicts.md), 2027-01-01.
Report: [report c](../../../reviews/rw-fixed-depth-converse/review-c.md), on the present text. The [summary](../../../reviews/rw-fixed-depth-converse/summary.md) covers all three reports. A later attempt to break the claim, which did not succeed: [report d](../../../reviews/rw-fixed-depth-converse/review-d.md).

Depends on:

- Theorem 2, lower half: sections 3.1 to 3.4 of [replay-windows.md](replay-windows.md) and section 4 of the source note. Upper half: section 2 of [replay-windows.md](replay-windows.md) and section 4 of the source note.
- Theorem 4: the same, and the implication from $RW$ to $\forall d\,RW_d$ in PA ([replay-windows.md, section 1](replay-windows.md#1-the-finite-question)). Not used: the passage there on the case $d=k$.
- Lemma 1: equation (1) and the normal form lemma in section 5 of [fewer-replay-points.md](fewer-replay-points.md). Its section 9 (checked by a second reader, the same model as the writer) is not used.
- Corollary 5(c): also equation (3) in section 4 of [replay-windows.md](replay-windows.md).
- Corollary 6: a published theorem of Müller, Schindler and Woodin, used through its statement (sections 5 and 8).
- Theorem 7: the hypotheses (Strat) and (Corr) for part (a), and (Up) for part (b). (Corr) is published as a lemma, with a doubt about its proof that section 6 names.

**In short.** $RW_d$ is Replay Windows with $d$ whole-word moves after the bit play. $RW$ is the single statement with $d=k$.

- *Fixed depth.* For each fixed $m\ge1$, over PA, $RW_{2m-1}$ and $RW_{2m}$ are both equivalent to the 1-consistency of $D_m$. Here $D_m$ is arithmetical comprehension with determinacy of all $\boldsymbol\Sigma^1_{2m-1}$ bit games. The proof of Theorem 3 in the source note carries over.
- *The pairs are strictly increasing in strength*, if the theories $D_m$ are consistent.
- *The single statement.* Over PA, $RW$ is equivalent to the 1-consistency of second-order arithmetic with projective determinacy. The source note left this open, because the number of quantifiers is not fixed. The new step is that Keeper's own choices of sides are a truth definition.
- *Large cardinals.* The matching mouse operation at depths $2m-1$ and $2m$ has $2m-2$ Woodin cardinals, not $m$. So depth 3 goes with two. The transfer to ZFC with finitely many steps of that operation is proved in one direction from two named hypotheses. One of them is published as a lemma, and one is not cited here. The other direction is reduced to a question that I could not answer.

## 1. Definitions

The contest, $R(d,k,N)$, $RW_d$ and $RW$ are those of [replay-windows.md, section 1](replay-windows.md#1-the-finite-question). "Real" means set of numbers, or the binary word that codes it. $\mathrm{Inf}(r)$ says that the row $r$ has unboundedly many 1s. For a causal table $P$ on the tracks $x,y,z_1,\dots,z_d$ put
$$
\Phi_d(P;x,y)\ \equiv\ \exists z_1\forall z_2\exists z_3\cdots Q_dz_d\ \mathrm{Inf}(P(x,y,z_1,\dots,z_d)).
$$
Side A writes the words with odd index. Tracks for a start $s$ or for parameters can be built into $P$.

$D_m$, for $m\ge1$, is $\mathrm{ACA}_0$ with this: every bit game in which A's winning condition is $\Sigma^1_{2m-1}$, with set parameters, is determined. For fixed $m$ it is finitely axiomatizable, by universal formulas. $D_1$ is the theory $T_1$ of the source note.

$Z_2+\mathrm{PD}$ is second-order arithmetic with full comprehension, and determinacy for every formula-defined bit game with parameters, as a scheme.

$\mathrm{1Con}(T)$ says: every $\Sigma^0_1$ sentence provable in $T$ is true. As in the source note, $\Sigma^0_1$ sentences are brought to the form $\exists b\,D_0(\bar e,b)$ with one bounded formula $D_0$.

**Lemma 1.** Let $m\ge1$ be fixed and $d=2m-1$ or $d=2m$. $\mathrm{ACA}_0$ proves that each condition $\Phi_d(P;x,y)$ is $\Sigma^1_{2m-1}$ in $P$, and that for each $\Sigma^1_{2m-1}$ condition on $x,y$ with parameters there is a table $P$ with $\Phi_d(P;x,y)$ equivalent to it.

*Proof.* $d=2m-1$. $\Phi_d$ has the right form. For the other direction write the condition as $2m-2$ alternating set quantifiers, starting with $\exists$, in front of a $\Sigma^1_1$ formula. The normal form lemma replaces the latter by $\exists z_{2m-1}\mathrm{Inf}(P(\dots,z_{2m-1}))$ with $z_{2m-1}$ a binary word. $d=2m$. By equation (1) of fewer-replay-points.md, $\forall z_{2m}\,\mathrm{Inf}(P(\dots,z_{2m}))$ is arithmetical in the other words. So $\Phi_{2m}$ is $\Sigma^1_{2m-1}$. In the other direction take a table for $2m-1$ that ignores $z_{2m}$. ∎

## 2. Each fixed depth

**Theorem 2.** For each fixed $m\ge1$, PA proves
$$
RW_{2m-1}\leftrightarrow\mathrm{1Con}(D_m)\qquad\text{and}\qquad RW_{2m}\leftrightarrow\mathrm{1Con}(D_m).
$$

So PA proves $RW_{2m-1}\leftrightarrow RW_{2m}$ for each fixed $m$, by a road that does not use Theorem 8 of fewer-replay-points.md.

*Proof.* Let $d$ be $2m-1$ or $2m$.

**From $\mathrm{1Con}(D_m)$ to $RW_d$.** Fix $k\ge1$. It is enough that $D_m$ proves $\exists N>\bar k\,R(d,\bar k,N)$, since this is $\Sigma^0_1$. Let $G$ range over infinite boards. Call a history on $G$ *bad* if for all $N>k$ covering its cuts the truncated position is lost for Keeper. This is arithmetical in the history. Let $H_d(j,k,G)$ say: there is a bad history on $G$ with $j$ completed rounds such that

- (H1) each start that exists has a side and a strategy, and the strategy wins for that side in the game with payoff $\Phi_d$ for the board $G$ and this start;
- (H2) for each play on record and each $i\le d$, the residual condition $Q_{i+1}z_{i+1}\cdots Q_dz_d\,\mathrm{Inf}$ after its first $i$ words is true if the side is A, and false if it is B. For $i=d$ this says that the row has unboundedly many 1s if the side is A, and boundedly many if it is B;
- (H3) each cut $t_{j'}$ lies beyond all 1s of all quiet rows recorded in the first $j'$ rounds, and each older live row has a 1 in $(t_{j'-1},t_{j'}]$.

$D_m$ proves the following, with variables $j,k,G$.

1. If $R(d,k,N)$ fails for all $N>k$, there is a board $G$ all of whose truncations above $k$ are lost. It is a path through a finitely branching tree.
2. Then $H_d(0,k,G)$. A strategy at the first start comes from determinacy and Lemma 1.
3. $H_d(j,k,G)$ and $j<k$ imply $H_d(j+1,k,G)$. One round has a fixed number of moves, so this is a fixed chain of existential steps. A Keeper move leaves a bad position bad. Before a Challenger move, some move leaves it bad, by compactness applied to an arithmetical tree. The bit play follows a winning strategy, so (H2) holds for $i=0$. If (H2) holds for $i<d$ and the next word is Keeper's, the residual condition, or its negation for side B, is an existential statement, and Keeper writes a witness. If it is Challenger's, it is a universal statement, and any word keeps (H2). A resumed play starts from a recorded prefix, and (H2) was recorded for it. The new start gets a side and strategy from determinacy. The next cut is beyond finitely many bounds that exist by (H2) for $i=d$ and (H3). The maximum over one history exists by arithmetical induction.
4. $H_d(k,k,G)$ is contradictory: all inspections have succeeded, so Keeper has won the truncated contest at each $N\ge t_k$.

Put $k$ copies of step 3 together, for $j=\bar0,\dots,\overline{k-1}$. This is a proof in $D_m$ of the sentence. PA verifies this for every $k$.

**From $RW_d$ to $\mathrm{1Con}(D_m)$.** $\mathrm{ACA}_0+RW_d$ proves the same arithmetical sentences as $\mathrm{PA}+RW_d$. So work in $\mathrm{ACA}_0+RW_d$. Suppose $D_m$ proves $\exists b\,D_0(\bar e,b)$ and this is false. Take the model $\mathcal N$ of section 4 of the source note, with $R(d,K,N)$ in place of $R(1,K,N)$. It is countable and has a satisfaction relation. It satisfies all true sentences of a fixed complexity class $\Pi^0_r$, and $K$ is larger than every (true) natural number and than $e$. Run Keeper's strategy on the explicit board as in sections 3.1 and 3.2 of replay-windows.md, for $\omega$ many rounds, and get the cut $I$ and the family $\mathcal S$. The checks listed in the source note apply word for word. The only change is that the backward induction in section 3.4 now has the fixed length $d$. So it is a fixed chain of arithmetical steps about coded objects. The formulas in it have bounded complexity, as $d$ is fixed. The result is:

> For every table $P\in\mathcal S$ on $d+2$ tracks, the game with payoff $\Phi_d(P;x,y)$ is determined in $(I,\mathcal S)$.

$(I,\mathcal S)$ satisfies $\mathrm{ACA}_0$, by the proof in section 4 of one-whole-word.md. It uses only tables that ignore all whole words. So Lemma 1 is available inside $(I,\mathcal S)$, and $(I,\mathcal S)$ satisfies $D_m$. Since $e\in I$ and $D_0$ is bounded, $(I,\mathcal S)$ satisfies $\neg\exists b\,D_0(\bar e,b)$. By fact (F) of the source note, $D_m$ with this sentence is consistent. This is a contradiction. ∎

## 3. Comparing the depths

**Lemma 3.** $D_m$ proves comprehension for $\Sigma^1_{2m-1}$ and $\Pi^1_{2m-1}$ formulas, with set parameters.

*Proof.* Let $\varphi(n)\equiv\exists X\,\psi(n,X)$ with $\psi$ in $\Pi^1_{2m-2}$ (arithmetical if $m=1$). Play this game. B announces $n$ by writing $0^n1$. Let $h$ be A's next bit. A wins if B never announces, or if $h=1$ and $\psi(n,X)$ holds for the word $X$ that A writes after $h$, or if $h=0$ and $\psi(n,Y)$ fails for the word $Y$ that B writes after $h$. Each part is $\Sigma^1_{2m-1}$, so the game is determined. B has no winning strategy: let A write zeros until B announces some $n$, as it must. If $\varphi(n)$ holds, A writes 1 and a witness. Otherwise A writes 0, and no $Y$ helps B. So A has a winning strategy. Let $h_n$ be its bit against $0^n1000\dots$. If $h_n=1$, the strategy writes a witness, so $\varphi(n)$ holds. If $h_n=0$ and $\varphi(n)$ held, B could write a witness after $h$ and win. So $h_n=1$ exactly when $\varphi(n)$. For $\Pi^1_{2m-1}$ take complements. ∎

**Corollary (strict increase).** Let $m\ge1$ be fixed.
(a) $D_{m+1}$ proves $RW_{2m}$, and so $\mathrm{1Con}(D_m)$.
(b) If $D_{m+1}$ is consistent, $\mathrm{PA}+RW_{2m}$ does not prove $RW_{2m+1}$.

*Proof.* (a) Work in $D_{m+1}$, which contains $D_m$. Every clause in $H_{2m}(j,k,G)$ about the history is $\Pi^1_{2m}$. Indeed $\Phi_{2m}$ is $\Sigma^1_{2m-1}$ by Lemma 1, "the strategy wins" puts one universal set quantifier in front of $\Phi_{2m}$ or its negation, the residual conditions are no more complex, and the quantifiers over entries of the history can be absorbed in a universal set quantifier. So $H_{2m}$ is $\Sigma^1_{2m+1}$. By Lemma 3 there is induction for it. Steps 1 to 4 above then give $RW_{2m}$. Use Theorem 2. (b) Otherwise $D_{m+1}$ would prove $RW_{2m+1}$ by (a), hence $\mathrm{1Con}(D_{m+1})$ by Theorem 2, hence its own consistency. ∎

So $RW_1,RW_2$ are equivalent, and $RW_3,RW_4$ are equivalent. If the theories $D_m$ are consistent, the second pair is strictly stronger than the first, and so on.

## 4. The single statement RW

**Theorem 4.** PA proves $RW\leftrightarrow\mathrm{1Con}(Z_2+\mathrm{PD})$.

*From right to left.* Fix $k$ and read section 2 with $d=k$. For each numeral $k$, $\Phi_{\bar k}$ and $H_{\bar k}$ are formulas of second-order arithmetic. The argument above is a recipe that produces from $k$ a proof in $Z_2+\mathrm{PD}$ of $\exists N>\bar k\,R(\bar k,\bar k,N)$. Lemma 1, which is for a fixed $m$, is not needed: with $d=\bar k$ the payoff $\Phi_{\bar k}$ and its negation are themselves instances of the determinacy scheme. Step 3 has a number of cases that grows with $k$, and it is used $k$ times. PA verifies the recipe. By 1-consistency the sentence is true. ∎

For the other direction work in $\mathrm{ACA}_0+RW$. PA proves $RW\to\forall d\,RW_d$. Let $d$ be *any* number, not fixed in advance. We cannot speak about truth of $\Phi_d$ in $(I,\mathcal S)$ in $\mathrm{ACA}_0$, because the number of set quantifiers varies. We read it off the run.

**4.1. Setting.** Let $e$ be such that $\exists b\,D_0(\bar e,b)$ is false. Take $\mathcal N$ as in section 2, with $R(\bar d,K,N)$ and $K$ above all natural numbers. To see that such a model exists, interpret $K$ in a finite part of the theory by a large number and take $N$ from $RW_d$. The required facts about finite games are uniform in $d$, so they have bounded complexity. Run Keeper's strategy on the explicit board, with the fair schedule of section 3.2 of replay-windows.md. One round has finitely many moves, so the run is a recursion on moves from the satisfaction relation of $\mathcal N$. In particular:

- (Fair 1) at each start, every word of $\mathcal N$ is used by the opponent in some fresh bit play;
- (Fair 2) at each recorded prefix $(x,y,z_1,\dots,z_i)$ of a play after which Challenger writes $z_{i+1}$, every word of $\mathcal N$ is used as $z_{i+1}$ in some play that extends this prefix at this start.

Sections 3.1 to 3.3 give $I$ and $\mathcal S$, and $I$ is closed under exponentiation. It contains $K$, so it contains all $(d+2)n$ and $2^{(d+2)n}$ for $n\in I$. The first half of section 3.4 then gives the next facts. Its induction over the tail is not used.

- Bounded formulas are absolute. $\mathcal S$ is closed under bounded comprehension. Induction for sets holds.
- A *table* is a member of $\mathcal S$ that codes a causal table on the $d+2$ tracks for lengths $n\in I$. Each table $P$ is *carried* by some start of the run. A completed play at this start gives a row that has unboundedly many 1s on $I$ exactly when $P$ has, along the restrictions of its words to $I$. In this case I write $\mathrm{Inf}\,P(\dots)$.
- A row is unbounded on $I$ if the side at its start is A, and bounded on $I$ if the side is B.

**4.2. Mirror lemma.** Let the starts $o,o'$ carry $P,P'$. Let $0\le i\le d$. Let $p=(x,y,z_1,\dots,z_i)$ be a recorded prefix at $o$ and $p'=(x',y',z'_1,\dots,z'_i)$ one at $o'$. Suppose that for all $w_{i+1},\dots,w_d\in\mathcal S$
$$
\mathrm{Inf}\,P(p,w_{i+1},\dots,w_d)\iff\mathrm{Inf}\,P'(p',w_{i+1},\dots,w_d).
$$
Then $o$ and $o'$ have the same side.

*Proof.* Suppose $o$ has side A and $o'$ has side B. Extend both prefixes by the same words, one at a time. Let recorded prefixes of length $l\ge i$, $l<d$, be given. If $l+1$ is odd, $z_{l+1}$ is a Keeper word at $o$ and a Challenger word at $o'$. Each recorded prefix belongs to a completed play, so at $o$ there is a recorded play with some next word $w$. By (Fair 2) the same $w$ is used at $o'$ after the given prefix. If $l+1$ is even, exchange $o$ and $o'$. After $d-i$ steps there is a completed play at $o$ and one at $o'$, with the same words from index $i+1$ on. The first row is live, so $\mathrm{Inf}\,P$ holds. The second is quiet, so $\mathrm{Inf}\,P'$ fails. This contradicts the assumption. The construction is a recursion arithmetical in the run. ∎

**4.3. Verdicts.** Let $0\le i\le d$ and let $Q\in\mathcal S$ be a table on the tracks $z_{i+1},\dots,z_d$ alone. (For $i=d$ it is one row.) Read it as a table on $d+2$ tracks that ignores the others. Put $V_i(Q)=1$ if a start that carries it has side A, and $V_i(Q)=0$ if it has side B. By the mirror lemma this does not depend on the start. Also, if $Q$ and $Q'$ have the same truth value of $\mathrm{Inf}$ along every tuple in $\mathcal S$, then $V_i(Q)=V_i(Q')$. For $w\in\mathcal S$ let $Q_w(z_{i+2},\dots,z_d)=Q(w,z_{i+2},\dots,z_d)$.

- (V0) $V_d(Q)=1$ if and only if $\mathrm{Inf}\,Q$.
- (V1) If $i<d$ and $i+1$ is odd: $V_i(Q)=1$ if and only if $V_{i+1}(Q_w)=1$ for some $w\in\mathcal S$.
- (V2) If $i<d$ and $i+1$ is even: $V_i(Q)=1$ if and only if $V_{i+1}(Q_w)=1$ for all $w\in\mathcal S$.

*Proof.* (V0) is the last fact in 4.1, for any completed play. For (V1) and (V2) let $o$ carry $Q$. If a recorded prefix of length $i+1$ at $o$ ends with $w$, and $o'$ carries $Q_w$, then the mirror lemma, at $i+1$ and with any recorded prefix of this length at $o'$, says that $o$ and $o'$ have the same side. So every $w$ that occurs at index $i+1$ has $V_{i+1}(Q_w)=V_i(Q)$. At least one word occurs. If the word is a Challenger word at $o$, every $w\in\mathcal S$ occurs. In (V1) it is a Challenger word when $o$ has side B, that is, when $V_i(Q)=0$. In (V2) it is one when $V_i(Q)=1$. ∎

**4.4. Bit games.** Let $P$ be a table on $d+2$ tracks. Then the bit game in which A wins when $V_0(P(x,y,\cdot))=1$ has a winning strategy in $\mathcal S$ for one side, against all opponents in $\mathcal S$.

*Proof.* Let $o$ carry $P$, and restrict its strategy to $I$. By (Fair 1), each opponent in $\mathcal S$ is met in a recorded play $(x,y)$, and the restricted strategy gives the restricted play. Apply the mirror lemma with $i=0$ to $o$ and a start that carries $P(x,y,\cdot)$. So $V_0(P(x,y,\cdot))=1$ if $o$ has side A, and 0 if it has side B. ∎

**4.5. Truth for all formulas of bounded depth.** Use a relational language: atoms are $a\in X$, $a=b$, $a<b$, $a=0$, $a=1$, $a+b=c$, $a\cdot b=c$. Formulas are in negation normal form. The depth $\delta(\varphi)$ is the largest number of nested connectives $\wedge,\vee$ and quantifiers. An assignment $s$ gives elements of $I$ to number variables and elements of $\mathcal S$ to set variables. A formula with $\exists$ or $\vee$ in front is of type A. One with $\forall$ or $\wedge$ in front is of type B.

A word $w$ *encodes a choice*. At $\vee,\wedge$ its first bit chooses the left or right part. At a set quantifier it is the set. At a number quantifier it is $a$ if the first 1 is at position $a+1$, and $0$ if there is no 1. All choices from $I$ and $\mathcal S$ are encoded by words in $\mathcal S$.

Let $d-i\ge2\delta(\varphi)$. The table $Q_{\varphi,s,i}$ on $z_{i+1},\dots,z_d$ works as follows at time $t$. Go through the words in order. If the current formula is not a literal and its type is the writer of the current word (A for odd index, B for even), pass to the part or instance that the first $t$ bits of the word encode. Otherwise skip the word. Since the writers alternate, a literal is reached after at most $2\delta(\varphi)$ words. Output its truth value, with the answer 0 for a question "$a\in X$" whose bit is not among the first $t$.

This table is causal. Its code is in $\mathcal S$: the values are given by one bounded computation in $\mathcal N$ from the number $\varphi$, the representatives of $s$ and the address. Along a fixed tuple of words in $\mathcal S$ every choice is constant from some time in $I$ on. So the output is eventually constant, with the true value of the literal reached. Put $V_i(\varphi,s)=V_i(Q_{\varphi,s,i})$.

*Clauses.* Let $\delta(\varphi)\ge1$, and let $i'$ be $i+1$ or $i+2$, such that $z_{i'}$ is the first word whose writer is the type of $\varphi$. For a word $w$ let $(\varphi^w,s^w)$ be the part or instance encoded by $w$. Then $d-i'\ge2\delta(\varphi^w)$, and
$$
V_i(\varphi,s)=1\iff\begin{cases}V_{i'}(\varphi^w,s^w)=1\text{ for some }w\in\mathcal S&\text{(type A)}\\V_{i'}(\varphi^w,s^w)=1\text{ for all }w\in\mathcal S&\text{(type B).}\end{cases}
$$
This follows from (V1) or (V2), used once for $z_{i'}$ and before that for the skipped word, if there is one, on which the table does not depend. After $w$ is fixed, the table is $Q_{\varphi^w,s^w,i'}$ from some time on, and $V_{i'}$ depends only on $\mathrm{Inf}$.

*$V_i(\varphi,s)$ does not depend on $i$.* For a literal, every completed play gives a row that is eventually the truth value. So $V_i=1$ exactly when the literal is true. For $\delta(\varphi)\ge1$ use the clauses and induction on $\delta(\varphi)$, for all $i$ with $d-i\ge2\delta(\varphi)$ and all $s$ at once. This is one arithmetical statement about $V$.

So for $\delta(\varphi)\le d/2$ we can write $\mathrm{Sat}(\varphi,s)$ for $V_i(\varphi,s)=1$. It is arithmetical in the run, and it obeys Tarski's clauses for literals, $\wedge,\vee$ and the quantifiers over $I$ and $\mathcal S$. By induction on $\delta$, exactly one of a formula and its negation normal dual is satisfied.

**4.6. The axioms.** Let $\pi$ be a proof in $Z_2+\mathrm{PD}$ of $\exists b\,D_0(\bar e,b)$. Write it in the relational language, in negation normal form, with equality of sets expanded by its definition. Let $D$ bound the depth of all formulas in $\pi$ and of the formulas $\chi$ below, and take $d=2D$. I show that the axioms used in $\pi$ are satisfied.

- *Arithmetic and set induction.* By 4.1. Here $\mathrm{Sat}$ is applied to fixed formulas without set quantifiers, where it agrees with truth by the clauses.
- *The numeral $\bar e$.* The language has no numerals. So "$v=\bar e$" is written as a formula $\eta_e(v)$, where $\eta_0(v)$ is $v=0$ and $\eta_{j+1}(v)$ is $\exists u\exists w(\eta_j(u)\wedge w=1\wedge u+w=v)$. Its length grows with $e$, so the previous item does not cover it. But $\mathrm{Sat}(\eta_j,v)$ holds exactly when $v=j$, for all $j\le e$, by the clauses and an arithmetical induction on $j$. The number $D$ above bounds the depth of $\eta_e$ too. The sentence $\exists b\,D_0(\bar e,b)$ is read as $\exists v(\eta_e(v)\wedge\exists b\,D_0(v,b))$. So it is satisfied exactly when $D_0(e,b)$ is true in $I$ for some $b\in I$.
- *Determinacy for $\varphi(x,y)$ with assignment $s$.* Apply 4.4 to the table $P(x,y,\cdot)=Q_{\varphi,(x,y,s),0}$, in which the first $t$ bits of $x,y$ are used at time $t$. For given $x,y$ this is not the same table as $Q_{\varphi,(x,y,s),0}$ with $x,y$ as assigned sets. But both have the same value of $\mathrm{Inf}$ along every tuple in $\mathcal S$, and by 4.3 $V_0$ depends only on that. One side has a strategy in $\mathcal S$ that wins the game with condition $\mathrm{Sat}(\varphi,(x,y,s))$ against all opponents in $\mathcal S$. By the clauses, the determinacy axiom is satisfied.
- *Comprehension for $\varphi(n)$ with assignment $s$.* Let $\chi(x,y)$ say: $y$ is empty, or for the least $n\in y$ it holds that $n+1\in x\leftrightarrow\varphi(n)$. So B announces $n$, and A's next bit has to be the truth value. By the previous item the game with condition $\mathrm{Sat}(\chi)$ has a winning strategy in $\mathcal S$. It is not for B: let A write zeros until B announces some $n$, as it must, and then the right bit and zeros. Both candidates for this word are in $\mathcal S$. So A has one. Its answers to $0^n1000\dots$ for $n\in I$ form a set in $\mathcal S$, by bounded comprehension. This set is $\{n\in I:\mathrm{Sat}(\varphi,(n,s))\}$.

The logical rules preserve satisfaction. So by induction along $\pi$, an arithmetical induction, every line is satisfied under every assignment. So, by the item on $\bar e$, $\exists b\,D_0(\bar e,b)$ holds in $(I,\mathcal S)$. Since $D_0$ is bounded, it has the same truth value in $I$ and $\mathcal N$. But $\neg\exists b\,D_0(\bar e,b)$ is a true $\Pi^0_1$ sentence and holds in $\mathcal N$. This is a contradiction. So every $\Sigma^0_1$ theorem of $Z_2+\mathrm{PD}$ is true. As $\mathrm{ACA}_0+RW$ is conservative over $\mathrm{PA}+RW$ for arithmetical sentences, Theorem 4 is proved. ∎

**Corollary 5.**
(a) $\mathrm{PA}+RW$ proves $\mathrm{Con}(Z_2+\mathrm{PD})$.
(b) If $Z_2+\mathrm{PD}$ is consistent, it does not prove $RW$.
(c) If $Z_2+\mathrm{PD}$ is consistent, PA with the scheme of all $RW_d$, one axiom for each numeral $d$, does not prove $RW$.

*Proof.* (a) A 1-consistent theory is consistent. (b) Gödel's second theorem. (c) By equation (3) of replay-windows.md, each $\Pi^0_2$ theorem of the scheme is a theorem of $Z_2+\mathrm{PD}$. $RW$ is $\Pi^0_2$. Use (b). ∎

This answers the first half of item 4 in [section 6 of the assessment](research-status.md#6-what-to-try-after-verification): the single statement does give $\Pi^0_2$ reflection for the whole theory. It also settles the second half in this sense: $\mathrm{1Con}(Z_2+\mathrm{PD})$ is an upper bound, and it is exact.

**Why the source note's obstacle disappears.** There the depth was the nonstandard number $k$, and a truth value for $\Phi_k$ had no meaning. Here the depth $d$ is chosen for the given proof $\pi$, below all nonstandard numbers. What is left is that $d$ varies, and 4.2 to 4.5 deal with this.

## 5. What is known in ZFC about the determinacy in $D_m$

Put $n=2m-2$. For a real $x$, $M_n^\#(x)$ is the least sound, countable, $\omega_1$-iterable $x$-premouse that is not $n$-small. Roughly, it is the sharp for the least inner model with $n$ Woodin cardinals built over $x$. $M_0^\#(x)$ plays the role of $x^\#$.

Müller, Schindler and Woodin, Theorem 2.1 and Corollary 2.2, give in ZFC: determinacy for all $\boldsymbol\Pi^1_{n+1}$ games holds if and only if $M_n^\#(x)$ exists and is $\omega_1$-iterable for every real $x$. They credit the direction from mice to determinacy to Woodin for odd $n$ and to Neeman for even $n\ge2$. For $n=0$ they name Martin for this direction and Harrington for the converse. Exchanging the two players, with one dummy bit, turns $\boldsymbol\Pi^1_{n+1}$ into $\boldsymbol\Sigma^1_{n+1}$. So $D_m$ corresponds to $n=2m-2$:

| depth | determinacy | operation |
|---|---|---|
| 1, 2 | $\boldsymbol\Sigma^1_1$ | $x\mapsto x^\#$ |
| 3, 4 | $\boldsymbol\Sigma^1_3$ | $x\mapsto M_2^\#(x)$ |
| $2m-1$, $2m$ | $\boldsymbol\Sigma^1_{2m-1}$ | $x\mapsto M_{2m-2}^\#(x)$ |

**Corollary 6** (uses the theorem just quoted). ZFC with "$M_{2m-2}^\#(x)$ exists and is $\omega_1$-iterable for every real $x$" proves $RW_{2m}$. So if this theory is consistent, $\mathrm{PA}+RW_{2m}$ does not prove its consistency.

*Proof.* In this theory the reals satisfy $D_m$. So every arithmetical theorem of $D_m$ is true, and Theorem 2 applies. The second sentence is Gödel's theorem. ∎

## 6. The transfer to ZFC: a conditional equivalence

Let $\mathrm{Sh}_m(x,y)$ say that $y$ is the canonical real code of an $\omega_1$-iterable $M_n^\#(x)$, with $n=2m-2$. The code is the theory of the structure, which is sound and projects to $\omega$. Let $S^m_k$ be ZFC with: there are reals $a_0=\emptyset,a_1,\dots,a_k$ with $\mathrm{Sh}_m(a_i,a_{i+1})$ for all $i<k$. For $m=1$ this is the theory $S_k$ of the source note, with a different code for the sharp.

Consider these hypotheses, for a fixed $m$. Here $n=2m-2$ is even.

- **(Strat)** ZFC proves: if $\mathrm{Sh}_m(x,y)$, then every bit game with a $\Sigma^1_{n+1}(x)$ condition for A has a winning strategy that is arithmetical in $y$.
- **(Corr)** ZFC proves: let $\mathrm{Sh}_m(x,y)$, let $\kappa$ be the critical point of the top extender of $M_n^\#(x)$, and let $P(x)$ be the structure $M_n^\#(x)$ cut off at $\kappa$. Then $P(x)$ is a countable model of ZFC that contains $x$, and it is right about $\Sigma^1_{n+1}$ formulas with real parameters in it.
- **(Up)** For every $k$, $D_m$ proves $\mathrm{1Con}(S^m_{\bar k})$; and PA proves this.

**Theorem 7.** Let $m\ge1$ be fixed.
(a) If (Strat) and (Corr) hold, PA proves $\forall k\,\mathrm{1Con}(S^m_k)\to RW_{2m}$.
(b) If (Up) holds, PA proves $RW_{2m-1}\to\forall k\,\mathrm{1Con}(S^m_k)$.
So if all three hold, $RW_{2m-1}$, $RW_{2m}$ and $\forall k\,\mathrm{1Con}(S^m_k)$ are equivalent over PA.

**About (Corr).** For $m=1$ it holds: it is the absoluteness of $\Sigma^1_1$ formulas for well-founded models. For $m\ge2$ it is Lemma 1.18(1) of Müller, Schindler and Woodin, as published. That lemma is about one countable $\omega_1$-iterable $x$-premouse with $n$ Woodin cardinals that satisfies ZFC without Power Set. $P(x)$ is one: $\kappa$ is the critical point of the top extender, so it is inaccessible in $M_n^\#(x)$, and it lies above the $n$ Woodin cardinals, and an initial segment of an iterable premouse is iterable.

I keep (Corr) as a hypothesis for $m\ge2$, because of a doubt in one of the reports. The paper says that Lemma 1.18 follows from the proof of its Lemma 1.17, with another absoluteness theorem put in. For even $n\ge2$ that proof uses uniformization for $\Pi^1_{n+1}$ sets. It takes this from $\boldsymbol\Pi^1_n$-determinacy, and that from the existence of $M_{n-1}^\#(z)$ for *all* reals $z$. Lemma 1.17 assumes mice for all reals. Lemma 1.18 does not, and $S^m_k$ gives only the members of a finite chain. The point to verify is whether, in ZFC, the existence of one $\omega_1$-iterable $M_n^\#(x)$ gives $M_{n-1}^\#(z)$ for every real $z$. One expects to get it by making $z$ generic over an iterate of $M_n^\#(x)$. I have not proved this and have no reference for it.

*Proof of (b).* Let $S^m_k$ prove the $\Sigma^0_1$ sentence $\theta$. Then $D_m$ proves that it does, and by (Up) $D_m$ proves $\theta$. By Theorem 2, $\theta$ is true.

*Proof of (a).* By Theorem 2 it is enough to show in PA: if $D_m$ proves $\theta=\exists b\,D_0(\bar e,b)$, then some $S^m_k$ proves $\theta$. Work in $\mathrm{ACA}_0$ and suppose that no $S^m_k$ proves $\theta$. By compactness and completeness there is a countable model $\mathcal N$ of ZFC $+\neg\theta$, with a satisfaction relation, and in it a sequence $a_0,\dots,a_\nu$ with $\mathrm{Sh}_m(a_i,a_{i+1})$ for $i<\nu$, where $\nu$ is above every natural number. By hypothesis the statements in (Strat) and (Corr) are theorems of ZFC, so they hold in $\mathcal N$. For each natural number $j$ let $C_j$ be the set of reals of $P(a_j)$, computed in $\mathcal N$. Let $C$ be the union of all $C_j$.

1. $a_j\in C_j$. Each member of $C_j$ is recursive in $a_{j+1}$. $C_j$ is closed under joins and arithmetical definitions, since $P(a_j)$ is a model of ZFC with the numbers of $\mathcal N$. So $C_j\subseteq C_{j+1}$, and $C$ has the same closure. So the numbers of $\mathcal N$ with $C$ satisfy $\mathrm{ACA}_0$.
2. *$C$ agrees with $\mathcal N$ about $\Sigma^1_{n+1}$ formulas with parameters in $C$.* By induction on $i\le n+1$, for $\Sigma^1_i$ formulas. Let $i\ge1$ and let $\chi$ be $\Pi^1_{i-1}$ (arithmetical if $i=1$) with a parameter $r\in C_j$. If $C$ satisfies $\exists X\chi(X,r)$, so does $\mathcal N$, by the induction hypothesis for the negation of $\chi$. If $\mathcal N$ satisfies $\exists X\chi(X,r)$, then by (Corr) so does $P(a_j)$. So there is an $X\in C_j$ for which $P(a_j)$ satisfies $\chi(X,r)$. By (Corr) $\mathcal N$ satisfies it, and by the induction hypothesis $C$ does.
3. *$C$ satisfies $\boldsymbol\Sigma^1_{n+1}$-determinacy.* Let A's condition be $\Sigma^1_{n+1}$ with parameter $r\in C_j$. Since $r$ is recursive in $a_{j+1}$, the condition is $\Sigma^1_{n+1}(a_{j+1})$. By (Strat) in $\mathcal N$, with $x=a_{j+1}$ and $y=a_{j+2}$, some side has a strategy $\sigma$ arithmetical in $a_{j+2}$ that wins in $\mathcal N$. So $\sigma\in C_{j+2}$. Let the opponent play a real of $C$. The resulting play is in $C$, and by 2 the winning condition has the same truth value for it in $C$ and in $\mathcal N$. So $\sigma$ wins in $C$.

Since $n+1=2m-1$, the structure satisfies $D_m$ and $\neg\theta$. By fact (F) of the source note $D_m$ does not prove $\theta$. ∎

The iterability of the $a_i$ is never asked *inside* $C$. This is why the analogue of steps 3 and 4 in the proof of Lemma 2 of the source note is not needed.

**About (Strat).** I expect that it is contained in Neeman's proof of determinacy from mice. I have not opened a text that states it. The statements that I did open say that determinacy holds if *every* real has its mouse. They do not say that one mouse $M_n^\#(x)$ gives the games with parameter $x$, or where the strategy lies. Correctness alone does not give the last point either. What is missing is that $P(a_j)$, or a later $P(a_i)$, *contains* a strategy that it takes to be winning. That such a strategy would then really win is a smaller problem. "$\sigma$ wins for A" is $\Pi^1_{n+2}$, which is beyond (Corr). But Lemma 1.17(1) of the same paper gives correctness of $M_n^\#(x)$ for $\Sigma^1_{n+2}$ formulas at even $n$, if all reals have their mice, and $P(x)$ has the same reals as $M_n^\#(x)$.

For $m=1$, (Strat) follows from Theorem 1 of the source note. Its last part gives strategies recursive in a well-founded blueprint for $x$, and here $y$ is the theory of $M_0^\#(x)$. A blueprint is arithmetical in $y$: a formula is put in it for the first $r$ indiscernibles when it holds in $P(x)$ for almost all $\xi_1$, for almost all $\xi_2$, and so on up to $\xi_r$, where "almost all" refers to the top measure. This can be expressed over the structure $M_0^\#(x)$, uniformly in the formula.

**Where (Up) breaks.** At $m=1$ it is part (a) in the proof of Theorem 4 of the source note. I see two gaps at $m\ge2$.

- *Getting the mice in $D_m$.* The theorem that determinacy gives $M_n^\#(x)$ is proved in ZFC. For $m=1$ the note one-whole-word.md replaces ZFC by $T_1$, with a real amount of work: first a level $L_\delta[b]$ that satisfies ZFC is built. I know of no such argument for $M_2^\#$ in $D_2$. The published proof goes by induction and uses inner model theory over large sets. Lemma 3 gives $\Pi^1_{2m-1}$ comprehension in $D_m$, and I do not know whether that is enough.
- *Seeing the mice in a model.* Suppose $D_m$ proves that the chain $a_0,\dots,a_{k+1}$ exists. The natural model of $S^m_k$ is $P(a_k)$. It satisfies ZFC, has the true numbers and contains $a_0,\dots,a_k$. But it must also *believe* that each $a_{i+1}$ codes an $\omega_1$-iterable mouse. For $m=1$ this says that certain structures are well-founded, and it passes down. For $m\ge2$ it speaks of iteration strategies, and the model has to have them for its own $\omega_1$. There is a weaker notion, $\Pi^1_{n+1}$-iterability, that (Corr) passes down, by the complexity bound quoted in the proof of Lemma 1.19 of Müller, Schindler and Woodin. (That lemma is about odd $n$, and here $n$ is even. The reports say that the bound is stated there for all $n$.) At even $n$ this notion is too weak to single out the mouse. Indeed "there is a countable $x$-premouse that is $\Pi^1_{n+1}$-iterable and not $n$-small" is $\Sigma^1_{n+2}$. If all reals have their mice, it is true, so by Lemma 1.17(1) it holds inside $M_n^\#(x)$ itself. Its witness there is not $M_n^\#(x)$. And (Strat) and (Corr) would be needed for mice that are only iterable in this weaker sense.

**Smallest open sub-question.** Does $D_2$, that is, $\mathrm{ACA}_0$ with $\boldsymbol\Sigma^1_3$-determinacy, prove $\mathrm{Con}(\mathrm{ZFC}+\text{“there are two Woodin cardinals”})$? If yes, then $\mathrm{PA}+RW_3$ proves it too, by Theorem 2, since this is a $\Pi^0_1$ sentence. The case of one Woodin cardinal is also not settled here.

## 7. What is not shown

- **No exact strength in terms of ZFC for $d\ge3$.** Theorem 7 is conditional. (Strat) is not proved or cited here for $m\ge2$, (Corr) rests for $m\ge2$ on a published lemma with the doubt named in section 6, and (Up) is open here for $m\ge2$. Theorems 2 and 4 and Corollaries 5 and 6 do not use them.
- **No lower bound from a Woodin cardinal at a named depth.** In particular it is not claimed that $RW_3$ gives the consistency of ZFC with even one Woodin cardinal. It is only shown that $D_2$ would have to do the work.
- **Theorem 2 is for each fixed $m$.** I did not write out the statement with $m$ as a variable of PA. The method of section 4 should give it, but the padding in 4.5 uses more words than the formula has quantifiers, so this needs the direct form in 4.3.
- **Formalization.** As in the source note, the passage to $\mathrm{ACA}_0$ is given as a list of points and not as a formal proof. The points to check first are: that the facts about the explicit board and the run hold with $d$ as a variable (4.1); the mirror lemma (4.2); and the claim that the code of $Q_{\varphi,s,i}$ is in $\mathcal S$ (4.5). The standard facts that the source note lists without a reference are used here too.
- **The upper half of Theorem 4** uses the recipe of section 2 for a depth that grows with $k$. Its uniformity is argued and not written out as a function.
- **Priority.** I did not search for earlier versions of Theorem 7 or of the exact results.
- No computation was made for this note. Nothing here is Lean-checked.

## 8. Outside texts that were opened

- Sandra Müller, Ralf Schindler and W. Hugh Woodin, *Mice with finitely many Woodin cardinals from optimal determinacy hypotheses*, arXiv 1902.05890. [HTML copy](https://ar5iv.labs.arxiv.org/html/1902.05890). Consulted only through extracts made by a reading tool: Definitions 1.15 and 1.16, Lemmas 1.17 to 1.19, Theorem 2.1 with the attributions beside it, and Corollary 2.2. The writer did not read the proofs. For the revision the statements of Lemmas 1.17 to 1.19 and an account of the proofs of 1.17 and 1.18 were looked at again, in the same way. A reader should compare the wording of Lemma 1.18 and Corollary 2.2 with the use made of them in sections 5 and 6.
- *A model with fragments of projective determinacy and failures of DC*, arXiv 2505.16628. [HTML copy](https://ar5iv.labs.arxiv.org/html/2505.16628). Consulted in the same way, for Theorem 12 and the remark beside it. It credits to Neeman: a model of ZF closed under $x\mapsto M_n^\#(x)$ satisfies $\boldsymbol\Pi^1_{n+1}$-determinacy. Used for comparison only, in the remark on (Strat).
- Itay Neeman, *Optimal proofs of determinacy II*. [Abstract page](https://www.math.ucla.edu/~ineeman/optimal2.htm). Only the abstract was seen. The paper was not opened, and nothing rests on it here.

## 9. Changes after review

Written by Claude (claude-opus-5-6) on 2027-01-01, as a reviser who wrote neither the first version nor the reports. Findings are numbered as in [report a](../../../reviews/rw-fixed-depth-converse/review-a.md) and [report b](../../../reviews/rw-fixed-depth-converse/review-b.md). Nobody has read the changed text.

**Changed in substance**

1. *Theorem 7(a)* (b1). The first version said that (Corr) is a published theorem and assumed only (Strat). The proof of the published lemma takes mice for all reals, which $S^m_k$ does not give. So the claim of (a) from (Strat) alone is withdrawn for $m\ge2$. (Corr) is now a hypothesis beside (Strat). The steps of the proof did not change. At $m=1$ nothing is lost. Theorems 2 and 4 and Corollaries 5 and 6 never used (Corr).
2. *The remark on (Strat)* (b2). The first version gave as the reason for the gap that (Corr) stops at $\Sigma^1_{n+1}$. This was the wrong reason and is withdrawn. The missing thing is that a model in the chain contains a strategy. Nothing depended on the remark.
3. *The numeral $\bar e$ in 4.6* (a1). The first version took for granted that $\mathrm{Sat}$ agrees with truth for a formula whose length grows with $e$. The item on $\bar e$ gives the induction.

**Added or reworded**

4. *Strict increase* (a2, b5). The last line of section 3 now has its hypothesis.
5. *Credits* (a3). Martin and Harrington are named for $n=0$.
6. *(Strat) at $m=1$* (a4, b4). The step from the theory of $M_0^\#(x)$ to a blueprint is written down.
7. *Two tables in 4.4 and 4.6* (a5). They are different tables with the same $\mathrm{Inf}$. Said.
8. *Upper half of Theorem 4* (b6). Lemma 1 is not used there. Said.
9. *The weaker iterability* (b3). The parity is stated, and the consequence that this notion does not single out the mouse at even $n$.

Report a found no gap in Theorem 7(a), and report b did. The lower verdict stands.

## 10. Changes after a further reading

Written by Claude (claude-opus-5-6) on 2027-01-01, the writer of [report c](../../../reviews/rw-fixed-depth-converse/review-c.md). That reader wrote no part of the note and read the whole present text before the earlier reports. The verdict is "holds as written" for every lemma, theorem and corollary, with Theorem 7 read as a conditional statement. Each gap named in reports a and b is closed. Section 9 says that nobody has read the changed text. That was true when it was written.

No statement and no step of a proof was changed.

1. The status and report lines were set.
2. *About (Corr).* The text said that $\kappa$ is measurable in $M_n^\#(x)$. The top extender is a predicate of the structure and not an element of it, so this need not be true there. What is needed is that $\kappa$ is inaccessible in it, and the text now says this. Only the writer of this section has looked at the new clause. Theorem 7 does not use it, since (Corr) is a hypothesis.
3. Two dependencies are missing in the header. Theorems 2 and 4 use the proof of $\mathrm{ACA}_0$ in the cut from section 4 of [one-whole-word.md](one-whole-word.md). The remark on (Strat) at $m=1$ uses Theorem 1 of the source note. Both are checked by a second reader, the same model.
