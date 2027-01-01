# The first letter in the compiler for Greedy Words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the sources listed next. Revised the same day by a later job of the same model after two reports ([section 12](#12-changes-after-review)). Not peer reviewed.

Status: checked by a second reader, for Lemmas 0 to 4, Theorem 1, Theorem 2 and the corollary in section 6. Two readings, both by Claude (claude-opus-5-6), the same model as the writer. The lower bound in section 9 is **not** covered. It is a draft, because it also uses sections 6 to 8 of the source note V, which are a draft.
Report: [summary](../../../reviews/gw-first-letter/summary.md) of [report a](../../../reviews/gw-first-letter/review-a.md) and [report b](../../../reviews/gw-first-letter/review-b.md)

Depends on: the statement of [GW](../../../principles/gw.md). Theorems 1 and 2 use nothing else. Section 9 combines them with sections 6 to 8 of [Greedy words and Vopěnka cardinals](Vopenka-greedy-words.md), which are a draft.

Made from: that note, called **V** below, mainly its section 5; the last section of [an ordered graph and its binary relations](../../vopenka/greedy-words-swaps/lower.md), where the repair is stated in a paragraph; and the [summary](../../../reviews/2026-12-31-claude-gw-vopenka-bounds-summary.md) of two readings of V, which names the gap. Beside this note: [first_letter_check.py](first_letter_check.py).

## 0. The problem and the result

The lower bound in V turns questions about an ordered set into long words. A greedy rule keeps or drops each word, and the answer to a question is whether its word is kept. The first position of a word may hold a parameter $z$. Some questions call relations that are defined by recursion, and those relations are themselves computed by words. V does not say what stands in the first position during such a call. There are two readings, and each needs something that V does not give.

* **The first position is reset to the least tag** (tags are fixed letters that encode the state of the computation). If $z$ is below that tag, the new word comes later in the dictionary. A word can only be blocked by an earlier word, so the call fails.
* **The first position keeps $z$.** Then the recursion is carried out once for each $z$. The order may be ill-founded, and there a recursion may have several solutions (section 8 has an example). So the results for two values of $z$ may differ.

The repair takes the first letter of the whole order as the least tag and resets the first position to it in the first step. This note writes out the repaired compiler completely: every state, every pattern, and a proof that does not use well-foundedness.

**Main claim.** For every finite program of guarded recursions and every finite list of first-order questions there are a word length $d$ and a finite pattern list as follows. In every linear order with first letter $\tau$, partial product $J$ and a kept set $K$ that obeys the greedy rule and has first blockers, the kept words define relations that satisfy all equations of the program, and every root word $W_j(z,\vec u)$ is kept exactly when question $j$ is true of $z,\vec u$. The relations do not depend on $z$. This is Theorem 1. Theorem 2 transfers the questions along the rows of GW, with $z$ unmoved.

## 1. Setting

**Base theory.** ZFC, as in V. The proofs of Theorems 1 and 2 are elementary. The only inductions are on finite syntax, never along the order.

**Greedy structures.** Fix $d\ge2$ and a finite list $\mathcal P$ of patterns. A pattern is a set of pairs $(s,t)$ with $s,t\in\{1,\dots,d+1\}$. A *greedy structure* for $(d,\mathcal P)$ is $(L,<,J,K)$ where

* $<$ is a linear order of $L$ with a first letter, called $\tau$. It need not be well-founded.
* $J$ is the graph of a partial function $(x,y)\mapsto xy$ on $L$. For a word $w\in L^d$ put $w_{d+1}=w_{d-1}w_d$ if that product is defined.
* $K\subseteq L^d$. Words are ordered lexicographically. Write $w\to v$ if $v<w$ and, for some pattern in $\mathcal P$, $w_s=v_t$ for all its pairs $(s,t)$, with both letters present.
* **(K1)** $w\in K$ if and only if there is no $v\in K$ with $w\to v$.
* **(K2)** If $w\notin K$, there is a lexicographically least $v\in K$ with $w\to v$. Call it $r(w)$.

**Lemma 0 (the limit structure of V).** Let witnesses of $\mathsf{GW}_m$ for one list $(d,\mathcal P)$ and unbounded $n$ be given. Let $L$ be the union of the standard stages $X_k$ of a nonprincipal ultraproduct, as in V, section 5, with the induced $<,J,K$. Then $(L,<,J,K)$ is a greedy structure. Its first letter is the first letter of the whole alphabet. Moreover let $I$ be an interval, $i\ge1$ standard, $c=b_i$ the maximum of $X_i\cap I$, and $t\in L\cap I$ with $t\ge c$. Then there is $a\in L$ such that

1. $ax$ is defined and in $L$ for every $x\in L$ with $x\le t$, and $x\mapsto ax$ is strictly increasing there;
2. $ax=x$ for $x<c$, and $ac>t$, and $at\in I$;
3. for every $w\in L^d$ with all letters $\le t$: $w\in K\iff (aw_1,\dots,aw_d)\in K$;
4. for every $z\in X_{i-1}$ and all $w_2,\dots,w_d\le t$ in $L$: $(z,w_2,\dots,w_d)\in K\iff(z,aw_2,\dots,aw_d)\in K$.

*Proof.* A letter of $L$ lies in a standard stage. A word over $L$ therefore lies in $X_k^d$ for a standard $k$, so it is in the dictionary. By the one-step condition its first kept match lies in $X_{k+1}^d$, and a defined product of two letters of $X_k$ lies in $X_{k+1}$. Hence products and comparison letters computed in $L$ are those of the ambient structure. If $w\notin K$, its first blocker is over $L$ and is the least among all kept matches, which gives (K2) and one half of (K1). If $w\in K$, no earlier kept word at all is matched, in particular none over $L$. The first letter of the alphabet starts the first interval, so it is in $X_0$.

For the rows: $t$ lies in some $X_k$ with $k$ standard, so $t\le b_j$ for some standard $j>i$. Take the row name $a\in X_{j+1}$ of requirement 3 of GW. It acts on $X_{n-1}\cap(-\infty,b_j]$, and $n$ is nonstandard, so this set contains every letter of $L$ up to $b_j$. Each value is a product of two letters of standard stages, so it is in $L$. Requirement 3 gives items 1, 3, 4, and $b_j<ac$, hence $ac>t$. Finally $t<ac\le at\le ab_j\in I$, and $I$ is convex, so $at\in I$. ∎

**Programs.** The formulas are built from the atoms
$$s<t,\qquad s=t,\qquad st=r,\qquad R(s;\vec t\,)$$
by $\neg,\vee,\exists$. Each of $s,t,r$ and each entry of $\vec t$ is a variable or one of the constants $\mathsf c_0,\dots,\mathsf c_N$. The other connectives and $\forall$ are abbreviations. In $R(s;\vec t\,)$ the letter $s$ is called the *stage*. A *program* consists of

* finitely many *blocks* $1,\dots,p$ of relation symbols. Each symbol $R$ of block $i$ has one *body*, a formula $\varphi_R(\alpha;x_1,\dots,x_r)$. The body may call symbols of blocks $<i$ at any stage, and symbols of block $i$ itself;
* finitely many *questions* $\Theta_1,\dots,\Theta_q$, each a formula $\Theta_j(z,u_1,\dots,u_e)$ that may call every symbol.

**Guards.** For a formula $G$ inside a body of block $i$, let $G^{\alpha}$ be $G$ with every call $R(s;\vec t\,)$ of a symbol of the same block $i$ replaced by $(s<\alpha\wedge R(s;\vec t\,))$. So a call at a stage that is not smaller counts as false.

**Theorem 1.** For every program there are $d$ and a finite list $\mathcal P$ as follows. Let $(L,<,J,K)$ be any greedy structure for $(d,\mathcal P)$ and let $\tau=t_0<t_1<\dots<t_N$ be letters of $L$, where $N$ depends only on the program. Interpret $\mathsf c_i$ as $t_i$. Then there are words $\mathrm{ent}_R(\alpha,\vec x)$ and $W_j(z,\vec u)$, given by explicit formulas, such that for the relations
$$R(\alpha;\vec x)\ :\Longleftrightarrow\ \mathrm{ent}_R(\alpha,\vec x)\in K \tag{1}$$
the following hold.

* **(a)** $R(\alpha;\vec x)\iff\varphi_R^{\alpha}(\alpha;\vec x)$ for all $\alpha,\vec x\in L$ and every symbol $R$.
* **(b)** $W_j(z,\vec u)\in K\iff L\models\Theta_j(z,\vec u)$ for all $z,\vec u\in L$, including $z<t_1$ and $z=\tau$.
* **(c)** Let $\exists x\,G$ occur in a question. For every assignment of letters to its free variables, if some $x$ makes $G$ true, then there is a least such $x$. Let $\exists x\,G$ occur in a body. For every stage $\alpha\in L$ and every assignment of letters to its free variables, if some $x$ makes $G^\alpha$ true, then there is a least such $x$. (The guards in $G^\alpha$ mention $\alpha$ even where $\alpha$ is not free in $G$.)
* **(d)** The word $\mathrm{ent}_R(\alpha,\vec x)$ depends only on $R,\alpha,\vec x$ and $t_0,\dots,t_N$. So (1) defines one relation, the same in the evaluation of $W_j(z,\vec u)$ for every $z$.

Part (a) says only that the relations solve their equations. It does not say that the solution is unique, and no later step uses uniqueness.

## 2. Registers

A word is divided into registers, in this order.

| register | positions | content |
|---|---|---|
| $Z$ | 1 | the parameter $z$ in a root word, $\tau$ in every other word that is reached |
| $T_0,\dots,T_N$ | $N+1$ | the tags $t_0=\tau<t_1<\dots<t_N$, never changed |
| $\mathrm{PH}$ | $\ell$ | the phase, a number written with $\ell$ tags |
| $\mathrm{ST}$ | 1 | the stage |
| $\mathrm{GA}$ | $\ell$ | the gate, a number written with $\ell$ tags |
| $D_0,\dots,D_k$ | $k+1$ | data |
| $U,V$ | 2 | the two factors of a product test |
| $E=UV$ | extra | the comparison letter $w_{d+1}$ |

A number $x<(N+1)^\ell$ is written in base $N+1$ with $\ell$ digits, the digit $h$ being the letter $t_h$. Lexicographic order of such blocks is the order of the numbers, because $t_0<\dots<t_N$. One may take $\ell=1$ and many tags, as V does. The program below is small in tags when $\ell$ is larger, which helps in tests. Choose $N\ge1$ at least as large as the constants in the program need, and then $\ell$ so large that all phases and gates below are smaller than $(N+1)^\ell$.

V also has a comparison register and a flag register. They are not needed. The comparison is done in the stage register in a phase of its own, and a final state is a state without outgoing patterns.

**Variables.** In each body and each question rename the bound variables so that all variables are different. In a body, $\alpha$ is read from $\mathrm{ST}$, the argument $x_i$ from $D_i$, and every bound variable from a data register of its own after these. In a question, $z$ is read from $D_0$, $u_i$ from $D_i$, and bound variables again from registers of their own. Write $\rho(s)$ for the position from which the term $s$ is read. For a constant, $\rho(\mathsf c_i)=T_i$.

**States.** A state is a pair (phase, gate). Distinct states below have distinct pairs.

* *Phase 0* has three states: $O_0$ with gate 0, $O_1$ with gate 1, $\top$ with gate 2.
* *Phase $i$*, $1\le i\le p$, belongs to block $i$. *Phase $p+1$* belongs to the questions. For every occurrence of a subformula $G$ in a body or question of this phase there are two states $[G]$ and $[G]^*$. (For $\neg$ and $<$ the second is not used.) Number the gates so that $[G]^*$ is below $[G]$, and both $[G']$ and $[G']^*$ are below $[G]^*$ when $G'$ is an immediate subformula of $G$. Above all these gates put one gate $\mathrm{pre}_R$ (or $\mathrm{pre}_j$) for each body (or question) of the phase. In phases $1,\dots,p$ put above all of those one gate $\mathrm{ent}_R$ for each symbol $R$ of the block.
* *Phase $p+2$* has the states $\mathrm{root}_j$ with gate $j$.

**Words.** For a state $\lambda$ in phases $0,\dots,p+1$, letters $\alpha$ and $\delta=(\delta_0,\dots,\delta_k)$, let $\langle\lambda;\alpha;\delta\rangle$ be the word with $Z=\tau$, the tags, phase and gate given by $\lambda$, $\mathrm{ST}=\alpha$, $D_i=\delta_i$ and $U=V=\tau$. Call these the *state words*. For $\lambda=\top$ also allow any letters in $U,V$. Put
$$\mathrm{ent}_R(\alpha,\vec x)=\langle\mathrm{ent}_R;\alpha;(\tau,x_1,\dots,x_r,\tau,\dots,\tau)\rangle .$$
Let $W_j(z,\vec u)$ be the word with $Z=z$, the tags, state $\mathrm{root}_j$, $\mathrm{ST}=\tau$, $D_i=u_i$ for $1\le i\le e$, and $\tau$ in every other data register and in $U,V$. Part (d) of Theorem 1 is clear from these definitions.

## 3. The transition table

Each row below is one pattern. A pair $(s,t)$ means: position $s$ of the source word equals position $t$ of the target word. Every pattern that goes from a state $\lambda=(i,g)$ to a state $\lambda'=(i',g')$ contains the **common part**

* $(T_0,Z)$: the first position of the target is $\tau$;
* $(T_h,T_h)$ for all $h\le N$: the tags are copied;
* $(\mathrm{PH}_e,T_h)$, where $h$ is the $e$-th digit of $i$, and $(\mathrm{GA}_e,T_h)$, where $h$ is the $e$-th digit of $g$: the source is in state $\lambda$;
* $(T_h,\mathrm{PH}_e)$, where $h$ is the $e$-th digit of $i'$, and $(T_h,\mathrm{GA}_e)$, where $h$ is the $e$-th digit of $g'$: the target is in state $\lambda'$.

The rest of the pattern gives the remaining registers of the target. The notation $D_1:=\mathrm{pos}$ stands for the pair $(\mathrm{pos},D_1)$. *Copy* means $\mathrm{ST}:=\mathrm{ST}$, $D_i:=D_i$ for all $i$, and $U:=T_0$, $V:=T_0$. *Pad* means that every target register among $\mathrm{ST},D_0,\dots,D_k,U,V$ that the row does not name is set by $:=T_0$, so it holds $\tau$.

| row | from | to | remaining registers | why the target is earlier |
|---|---|---|---|---|
| 1 | $\mathrm{root}_j$ | $\mathrm{pre}_j$ | $D_0:=Z$; $D_i:=D_i$ for $1\le i\le e$; pad | $Z$ falls from $z$ to $\tau$, or $z=\tau$ and the phase falls from $p+2$ to $p+1$ |
| 2 | $\mathrm{pre}_j$ | $[\Theta_j]$ | copy | gate falls |
| 3 | $\mathrm{ent}_R$ | $\mathrm{pre}_R$ | copy | gate falls |
| 4 | $\mathrm{pre}_R$ | $[\varphi_R]$ | copy | gate falls |
| 5 | $[\neg G]$ | $[G]$ | copy | gate falls |
| 6 | $[G\vee H]$ | $[G\vee H]^*$ | copy | gate falls |
| 7 | $[G\vee H]^*$ | $[G]$ | copy | gate falls |
| 8 | $[G\vee H]^*$ | $[H]$ | copy | gate falls |
| 9 | $[\exists x\,G]$ | $[\exists x\,G]^*$ | copy | gate falls |
| 10 | $[\exists x\,G]^*$ | $[G]$ | copy, but **no pair** for the target register $\rho(x)$ | gate falls |
| 11 | $[A]$, where $A$ is $s=t$, $st=r$ or a call | $[A]^*$ | copy | gate falls |
| 12 | $[s=t]^*$ | $\top$ | $D_0:=\rho(s)$ and $D_0:=\rho(t)$; pad | phase falls to 0 |
| 13 | $[st=r]^*$ | $\top$ | $U:=\rho(s)$, $V:=\rho(t)$, and the pair $(\rho(r),E)$; pad | phase falls to 0 |
| 14 | $[s<t]$ | $O_0$ | $\mathrm{ST}:=\rho(t)$, $D_0:=\rho(s)$; pad | phase falls to 0 |
| 15 | $O_0$ | $O_1$ | $\mathrm{ST}:=D_0$; pad | only if the stage falls, see Lemma 3 |
| 16 | $[R(s;\vec t\,)]^*$, $R$ in an earlier block $i'$ | $\mathrm{ent}_R$ | $\mathrm{ST}:=\rho(s)$, $D_i:=\rho(t_i)$ for $1\le i\le r$; pad | phase falls to $i'$ |
| 17 | $[R(s;\vec t\,)]^*$, $R$ in the same block | $\mathrm{ent}_R$ | the same as row 16 | only if the stage falls, see Lemma 3 |

There are no patterns from $\top$ and none from $O_1$. Row 15 occurs once. Every other row is repeated: rows 1 and 2 for each question, rows 3 and 4 for each symbol, and rows 5 to 14, 16 and 17 for each occurrence of a subformula of that form. The list is finite. It depends on the program and on $N,\ell$ only.

**Lemma 1 (no accidental match).** Let $w$ be a state word or a root word, in state $\lambda$. Let $v\in L^d$ be **any** word, kept or not and of any form, that $w$ matches on a pattern of the table. Then the pattern starts at $\lambda$, and every position of $v$ has the letter that the row prescribes. The only exception is row 10, where the one position $\rho(x)$ of $v$ is arbitrary. In row 12 such a $v$ exists if and only if the letters at $\rho(s)$ and $\rho(t)$ in $w$ are equal. In row 13 it exists if and only if the product of the letters at $\rho(s)$ and $\rho(t)$ is defined and is the letter at $\rho(r)$. In all other rows that start at $\lambda$ it exists. If $w$ is a state word, or a root word, then $v$ is a state word.

*Proof.* Suppose the pattern starts at $\lambda''=(i'',g'')$. The pairs $(T_h,T_h)$ give $v_{T_h}=t_h$. The pair $(\mathrm{PH}_e,T_h)$ then gives $w_{\mathrm{PH}_e}=t_h$, where $h$ is the $e$-th digit of $i''$. The tags are distinct, so the phase of $w$ is $i''$, and in the same way its gate is $g''$. Hence $\lambda''=\lambda$. Now go through the positions $1,\dots,d$ of $v$. The common part covers $Z$, the tags, the phase and the gate. Copy and pad cover $\mathrm{ST}$, all $D_i$, $U$ and $V$, except for $\rho(x)$ in row 10. So each of these positions of $v$ equals a stated letter of $w$. It remains to see when all the pairs can be satisfied together.

* *Pairs into a tag position.* These are $(T_h,T_h)$ and those pairs $(\mathrm{PH}_e,T_h)$ and $(\mathrm{GA}_e,T_h)$ whose digit is $h$. They all have the target $T_h$. They agree, because $w$ is in state $\lambda$: each of these positions of $w$ holds $t_h$.
* *Pairs into any other ordinary position.* Two different pairs have the same target only in row 12, where they are $(\rho(s),D_0)$ and $(\rho(t),D_0)$. They can be satisfied together exactly when the two letters are equal. If $s$ and $t$ are the same term, the two pairs are one pair, and the letters are equal anyway.

*The extra letter.* It occurs in a pair only in row 13. There $v_U$ and $v_V$ are already fixed, and the pair asks that $v_{d+1}=v_Uv_V$ is present and equals $w_{\rho(r)}$.

The target has $\tau$ in $Z$, by the pair $(T_0,Z)$. It has $\tau$ in $U,V$, except in state $\top$. So it is a state word. ∎

**Lemma 2 (earlier or not).** In rows 1 to 14 and 16 the target $v$ is lexicographically earlier than $w$.

*Proof.* Row 1: $v$ has $\tau$ in position 1 and $w$ has $z\ge\tau$, since $\tau$ is the first letter of $L$. If $z>\tau$, then $v<w$ at position 1. If $z=\tau$, the words agree in position 1 and in the tags, and $v$ has the smaller phase $p+1<p+2$. In the other rows both words are state words. They have $\tau$ in position 1 and the same tags. In rows 12, 13, 14 and 16 the phase is smaller. In rows 2 to 11 the phase is equal, the stage is equal because of $\mathrm{ST}:=\mathrm{ST}$, and the gate is smaller. ∎

**Lemma 3 (guarded edges).** In row 15, $v<w$ if and only if $s<t$, where $s,t$ stand for the letters in $D_0$ and $\mathrm{ST}$ of $w$. In row 17, $v<w$ if and only if the letter of $s$ is smaller than the stage $\alpha$ of $w$.

*Proof.* In both rows the first position, the tags and the phase agree. The next register is the stage. If the stage of $v$ is smaller, $v<w$. If it is larger, $v>w$. If it is equal, the gates decide. In row 15 the gate rises from 0 to 1. In row 17 the gate of $\mathrm{ent}_R$ is above the gate of every $[\,\cdot\,]^*$ of the same phase, for every $R$ of the block. So $v>w$. ∎

By Lemmas 1 to 3 the edges $w\to v$ that start at a state word or root word are exactly the intended ones. This used the order of $L$ only through trichotomy, and nothing about well-foundedness.

## 4. The gates

**Lemma 4 (gates).** Let $w=\langle\,\cdot\,;\alpha;\delta\rangle$ be a state word in the state named. Write $w[\lambda]$ for the word with the same $\alpha,\delta$ in state $\lambda$, and $w[\lambda,x\mapsto y]$ for the same with $y$ in register $\rho(x)$. The letters of terms are read from $w$.

1. **NOR.** A state word or root word is kept if and only if no target of an existing edge from it is kept. So a word in state $\top$ or $O_1$ is always kept. If a state has exactly one edge, to $v$, then $w\in K\iff v\notin K$.
2. **Negation.** $w[\neg G]\in K\iff w[G]\notin K$.
3. **Finite disjunction.** $w[G\vee H]\in K\iff w[G]\in K$ or $w[H]\in K$.
4. **Existential quantifier.** $w[\exists x\,G]\in K\iff$ there is $y\in L$ with $w[G,x\mapsto y]\in K$. If there is such a $y$, there is a least one. It is the letter in register $\rho(x)$ of $r(w[(\exists x\,G)^*])$.
5. **Equality.** $w[s=t]\in K\iff s=t$.
6. **Product.** $w[st=r]\in K\iff$ the product $st$ is defined and equals $r$.
7. **Order.** $w[s<t]\in K\iff s<t$.
8. **Call of an earlier block.** $w[R(s;\vec t\,)]\in K\iff\mathrm{ent}_R(s,\vec t\,)\in K$.
9. **Call in the same block.** $w[R(s;\vec t\,)]\in K\iff s<\alpha$ and $\mathrm{ent}_R(s,\vec t\,)\in K$.

*Proof.* Item 1 is (K1) together with the description of the edges. Item 2 is item 1 for row 5.

Item 3. By rows 7 and 8, $w[(G\vee H)^*]$ is kept iff neither $w[G]$ nor $w[H]$ is kept. By row 6, $w[G\vee H]$ is kept iff $w[(G\vee H)^*]$ is not.

Item 4. Put $w^*=w[(\exists x\,G)^*]$. By Lemma 1, row 10, the matched words are exactly the words $w[G,x\mapsto y]$ for $y\in L$, one for each $y$. All are earlier by Lemma 2. So $w^*\in K$ iff none of them is kept, and by row 9 $w[\exists x\,G]\in K$ iff $w^*\notin K$. This is the first claim. If $w^*\notin K$, then by (K2) there is a least kept word among them. Two of these words differ only in the position $\rho(x)$, so their lexicographic order is the order of the letters $y$. Hence the least kept word carries the least $y$.

Items 5 and 6. By Lemma 1, $w[A]^*$ has an edge to a word in state $\top$ iff the atom $A$ is true, and no other edges. The target is kept by item 1. So $w[A^*]\in K$ iff $A$ is false, and row 11 corrects the sign.

Item 7. By row 14, $w[s<t]$ is kept iff the word $w'$ in state $O_0$ with $\mathrm{ST}=t$, $D_0=s$ and padding is not kept. By row 15 and Lemma 3, $w'$ has an edge iff $s<t$, and its target in state $O_1$ is kept. So $w'\in K$ iff not $s<t$.

Items 8 and 9. The target prescribed by rows 16 and 17 is exactly the word $\mathrm{ent}_R(s,\vec t\,)$: first position $\tau$, the tags, state $\mathrm{ent}_R$, stage $s$, arguments in $D_1,\dots,D_r$, and $\tau$ everywhere else. Nothing else of $w$ is left in it. In row 16 the edge always exists. In row 17 it exists iff $s<\alpha$. Row 11 corrects the sign. ∎

The sign in the two deterministic steps of a root word and of an entry word comes out right as well:
$$W_j(z,\vec u)\in K\iff\langle\mathrm{pre}_j;\tau;(z,\vec u,\tau,\dots)\rangle\notin K\iff\langle[\Theta_j];\tau;(z,\vec u,\tau,\dots)\rangle\in K,\tag{2}$$
$$\mathrm{ent}_R(\alpha,\vec x)\in K\iff\langle[\varphi_R];\alpha;(\tau,\vec x,\tau,\dots)\rangle\in K.\tag{3}$$

## 5. Proof of Theorem 1

Define the relations by (1). They are now fixed relations on $L$, read off from $K$. No recursion is carried out.

**Claim.** Let $G$ be a subformula occurrence in the body of a symbol of block $i$. Let $w$ be a state word in state $[G]$ with stage $\alpha$, whose registers hold the values of an assignment of the free variables of $G$. Then $w\in K$ iff $G^\alpha$ is true in $(L,<,J,(R)_R)$ under this assignment. If $G$ occurs in a question, the same holds with $G$ in place of $G^\alpha$.

The proof is by induction on the finite formula $G$. For the atoms use items 5 to 9 of Lemma 4 and definition (1). The guard in $G^\alpha$ is the condition $s<\alpha$ of item 9. In a question every call is to an earlier block, because the questions have phase $p+1$. For $\neg,\vee,\exists$ use items 2 to 4 and the induction hypothesis. In the step for $\exists x\,G$ the word $w[G,x\mapsto y]$ has the same $\alpha$ and holds the assignment extended by $x\mapsto y$, because $x$ has a register of its own. Registers of variables that are not free in $G$ have no influence, by the claim itself. ∎

Now (a) follows from (1), (3) and the claim for $G=\varphi_R$. Part (b) follows from (2) and the claim for $G=\Theta_j$. Part (c) follows from the claim and the second half of item 4. Part (d) was noted in section 2. ∎

**Where the parameter went.** After row 1 the value $z$ stands in $D_0$, as an ordinary argument of $\Theta_j$. A call (rows 16, 17) passes only the stage and the arguments that the formula names. So two root words with different $z$ that ask for $R(\alpha;\vec x)$ reach literally the same word $\mathrm{ent}_R(\alpha,\vec x)$. If the padding were missing, the entry word would carry old data. Then there would again be many copies of each relation, with no reason to agree.

**Simultaneous recursion.** A block may contain several relations, for example $A$ and $E$ below. Row 17 then goes from the body of one to the entry of another. It needs a strictly smaller stage in every case, since all entry gates of a block are above all its inner gates.

## 6. Least elements, and the recursions that V uses

**Corollary (least elements).** Let $G(x,\vec u)$ be a formula in $<,J$, the symbols of the program and the constants. If $\exists x\,G$ is one of the questions, then for every $\vec u\in L$ the class $\{x\in L:G(x,\vec u)\}$ is empty or has a least element. This is (c). It is the form of induction used in sections 6 and 7 of V: to prove that all $x$ have a property, ask for the least $x$ without it. Each request for a least element costs one more question in the finite list. It is not claimed for formulas that are not on the list.

To see that V asks for nothing outside the theorem, here are its recursions as a program. Write $0$ for $\mathsf c_0$, so $0=\tau$. Write $(a',b')\triangleleft(a,b)$ for the order of pairs by maximum and then lexicographically. It is a Boolean combination of atoms $<,=$.

**Block 1, pairing.** One symbol $P$ with stage $c$ and arguments $a,b$:
$$\begin{aligned}\varphi_P(c;a,b)=\ &\forall w\,(w<c\to\exists a'\exists b'\,P(w;a',b'))\\ \wedge\ &\forall w\forall a'\forall b'\,(w<c\wedge P(w;a',b')\to(a',b')\triangleleft(a,b))\\ \wedge\ &\forall a'\forall b'\,((a',b')\triangleleft(a,b)\to\exists w\,(w<c\wedge P(w;a',b'))).\end{aligned}$$

**Block 2, active letters and membership.** Symbols $A(\alpha)$ and $E(\alpha;x)$. The second means "$x$ is a member of $\alpha$", so its stage is the larger letter. Let $\phi_1,\dots,\phi_q$ be the formulas to be coded. They contain no constants, only variables and parameters. Let $\lambda_i=\mathsf c_i$ be the label of $\phi_i$, so $\lambda_i\ne\tau$ for $i\ge1$. Use the abbreviations

* $\mathrm{Res}(\alpha)=\exists r\,P(\alpha;r,0)$, "$\alpha$ is a reserved index $o(r)$".
* $\mathrm{Ins}_i(\alpha;b,\vec q)$ says: there are $t,y,y'$ with $P(\alpha;t,y)$, $P(y;\lambda_i,y')$, $y<\alpha$, $y'<\alpha$, and $y'$ decodes by iterated pairing to $(b,\vec q)$ with all intermediate codes below $\alpha$; also $b<\alpha$ and every entry of $\vec q$ is $<b$.
* $\mathrm{Val}(\alpha)=\bigvee_i\exists b\exists\vec q\ \mathrm{Ins}_i(\alpha;b,\vec q)$.
* $B(\alpha;x)=\bigvee_i\exists b\exists\vec q\,\big(\mathrm{Ins}_i(\alpha;b,\vec q)\wedge x<b\wedge A(x)\wedge\phi_i^{<b}(x,\vec q)\big)$, where $\phi^{<b}$ has every quantifier bounded below $b$.
* $\mathrm{Skip}(\alpha)$ is the disjunction of two statements. First: $\forall x(B(\alpha;x)\to\mathrm{Res}(x))$ and $\forall x\forall y\,(B(\alpha;x)\wedge y<x\wedge\mathrm{Res}(y)\to B(\alpha;y))$. Second: $\exists\beta\,(\beta<\alpha\wedge A(\beta)\wedge\forall x\,(E(\beta;x)\leftrightarrow B(\alpha;x)))$.

Then
$$\begin{aligned}\varphi_A(\alpha)&=\mathrm{Res}(\alpha)\vee(\mathrm{Val}(\alpha)\wedge\neg\mathrm{Skip}(\alpha)),\\ \varphi_E(\alpha;x)&=\big(\mathrm{Res}(\alpha)\wedge\exists r\exists s\,(P(\alpha;r,0)\wedge s<r\wedge P(x;s,0))\big)\\ &\quad\vee\big(\neg\mathrm{Res}(\alpha)\wedge\mathrm{Val}(\alpha)\wedge\neg\mathrm{Skip}(\alpha)\wedge B(\alpha;x)\big).\end{aligned}$$
$\mathrm{Res},\mathrm{Ins},\mathrm{Val},B,\mathrm{Skip}$ are not new symbols. They are written out inside the two bodies.

**The guards change nothing here.** In $\varphi_P$ every call of $P$ stands in a conjunction with $w<c$. In block 2 the calls of $P$ go to an earlier block. Every call of $A$ or $E$ has one of these stages: $x$ with $x<b$ beside it; a letter of $\phi_i^{<b}$, which is $x$, an entry of $\vec q$ or a bounded variable, so it is $<b$; or $\beta$ with $\beta<\alpha$ beside it. And $b<\alpha$ is part of $\mathrm{Ins}_i$. So whenever such a call matters for the truth value, its stage is below $\alpha$, and $\varphi_R^\alpha$ is equivalent to $\varphi_R$. The terms that are outputs of $J$ cause no trouble, since $J$ is used as a relation with all three letters bounded below $b$. By Theorem 1(a) the relations $P,A,E$ satisfy the plain equations written above. They are what section 6 of V starts from.

**Order of choices.** First fix the finite fragment of the schemes of V that is to be satisfied. It determines the formulas $\phi_i$, then blocks 1 and 2, then the questions, which speak about the finished $P,A,E$. Only then are $d$ and $\mathcal P$ formed, and only then are witnesses with $n\to\infty$ and the structure $L$ chosen. The tags are chosen last, once for the whole list: $t_0=\tau$ and any $t_1<\dots<t_N$ in the first interval, which has infinitely many letters in $L$ because its maxima increase. Since the labels $\lambda_i$ are tags, $A$ and $E$ depend on this choice. This is why one tuple must serve all questions.

## 7. Theorem 2: transfer along rows

**Theorem 2.** Let $L$ be the limit structure of Lemma 0 for the list of Theorem 1, and let $t_0,\dots,t_N$ be as above. Let $c=b_i$ with $i\ge1$ standard, in an interval $I$, with $c>t_N$. Let $t\in I$, $t\ge c$, and let $a$ be the row of Lemma 0. Then for every question $\Theta_j$ and all $u_1,\dots,u_e\le t$:

1. $\Theta_j(z,\vec u)\iff\Theta_j(z,au_1,\dots,au_e)$ for every $z\in X_{i-1}$, whatever its position in the order;
2. $\Theta_j(z,\vec u)\iff\Theta_j(az,au_1,\dots,au_e)$ for every $z\le t$.

One row serves all questions of the list at once.

*Proof.* Apart from the first position, the letters of $W_j(z,\vec u)$ are tags (including $\tau$) and $u_1,\dots,u_e$. All are $\le t$, as $t_N<c\le t$. The row fixes the tags, because they are below $c$. So moving the positions $2,\dots,d$ of $W_j(z,\vec u)$ gives exactly $W_j(z,a\vec u)$, and moving all positions gives $W_j(az,a\vec u)$. By Lemma 0, items 4 and 3, the two words are both kept or both not kept. Apply Theorem 1(b) to both. ∎

The evaluation of the two words may run through letters far above $t$ and above $I$. None of these has to be moved. This is the point of V that only the root words are transported, and it survives the repair, because row 1 is a transition *inside* the evaluation and not a change of the root word.

**What section 5 of V needs.** Its two schemes read as follows.

* *Scheme 1 (last interval).* For a mark $c$ there and $t\ge c$, a row fixes everything below $c$, sends $c$ past $t$ and preserves a given finite list of formulas on arguments up to $t$. Take as marks the $b_i$ with $i\ge1$ and $b_i>t_N$, and use item 2. A formula without a parameter is a question in which $z$ does not occur. Use it with $z=\tau$, which the row fixes.
* *Scheme 2 (lower intervals).* Given $z\in L$ and a bound, there must be a critical $c$ above the bound that works for every later $t$ in the interval. Let $z\in X_s$ with $s$ standard. Choose $i>s$, $i\ge1$, with $b_i$ above the bound and above $t_N$. The choice uses $z$ and the bound only. Then $z\in X_{i-1}$, and item 1 applies for every $t\ge c$ in the interval, with a row that depends on $t$. The images stay below the end of the interval, since $at\in I$.

Least elements are the corollary of section 6.

**What section 8 of V needs.** Section 8 works in the structure $L^*$ that ordinary compactness gives at the end of section 5 of V. This $L^*$ satisfies every instance of the two schemes. It need not be one of the limit structures $L$ of Lemma 0, and it has no stages $X_i$. So in $L^*$ one uses scheme 2, and not item 1 of Theorem 2. Item 1 is the reason why every finite part of scheme 2 is satisfied in some $L$.

Let $h\in L^*$ be the first letter of the next interval and $\delta=o(h)$. Let $M=(A,E)$ be the model that V builds in $L^*$, and let $R\subseteq\delta^5$ be a set of $M$, with code $z\in L^*$. The question is
$$\Theta(z,u_1,\dots,u_5)=\exists y\,\big(E(z;y)\wedge y\text{ is the code in }M\text{ of }(o(u_1),\dots,o(u_5))\big),$$
a formula in $P,A,E$ with five arguments and one parameter. Given a bound below $h$, take $c$ from scheme 2 for this formula. For $c\le t<h$ take the row $a$ that the scheme gives for $t$, and put $g(o(y))=o(ay)$ for $y\le t$. By scheme 2, $\Theta(z,\vec u)\iff\Theta(z,a\vec u)$ for all $\vec u\le t$. So $g$ preserves $R$ in both directions on the ordinals up to $\beta=o(t)$. It fixes the ordinals below $\gamma=o(c)$, sends $\gamma$ past $\beta$, and has values below $\delta$. The choice of $c$ comes before $t$. The position of $z$ does not matter. It may lie above $h$, which is the case that matters for the strength. It may also be $\tau$, the code of the empty relation, which is the case in which V as written could fail. That $g$ is a set of $M$ is shown in section 7 of V from the row name $a$. It uses $J$ and bounded coding, and the repair does not touch it.

**The remark on $\omega$ in section 8, step 1.** The step should show that $\delta>\omega$, and then choose critical points above $\omega$. In $M$ assume the displayed criterion of V, section 8: for every $R\subseteq\delta^5$ and every bound $\eta<\delta$ there is $\gamma$ with $\eta<\gamma<\delta$ such that for each $\beta\in[\gamma,\delta)$ a strictly increasing $g:\beta+1\to\delta$ fixes all ordinals below $\gamma$, has $g(\gamma)>\beta$ and preserves $R$ both ways.

1. $\delta>0$, because $h$ is not the first letter of $L^*$.
2. Let $R$ be the set of all tuples $(\xi,\xi+1,0,0,0)$ with $\xi+1<\delta$. Take the bound $\eta=0$. This gives $\gamma$ with $0<\gamma<\delta$. Suppose $\gamma=\xi+1$. Take $\beta=\gamma$, so that $g$ is defined at $\gamma$. Then $g(\xi)=\xi$ and $g(0)=0$, since $\xi$ and $0$ are below $\gamma$. The tuple $(\xi,\gamma,0,0,0)$ is in $R$, so $(\xi,g(\gamma),0,0,0)$ is in $R$. Hence $g(\gamma)=\xi+1=\gamma$, against $g(\gamma)>\beta$. So $\gamma$ is a nonzero limit ordinal. Hence $\omega\le\gamma<\delta$, and $\delta>\omega$.
3. Now $\omega<\delta$ is a permitted bound. So for every $R$ there are critical $\gamma>\omega$, and $\omega$ and all natural numbers are fixed by the maps. This is what step 1 needs to call $\delta$ uncountable once it is regular, and what step 3 needs for lengths, positions and formula indices.

Here $\omega$ is the $\omega$ of $M$, which may be nonstandard. Nothing requires that $\omega$ itself is or is not a critical point for some $R$.

## 8. What goes wrong without the repair

**Reset to a least tag that is not the first letter.** Let $t_0>\tau$, and otherwise use the same table with padding $t_0$. Take a root word $W_j(z,\vec u)$ with $z<t_0$. The only pattern that it can match is row 1. Its pair $(T_0,Z)$ asks for a target with $t_0$ in the first position. Since $z<t_0$, the target is later than the root word, so there is no edge. By (K1) the root word is kept for **every** question and all $\vec u$, true or false. In section 8 of V the code of the empty relation is the first letter. With $t_0$ above it, the test would say that every five-tuple lies in the empty relation. For $z\ge t_0$ the proof of Theorem 1 goes through with $t_0$ in place of $\tau$: only row 1 of Lemma 2 compares $z$ with the letter in the first position.

This failure alone would not destroy the lower bound. A parameter $z<t_0<c$ is fixed by the row, so it can be given as an ordinary argument $u_i$, with $t_0$ in the first position. That is a second repair, by cases. It needs one change in section 6. There $0$ is written for the constant $\mathsf c_0$ and has to mean the first letter of $L$. With $t_0>\tau$ the constant $\mathsf c_0$ no longer names that letter. So each call $P(\alpha;r,0)$ must be replaced by $\exists v\,(\neg\exists y\,(y<v)\wedge P(\alpha;r,v))$, and $P(x;s,0)$ in the same way. The repair by $\tau$ needs neither the cases nor this change. No theorem here uses the second repair.

**Keep $z$ in the first position.** Then there are relations $R_z$ for each $z$, each satisfying the same equations. The equations together with least witnesses, which are (a) and (c) of Theorem 1, do not force $R_z=R_{\tau}$. Here is an example. Let $L=\omega+\mathbb Z$, that is, $\omega$ followed by a copy of the integers. Let
$$\varphi_R(\alpha)=\exists\beta\,\big(\beta<\alpha\wedge\neg\exists\gamma\,(\beta<\gamma\wedge\gamma<\alpha)\wedge\neg R(\beta)\big),$$
"the immediate predecessor of $\alpha$ exists and is not in $R$". A solution must be false at $0$ and must change its value at each step. On $\omega$ this fixes it. On $\mathbb Z$ there are two solutions, the even and the odd integers. For both solutions every existential quantifier has a least witness: there is at most one $\beta$, and a nonempty open interval of $\omega+\mathbb Z$ has a least element when its left end is a point. The set where the two solutions differ is $\mathbb Z$, which has no least element. The program does not ask about that set, so (c) does not exclude the situation.

This shows that the appeal to uniqueness is a real gap in the argument. It does not show that two such relations occur together in a limit of witnesses of GW. I did not decide that.

## 9. Which bound this supports

Theorems 1 and 2 replace the part of section 5 of V from "What coordinate matches can do" to the end, as far as the compiler is concerned. The use of ordinary compactness there is unchanged: each finite part of the schemes is satisfied in some $L$. With them, and with sections 6 to 8 of V, one gets for every $m\ge1$
$$\mathrm{ZFC}\vdash\ \mathsf{GW}_m\Rightarrow\operatorname{Con}(\mathrm{ZFC}+\text{there are at least }m-1\text{ Vopěnka cardinals}).$$
So $\mathsf{GW}_1$ gives $\operatorname{Con}(\mathrm{ZFC})$, and $\mathsf{GW}_2$ gives the consistency of ZFC with one Vopěnka cardinal. The number $m$ enters only through the interval starts. It does not enter the program, the word length or the patterns for a given finite fragment. So the argument is uniform in $m$, as the direction from $\forall m\,\mathsf{GW}_m$ to $\operatorname{Con}(T_{\rm fin})$ in section 9 of V requires.

The [summary of two earlier readings of V](../../../reviews/2026-12-31-claude-gw-vopenka-bounds-summary.md) lists one gap and, for the lower bound, the remark about $\omega$. This note is meant to close both. The two readers of this note say that it does. The status of the lower bound stays **draft**: it also rests on sections 6 to 8 of V, which are a draft, and the readers of this note did not referee them.

## 10. A test on finite orders

[first_letter_check.py](first_letter_check.py) uses the standard library only. It writes the table of section 3 as literal lists of pairs, with $\ell=5$ or $6$ and three tags. It then applies the greedy rule to the full dictionary $L^d$. The rule is evaluated only where it is needed: for a given word, every pattern is solved for all possible targets, with unlisted positions running through all of $L$. The evaluator does not know about registers or states. The results are compared with direct evaluation of the formulas.

On 2027-01-01 it ran for 133 seconds and printed:

| test | result |
|---|---|
| A. 150 random programs on 5 letters, tags at places 0, 2, 3. Each has block $\{P\}$, block $\{A,E\}$ and two questions with $z,u_1,u_2$. Products are random. | 37,500 root words, 24,876 true questions, **0 wrong**. 18,763 first blockers compared with least witnesses, 0 wrong. These are at existential states of the two **questions** only, at most 40 words for each state. |
| B. The same programs with tags at places 2, 3, 4, so the least tag is not the first letter. | 37,500 root words. **5,096 wrong, all with $z$ below the least tag**. 0 wrong with $z$ at or above it. |
| C. The recursion for $P$ of section 6 on 5 letters. Word length 31, 199 patterns. | 125 root words, 0 wrong. |

Finite orders are well-founded, so the test cannot see the second problem of section 8. It checks the table, not the theorem for ill-founded orders.

The script tests part (b) of Theorem 1. It tests part (c) only for the questions, and not for the bodies of $P,A,E$. It does not test part (a) as a separate equation. Both readers wrote programs of their own that do test (a), and (c) in bodies as well. They report no failure: 12,739 and 34,627 instances of (a), 5,121 and 5,640 existential states for (c). Those programs are not in the repository. The words for the recursion for $A$ and $E$ of section 6 were not run, because even a small example needs too many letters.

## 11. What is not shown

* Sections 6 and 7 of V were not proved again here. Section 6 above only checks that their recursions fit the compiler. Steps 2 and 3 of section 8 of V, and the part of step 1 after $\delta>\omega$, are used as they stand.
* Nothing is shown about the version over PA in section 9 of V. It stays **open**.
* No claim is made that a recursion on $L$ has only one solution, nor that the relations computed with $z$ kept in the first position would really differ in some limit of witnesses.
* Least elements are obtained only for the finitely many formulas on the list, not for all definable classes of one structure $L$. The full scheme comes from compactness, as in V.
* The upper bound, from $m$ Vopěnka cardinals, is not touched.
* The concern in V that a specially chosen pattern list can carry out a computation is not answered. The explicit table makes it more visible.
* No Lean formalization exists.

## 12. Changes after review

Two readers of the same model as the writer read the first version on 2027-01-01. Both say "holds as written". They found no error and no gap, and they listed ten findings on wording. Two of these are shared, so there are eight points. Every point is accepted. In brackets: the report and the number of its finding.

1. **"Two pairs have the same target only in row 12"** (a1, b1). False as it stood, because several pairs of the common part go into the same tag position. The proof of Lemma 1 now treats these pairs separately and says why they agree. The conclusion is the same.
2. **Part (c) of Theorem 1 in a body** (a2). The truth of $G^\alpha$ depends on $\alpha$ also when $\alpha$ is not free in $G$. The statement now says "for every stage $\alpha$". The proof always gave this.
3. **"By item 1, $g$ preserves $R$"** (a3). The model $M$ lives in the structure given by compactness, which has no stages $X_i$. Section 7 now uses scheme 2 there, and says that item 1 is what makes each finite part of scheme 2 satisfiable.
4. **What test A covers** (a4, b6). Section 10 now says that least witnesses were tested only in the questions, with at most 40 words for each state, and what the readers tested beyond that.
5. **"In all other rows it exists"** (b2). Lemma 1 now says "that start at $\lambda$".
6. **Which rows are repeated** (b3). Row 1 was missing from the list. Corrected after the table.
7. **The second repair, by cases** (b4). With $t_0>\tau$ the symbol $0$ in section 6 would name the wrong letter. Section 8 now gives the change that this variant needs.
8. **One letter with two meanings in the remark on $\omega$** (b5). The pairs now use $\xi$, with $\xi+1<\delta$, and the padding is written out.

Changed besides: the status line, the sentence on the status of the lower bound in section 9 and the word "draft" at the main claim. No step of a proof was replaced. The script was not changed.
