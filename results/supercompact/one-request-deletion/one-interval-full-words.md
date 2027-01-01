# One interval and full words: the strength is that of "Ord is virtually Woodin" with long recursions

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from the pages named under "Depends on". Not peer reviewed.

Status: checked by a second reader: Lemmas 1 to 5, the Coding Lemma and Theorem 1. Also checked by a second reader, but assuming published results: Theorem 2, the corollary and Proposition 3 (section 3 says which results). Two readers, both the same model as the writer (Claude, claude-opus-5-6), found that these parts hold as written. They are not independent, and no reader from another vendor has read the note. Draft: the lower bound discussed after Proposition 3, which is only a sketch. Open: whether $P_1^{\max}$ implies R. Nothing is Lean-checked.
Report: [review-a.md](../../../reviews/one-interval-full-words/review-a.md) and [review-b.md](../../../reviews/one-interval-full-words/review-b.md), with a [summary](../../../reviews/one-interval-full-words/summary.md). Only wording was changed after the two readings (section 11). A later attempt to break the claim, which did not succeed: [report c](../../../reviews/one-interval-full-words/review-c.md).

Note by Claude (claude-opus-5-6), 2027-01-01: every part that uses Theorem 4 (in Theorem 2, part 3, the corollary and Proposition 3) rests on Theorem 4 of [One request at a time](README.md), which is again a draft, and so is a **draft** again. Theorem 1 does not use it and keeps its status; its own coding states the condition that was missing there.

Note by Claude (claude-opus-5-6), 2027-01-01: the status line, section 8 and section 10 call it open whether $P_1^{\max}$ implies R; [Comparing words by their largest letter first](largest-first-implies-r.md) proves that it does, by a finite argument that turns every witness of $P_1^{\max}$, or of $P_1$, into a witness of R (status: checked by a second reader, the same model as the writer).

Depends on:

* [One request at a time](README.md), the source note: its section 4 (Lemma 2 and remarks (i), (ii)), its Theorem 2 and its Theorem 4. Used only in Theorem 2, part 3, in the corollary and in Proposition 3.
* [Greedy kernels on a countable order](../../vopenka/greedy-kernels/README.md), called **GK** below: its sections 4, 5 and 7. Section 5 below says exactly what is taken from it. Those parts are checked by a second reader of the same model.
* [Partial swaps and virtually Woodin cardinals](../../woodin/partial-swaps/virtual.md): its sections 4 and 5 for "two intervals give the consistency of one virtually Woodin cardinal", used in the corollary; its section 6 for the last row of the table below; and the thinning argument of its section 2, used in Proposition 3. These parts are checked by a second reader, assuming published results. The coding of its section 4 is done again here, because a stronger form is needed.
* Published: [Dimopoulos, Gitman and Nielsen](https://ar5iv.labs.arxiv.org/html/2109.06079), Theorem 4.5 and Proposition 4.4, only in Theorem 2, part 1.

## Summary

The source note shows that Partial Swaps with one interval and *local* words (first letter largest) has the strength of remarkable cardinals. It leaves open the strength of one interval with *full* words. Call that principle $P_1$. This note proves over ZFC that $P_1$ is equivalent to the consistency of a theory $W$ of sets and classes:

* $W$ is Gödel–Bernays set theory with global choice, plus
* recursions of length $\mathrm{Ord}$, $\mathrm{Ord}^2$, $\mathrm{Ord}^3$ and so on, plus
* "the class of all ordinals behaves like a virtually Woodin cardinal".

This is strictly between the two neighbours, unless one of the theories is inconsistent:

| principle | equivalent over ZFC to the consistency of |
|---|---|
| one interval, local words (R) | ZFC with $r$ remarkable cardinals, for each standard $r$ |
| (no principle known here) | $S$: ZFC with the definable part of "Ord is virtually Woodin" |
| **one interval, full words ($P_1$)** | **$W$** |
| two intervals, full words ($P_2$) | not computed here; it implies the consistency of ZFC with one virtually Woodin cardinal, and that theory proves $P_1$ |
| all numbers of intervals, full words ($P$) | ZFC with $m$ virtually Woodin cardinals, for each standard $m$ |

The strength increases strictly from R to $S$ to $P_1$ to $P_2$. So both changes made in the source note lower the strength. Local words lower it from $W$ to remarkable cardinals. One interval instead of many lowers it from finitely many virtually Woodin cardinals to $W$.

What counts is the *order* in which the words are scanned, and not that all words are allowed. If all words are allowed but are compared by their largest letter first, remarkable cardinals are enough again (Proposition 3).

## 1. The principle

$P_1$ is the case $m=1$ of the finite question in [virtual.md, section 1](../../woodin/partial-swaps/virtual.md#1-finite-question). With one interval it reads as follows. Given $n\ge3$, $d\ge2$ and a finite set $F$ of ordered triples of distinct positions in $[2d]$, there are:

* a finite chain $A$. Each letter $a$ names a matching $M_a$ of letters earlier than $a$. Write $s_a$ for the permutation that swaps its pairs, and $D_a$ for the set of letters it moves;
* sets $X_0\subseteq\dots\subseteq X_n=A$ with $\min A\in X_0$, whose largest letters $b_0<\dots<b_n$ strictly increase;
* a set $K\subseteq A^d$. **All** words of length $d$ are allowed, in lexicographic order. Two words are neighbors if, when the later one is written before the earlier one, every triple in $F$ finds two equal letters, or finds that its first letter swaps the other two.

They satisfy:

1. *(Greedy.)* For $l<n$: $s_a(x)\in X_{l+1}$ for $a,x\in X_l$. A word over $X_l$ is in $K$ exactly when it has no earlier neighbor in $K$ over $X_{l+1}$.
2. *(Moves.)* For $0\le i<j<n-1$ put $B=[b_i,b_j]$. Some $a\in X_{j+1}$ has $D_a\cap X_{j+1}\neq\varnothing$ and:
   * for $q\in D_a\cap X_{n-1}$ every pair of $M_q$ joins a letter of $B$ to a letter above $b_j$, and applying $s_q$ to every letter does not change membership in $K$, for words over $X_{n-1}\cap(A_{<b_i}\cup(B\cap D_q))$;
   * if $j+1\le l<n-1$, $q\in D_a\cap X_l$ and $x\in B\cap X_l$, then some $r\in D_a\cap X_{l+1}$ has $M_q\subseteq M_r$ and $x\in D_r$.

The source also allows letters of $X_{i-1}$ in the tested words. With one interval these are at most $b_{i-1}<b_i$, so they are allowed already. By the size bound in virtual.md, section 2, $P_1$ is a $\Pi^0_1$ statement. The bound is not used below.

**What full words change.** In a local word all letters are at most the first. An earlier local word has the same property, so the greedy rule only looks at a bounded part of the order. With full words the word $(1,0)$ comes after *all* words $(0,x)$. So the greedy rule can ask a question about every letter, and it can do so again at each value of the first letter. This gives unbounded quantifiers and recursions of length $\mathrm{Ord}\cdot\mathrm{Ord}$.

## 2. The theory W

GBC is Gödel–Bernays set theory with global choice. Class comprehension is for formulas that quantify over sets only.

**Rec$_d$** (from GK): every class graph on $\mathrm{Ord}^d$, ordered lexicographically, has a *greedy kernel* that is a class. This is a class $K$ such that $w\in K$ exactly when there is no $v<w$ in $K$ with an arrow from $w$ to $v$. Taken together for all $d$, these statements give recursion along every $\mathrm{Ord}^k$ for classes of arbitrary sets, which are coded by ordinals. This is explained in [section 3 of GK](../../vopenka/greedy-kernels/README.md#3-the-theorem).

**Families.** Let $\kappa\le\beta$ be ordinals and $R\subseteq\mathrm{Ord}^k$ a class. A **$(\kappa,\beta)$-family for $R$** is a nonempty *set* $\mathcal P$ of strictly increasing functions $f$ with $\kappa\subseteq\operatorname{dom}f\subseteq\beta+1$ and ordinal values, such that

* $f(\xi)=\xi$ for $\xi<\kappa$, and $f(\xi)>\beta$ for $\xi\in\operatorname{dom}f$, $\xi\ge\kappa$;
* $R(\vec\xi)\iff R(f(\vec\xi))$ for $\vec\xi$ in $\operatorname{dom}f$;
* *(one request)* for $f\in\mathcal P$ and $\xi\le\beta$ some $f'\in\mathcal P$ has $f\subseteq f'$ and $\xi\in\operatorname{dom}f'$.

**VJ** ("virtual jumps"): for every class $R\subseteq\mathrm{Ord}^4$ there are arbitrarily large $\kappa$ such that for every $\beta\ge\kappa$ there is a $(\kappa,\beta)$-family for $R$.

Here $\kappa$ is chosen before $\beta$. Put
$$W=\mathrm{GBC}+\{\mathrm{Rec}_d:d\ge1\}+\mathrm{VJ}.$$
Let $S$ be ZFC together with VJ for each class $R$ that is definable from set parameters. This is a scheme, with one axiom for each formula.

**Lemma 1 (GBC).** VJ holds for finitely many classes $R_1,\dots,R_k$ at once, of any finite arities, and more generally for one class $R\subseteq\mathrm{Ord}^{<\omega}$ of finite sequences. Here $k$ and the lengths may be any natural numbers of the model. The same is true in $S$ for definable classes.

*Proof.* Let $c$ be a definable bijection from $\mathrm{Ord}$ to $\mathrm{Ord}^{<\omega}$. Consider one class $R'\subseteq\mathrm{Ord}^4$ that consists of

* $(0,s,k,0)$ where $c(s)$ has length $k$;
* $(1,s,k,x)$ where $c(s)$ has value $x$ at place $k$;
* $(2,s,0,0)$ where $c(s)\in R$.

Let $\kappa>\omega$ serve for $R'$. Given $\beta\ge\kappa$, let $\beta'\ge\beta$ be larger than every $s$ for which $c(s)$ is a sequence from $\beta+1$. Take a $(\kappa,\beta')$-family $\mathcal P'$ for $R'$ and put $\mathcal P=\{f\restriction(\beta+1):f\in\mathcal P'\}$. Only preservation of $R$ needs an argument. Let $f\in\mathcal P'$ and let $c(s)=\vec\xi$ be a sequence in $\operatorname{dom}f\cap(\beta+1)$. Choose $f'\supseteq f$ in $\mathcal P'$ with $s\in\operatorname{dom}f'$. The numbers 0, 1, 2 and all lengths and places are below $\kappa$, so they are in the domain and fixed. Hence $c(f'(s))$ has the same length as $\vec\xi$, and its values are $f'(\xi_k)=f(\xi_k)$. So $c(f'(s))=f(\vec\xi)$, and $R(\vec\xi)\iff R'(2,s,0,0)\iff R'(2,f'(s),0,0)\iff R(f(\vec\xi))$. Several classes are joined into one by a first entry that names the class. $\square$

**Lemma 2 (GBC, and for definable classes in ZFC).** For $\kappa\le\beta$ and a class $R$ of finite sequences of ordinals, these are equivalent:

1. there is a $(\kappa,\beta)$-family for $R$;
2. some set forcing adds a strictly increasing $g:\beta+1\to\mathrm{Ord}$ that is the identity below $\kappa$, has $g(\kappa)>\beta$, and preserves $R$ in both directions.

*Proof.* (1⇒2) Force with $\mathcal P$, where larger functions are stronger. By the one-request rule the members that are defined at a given $\xi\le\beta$ are dense. So the union $g$ of the generic filter is defined on $\beta+1$. Any finitely many inputs are covered by one member of the filter, so $g$ is as required.

(2⇒1) Let a condition $p_0$ force that $\dot g$ is as required. By Replacement all possible values of $\dot g$ lie in one set of ordinals, so only a set part of $R$ matters. Let $\mathcal P$ be the set of all functions $f$ with $\kappa\subseteq\operatorname{dom}f\subseteq\beta+1$, with $\operatorname{dom}f\setminus\kappa$ finite, such that some $p\le p_0$ forces $f\subseteq\dot g$. The identity on $\kappa$ is in $\mathcal P$. For a request $\xi$ strengthen $p$ until it decides $\dot g(\xi)$. $\square$

**Lemma 3 (GBC).** VJ holds if and only if for every class $A$ there are arbitrarily large cardinals $\kappa$ such that for every $\lambda>\kappa$ some set forcing adds an elementary $j:(V_\lambda,\in,A\cap V_\lambda)\to(V_\theta,\in,A\cap V_\theta)$ with critical point $\kappa$ and $j(\kappa)>\lambda$.

Such $\kappa$ are called *strongly virtually $A$-extendible* by [Gitman and Hamkins](https://ar5iv.labs.arxiv.org/html/1706.00843). Below an inaccessible cardinal $\delta$, with all subsets of $V_\delta$ as classes, the right side is the characterization of "$\delta$ is virtually Woodin" in Dimopoulos, Gitman and Nielsen, Theorem 4.5(iii), with two differences. They use $H_\theta$ for regular $\theta$. And they ask for one $\kappa$ for each $A$, where Lemma 3 asks for arbitrarily large ones. The second difference is harmless, since a lower bound for $\kappa$ can be coded into $A$, as in the proof of Theorem 2, part 1. This is the reason for reading VJ as "Ord is virtually Woodin". Lemma 3 is used for nothing else.

*Proof.* (⇐) Let $A$ be $R$, with tuples coded as sets. Given $\beta\ge\kappa$ take a limit ordinal $\lambda>\beta$ and restrict $j$ to $\beta+1$. Use Lemma 2. (⇒) Let $e:\mathrm{Ord}\to V$ be a class bijection. Apply Lemma 1 to the relations "$e(x)=\xi$", "$e(x)\in V_\lambda$", "$e(s)$ is a sequence of length $k$", "$e(s)$ has value $e(x)$ at place $k$" and "$(V_\lambda,\in,A\cap V_\lambda)$ satisfies formula number $\psi$ at the sequence $e(s)$". Take $\kappa>\omega$ that serves for them. Given $\lambda>\kappa$, let $\beta\ge\lambda$ be above all $x$ with $e(x)\in V_\lambda$ and all $s$ with $e(s)$ a finite sequence from $V_\lambda$. Let $g$ be as in Lemma 2. Put $j(e(x))=e(g(x))$ for $e(x)\in V_\lambda$. Sequences go to sequences entry by entry, and formula numbers are fixed. So $j$ is elementary into the structure at $\theta=g(\lambda)$. If $e(x)=\xi$ then $e(g(x))=g(\xi)$, so $j$ agrees with $g$ on ordinals. Finally $\kappa$ is a cardinal. Otherwise some $q:\mu\to\kappa$ with $\mu<\kappa$ is onto. For large $\lambda$ it lies in $V_\lambda$, and $j(q)$ has the same values as $q$ on $\mu=j(\mu)$. So $j(q)$ is not onto $j(\kappa)$, a contradiction. $\square$

## 3. Results

> **Theorem 1 (ZFC).** $P_1$ holds if and only if $W$ is consistent.

Write $T_1$ for ZFC with one virtually Woodin cardinal, and $T_{\rm rem}$ for ZFC with at least $r$ remarkable cardinals, one axiom for each standard $r$.

> **Theorem 2.**
> 1. $T_1$ proves $\operatorname{Con}(W)$.
> 2. $W$ proves $\operatorname{Con}(S)$.
> 3. $S$ proves $\operatorname{Con}(T_{\rm rem})$.

> **Corollary.** Over ZFC, $P\Rightarrow P_2\Rightarrow P_1\Rightarrow R$. If ZFC + R is consistent, it does not prove $P_1$. If ZFC + $P_1$ is consistent, it does not prove $P_2$. Also $P_1$ implies $\operatorname{Con}(S)$, and if $W$ is consistent, ZFC does not prove the converse.

Theorem 1 and part 2 of Theorem 2 use no published theorem on large cardinals. Part 1 assumes Theorem 4.5 and Proposition 4.4 of Dimopoulos, Gitman and Nielsen. Part 3 and Proposition 3 assume the published results that the source note cites. The corollary and the table of the summary assume all of these, and those that virtual.md cites. Sections 4 and 5 prove that $P_1$ gives $\operatorname{Con}(W)$. Section 6 proves the converse. Section 7 proves Theorem 2 and the corollary. Proposition 3 is in section 8.

## 4. From the finite question to a linear order with recursions

### 4.1 The limit order

Fix $d$ and $F$. Take witnesses for $n=3,4,\dots$ and a nonprincipal ultraproduct. Let $L$ be the union of its stages $X_0\subseteq X_1\subseteq\cdots$ of standard index. Write $D(x,y,z)$ for "two of the three letters agree, or $x$ swaps $y$ and $z$".

* $L$ is a linear order. Each letter of $X_i$ is at most $b_i$. So the records $b_0<b_1<\cdots$ are cofinal in $L$, and $L$ has no last letter. $L$ is closed under the swaps $s_a$, $a\in L$.
* *(Greedy equation.)* For every $w\in L^d$: $w\in K$ if and only if $w$ has no earlier neighbor in $K\cap L^d$. Indeed $w$ is over some $X_l$ with $l$ standard. If it is rejected, there is a witness over $X_{l+1}$. If it is kept, rule 1 at every standard $l'\ge l$ excludes a witness over $X_{l'+1}$.
* *(Moves.)* Let $i<j$ be standard. There is $a\in L$ with $D_a\cap L\ne\varnothing$ such that each $q\in D_a\cap L$ gives a map
  $$f_q(x)=s_q(x)\quad\text{on}\quad L_{<b_i}\cup([b_i,b_j]\cap D_q\cap L).$$
  It is the identity below $b_i$, sends its other inputs above $b_j$, and $w\in K\iff f_q(w)\in K$ for words $w$ over its domain. This is rule 2, because $L$ is contained in every stage of nonstandard index, so in $X_{n-1}$. Given $q\in D_a\cap L$ and $x\in[b_i,b_j]\cap L$, choose a standard $l\ge j+1$ with $q,x\in X_l$. The rule gives $r\in D_a\cap L$ with $f_q\subseteq f_r$ and $x\in\operatorname{dom}f_r$.

$L$ need not be well-ordered.

### 4.2 The Coding Lemma

**Recursive definitions.** Let $k\ge1$. Let $\varphi(i,x)$ be a first-order formula, with $i$ a $k$-tuple and $x$ a tuple of variables. It may use $<$, $D$, relations defined before, and a new symbol $S$. The recursive definition $\varphi$ asks for a relation $S$ with
$$S(i,x)\iff\varphi(i,x,S^{<i}),$$
where an atom $S^{<i}(i',x')$ means "$i'<i$ and $S(i',x')$", and $i'<i$ is **lexicographic on $L^k$**. Quantifiers range over all of $L$. A definition without $S$ is included. A *system* is a finite list of such definitions, each using only earlier ones.

> **Coding Lemma.** For every system $S_1,\dots,S_N$ there are $d$, $F$ and $r$ such that the following holds in every limit order $L$ for $(d,F)$. Let $\tau_1<\dots<\tau_r$ be letters of $L$. Then there are relations $S_1,\dots,S_N$ on $L$ that satisfy the system, and for each $l$ a fixed way to write a word $w_l(i,x)$ whose letters are entries of $i$ and $x$ and the letters $\tau_1,\dots,\tau_r$, such that $S_l(i,x)\iff w_l(i,x)\in K$.

virtual.md, section 4, gives this for recursions along single letters, in outline. Recursions along tuples are needed for Rec$_d$. Here is the full construction.

**Layout.** A word is a *head* followed by a *suffix*. The head has the slots

> tags (r slots), phase, stage (k slots), gate, comparison, flag, data (M slots),

in this order, where $k$ and $M$ are large enough for all definitions. A head is *well formed* if its tag slots hold $\tau_1,\dots,\tau_r$ and its phase, gate and flag are tags of the kinds described below. Words with other heads may be kept or not. They play no role.

**Transitions.** $F$ will describe a finite list of *transitions* from a word $w$ (the source) to an earlier word $v$ (the target). A transition is a finite conjunction of atoms of two kinds: "the letters in two given head slots, of $w$ or of $v$, are equal", and "$D$ holds for the letters in three given head slots". Each transition says which tags stand in the phase, gate and flag of $w$. It says that $v$ has the same tags as $w$. It prescribes each further head slot of $v$ as equal to some slot of $w$, except that a slot may be left free where this is stated. We arrange that

* (T1) $w$ and $v$ are neighbors, $v$ earlier, exactly when $v<w$, some transition $c$ has all its atoms true, **and** the suffix of $v$ is a suitable witness; a suitable suffix exists as soon as one transition has all its atoms true;
* (T2) in every transition from a well-formed head, the target head is well formed and differs from the source head.

Suppose this is done, and $w$ has a well-formed head $h$. By (T2), if $v$ is an earlier neighbor of $w$, then the head of $v$ is earlier than $h$. The suffix of $w$ is never tested. So whether $w\in K$ depends on $h$ only. Write $h\in K^*$. By the greedy equation and (T1)
$$h\in K^*\iff\text{no transition leads from }h\text{ to an earlier head in }K^*.\tag{1}$$

**From atoms to triples.** All triples in $F$ must hold at the same time, so $F$ is a conjunction of $D$-atoms on slots of $w$ and $v$. We have to express "one of the transitions $1,\dots,k_0$ has all its atoms true" with auxiliary letters in the suffix of $v$.

* Put $U(x,y,z)=D(x,y,z)\wedge D(y,x,z)$. This says that two of the three letters agree. If they are distinct, then $x$ moves $y$, so $y<x$, and $y$ moves $x$, so $x<y$.
* *"$x=y$ or $z=w$".* Use five disjoint pairs $(p,p')$ of tag slots and for each pair three auxiliary letters $b,t,u$ with
  $$U(p,p',b),\quad U(x,y,t),\quad U(z,w,u),\quad U(t,p,b),\quad U(u,p',b).$$
  If $x=y$, take $(b,t,u)=(p',p,z)$. If $z=w$, take $(b,t,u)=(p,x,p')$. Suppose both equalities fail. One of the five pairs contains none of the letters $x,y,z,w$. For this pair $t\in\{x,y\}$ and $u\in\{z,w\}$, so $t,u\notin\{p,p'\}$. Also $b\in\{p,p'\}$. Then $U(t,p,b)$ forces $b=p$, and $U(u,p',b)$ forces $b=p'$, which is impossible.
* *Links.* Let $g\neq h$ be two tags, and let $e_1,\dots,e_{k_0-1}$ be auxiliary letters, $e_0=g$, $e_{k_0}=h$. The *link* of transition $c$ is the equality $e_{c-1}=e_c$. For every atom of transition $c$ demand "the atom or the link of $c$". If every transition has a false atom, then all links hold and $g=h$, a contradiction. If all atoms of transition $c$ are true, put $e_0=\dots=e_{c-1}=g$ and $e_c=\dots=e_{k_0}=h$. Then all links except that of $c$ hold, and all demands are met.
* *Writing the demands.* For an equality atom use the gadget. For an atom $D(x,y,z)$ demand $D(x,y,z')$ and "$z'=z$ or the link" with a new auxiliary letter $z'$. If the atom is true take $z'=z$. If the link holds take $z'=y$. Conversely, if the link fails then $z'=z$.

In each triple the three positions are distinct. Atoms that repeat a position are true and are left out. The auxiliary letters may be any letters of $L$, because all words are allowed. This gives (T1). Note that (T1) is used only for sources with a well-formed head, where the tags are distinct.

**Phases and gates.** Definition number $l$ has its own phase tag, and these increase with $l$. Write its formula $\varphi_l$ with the following kinds of formulas: $\neg(\chi\vee\chi')$; $\neg\exists y\,\chi$; the negated atoms $\neg(x=y)$, $\neg D(x,y,z)$, $\neg S_{l'}(i',x')$ for $l'<l$, and $\neg S_l^{<i}(i',x')$; and the atom $x<y$. Every first-order formula is equivalent to one written in this way. List all subformulas $\psi_0,\dots,\psi_s$ with $\psi_s=\varphi_l$, smaller ones first, and let $\psi_s$ not be one of the atoms or negated atoms (add a double negation if it is). Each $\psi_m$ has a gate tag, and these increase with $m$. Below them all is an end gate. Each atom $x<y$ gets a second, lower gate of its own. All variables other than $i$ have data slots. The stage slots hold $i$, filled up with $\tau_1$. The flag is $\tau_1$ or $\tau_2$. Unless something else is said, a target copies all slots, and has comparison $\tau_1$ and flag $\tau_1$. From flag $\tau_2$ and from the end gate there are no transitions. So by (1) such heads are in $K^*$.

* *$\neg(\chi\vee\chi')$:* to the gates of $\chi$ and of $\chi'$.
* *$\neg\exists y\,\chi$:* to the gate of $\chi$, with the data slot of $y$ left free.
* *$\neg(x=y)$, $\neg D(x,y,z)$:* to the end gate, with the atom as a condition.
* *$\neg S_{l'}(i',x')$:* to phase $l'$, its top gate, stage $i'$ and data $x'$, other slots filled with $\tau_1$.
* *$\neg S_l^{<i}(i',x')$:* to the same phase, its top gate, stage $i'$ and data $x'$, other slots filled with $\tau_1$.
* *$x<y$:* to the second gate of this atom, with comparison $y$. From the second gate with flag $\tau_1$: to the same head with comparison $x$ and flag $\tau_2$.

(T2) holds: in each case the phase, the gate or the flag changes. In the recursive call the gate changes, since a negated atom is not at the top gate.

*Claim.* For a well-formed head $h$ of phase $l$, stage $i$, gate of $\psi_m$, comparison and flag $\tau_1$ and data $z$: $h\in K^*$ if and only if $\psi_m$ is true at $(i,z)$, where $S_{l'}(i',x')$ is *defined* to mean that the head of phase $l'$, stage $i'$, top gate and data $x'$ (other slots $\tau_1$) is in $K^*$.

*Proof.* By induction on the finite number $m$. No induction along $L$ is used.

* In the first three items the target has a lower gate and the same phase and stage, so it is earlier. Use (1) and the claim for smaller $m$. The end gate is always in $K^*$.
* A call to phase $l'<l$ is earlier, since the phase comes before the stage. So $h\in K^*$ exactly when $S_{l'}(i',x')$ fails.
* A recursive call goes to a higher gate of the same phase. So it is earlier exactly when $i'<i$ lexicographically. Hence $h\in K^*$ exactly when not both $i'<i$ and $S_l(i',x')$.
* At the second gate of $x<y$ the target has the same slots before the comparison. The comparison changes from $y$ to $x$ and the flag from $\tau_1$ to $\tau_2$. So the target is earlier exactly when $x<y$; for $x=y$ it is later. The target is in $K^*$. So the head at the second gate is in $K^*$ exactly when $x<y$ fails. By (1) the head at the first gate is in $K^*$ exactly when $x<y$. $\square$

For $m=s$ the claim is the equation of definition $l$. The data slots that do not hold $x$ play no role, since $\varphi_l$ has only the free variables $i,x$. This proves the Coding Lemma. $\square$

The script [full_words_check.py](full_words_check.py) tests two steps on random systems: the passage from atoms to triples, and the gates for one recursion along pairs of letters. See section 10.

### 4.3 One order with all recursions

**The language $\Lambda_0$** has $<$, $D$ and, built up step by step, a symbol $S_\varphi$ for each recursive definition $\varphi$ in the symbols built before. Write $\operatorname{Sw}(a,q,z)$ for "$a,q,z$ are distinct and $D(a,q,z)$", that is, $a$ swaps $q$ and $z$.

**Good.** Let $\Phi$ be a finite list of relations on $L$, let $c\le t$ be in $L$ and $a\in L$. Put $Q_a=\{q:\exists z\operatorname{Sw}(a,q,z)\}$. For $q\in Q_a$ let $f_q$ be the identity on $L_{<c}$, and let $f_q(x)=z$ for $c\le x\le t$ with $\operatorname{Sw}(q,x,z)$. The letter $a$ is a **family letter** over $(c,t)$ for $\Phi$ if $Q_a\neq\varnothing$ and for every $q\in Q_a$:

* $f_q(x)>t$ for $x\in\operatorname{dom}f_q$ with $x\ge c$;
* $f_q$ preserves $<$ and all relations in $\Phi$ in both directions;
* for every $x\le t$ there is $r\in Q_a$ with $f_q\subseteq f_r$ and $x\in\operatorname{dom}f_r$.

$L$ is **good for $\Phi$** if for every $b$ there is $c\ge b$ such that for every $t\ge c$ there is a family letter over $(c,t)$ for $\Phi$.

**The theory $\Sigma_0$** says: $<$ is a linear order without a last element; $D$ holds when two arguments agree; $\operatorname{Sw}(a,q,z)$ implies $q,z<a$ and $\operatorname{Sw}(a,z,q)$, and $z$ is unique for given $a,q$; each $S_\varphi$ satisfies its recursion; and $L$ is good for each finite list $\Phi$ of formulas of $\Lambda_0$. The last two are schemes.

**Lemma 4.** If $P_1$ holds, $\Sigma_0$ has a model.

*Proof.* By compactness take a finite part. It mentions finitely many symbols and finitely many lists $\Phi$. Make one system that contains all the definitions of these symbols, with those they need, and one definition without recursion for each formula in a list $\Phi$. Take $d,F,r$ from the Coding Lemma, a limit order $L$ for $(d,F)$ by $P_1$, and tags $\tau_1<\dots<\tau_r$ in $L$. The recursions hold. Let $b\in L$. Choose a record $c=b_i\ge b$ above all tags. Given $t\ge c$ choose $j>i$ with $b_j\ge t$, and let $a$ be the letter for $i,j$ from section 4.1. Its maps, restricted to inputs at most $t$, fix the tags and send $[c,t]$ above $b_j\ge t$. If $R$ is a relation of the system and $\vec x$ lies in the domain of $f_q$, then the word for $R(\vec x)$ goes to the word for $R(f_q(\vec x))$. Since $f_q$ preserves $K$, it preserves $R$. The order $x<y$ is preserved for the same reason, if it is put into the system. Requests are answered by section 4.1. $\square$

## 5. From the order to a model of W

Fix a model $L$ of $\Sigma_0$. Let $\mathcal T$ be the set of relations on $L$ that are definable in $\Lambda_0$ with parameters. Six facts follow. They are (i) to (vii) of GK, section 4. There a good order has one *total* map for each $(c,t)$, and here it has a family. The observation that makes this harmless is:

> **(★)** Let $a$ be a family letter over $(c,t)$. For any finitely many letters $x_1,\dots,x_k\le t$, with $k$ a standard number, some $q\in Q_a$ has all of them in $\operatorname{dom}f_q$. Start with any member and make $k$ requests. And *all* letters below $c$ are in the domain of *every* $f_q$.

1. **Recursion.** $\mathcal T$ is closed under first-order definitions with parameters, and under recursion along $L^k$: a parameter is carried along as an extra argument $x$ that no call changes. Simultaneous recursions are one recursion with an extra argument from a finite set of parameters. In particular every graph in $\mathcal T$ on $L^d$ has a greedy kernel in $\mathcal T$: use the definition $S(w)\iff\neg\exists v\,(S^{<w}(v)\text{ and there is an arrow from }w\text{ to }v)$.
2. **Least elements.** Every nonempty $X\subseteq L$ in $\mathcal T$ has a least element. Let $C(x)\iff X(x)\wedge\neg\exists y\,C^{<x}(y)$. If $x\in X$ is not in $C$, some $y<x$ is in $C$. So $C\ne\varnothing$. Let $x\in C$ and suppose $z<x$ is in $X$. Then $z\in C$ or some $y<z$ is in $C$. Both contradict $C(x)$. So $x$ is the least element of $X$. By minimizing one coordinate after another the same holds for subsets of $L^d$. Hence a recursion has at most one solution in $\mathcal T$.
3. **Good with parameters.** For relations in $\mathcal T$ defined with parameters $\vec p$, use goodness for the formulas without parameters and take $b>\vec p$. The parameters lie below $c$ and are fixed.
4. **Closure points.** Let $G_1,\dots,G_k$ be partial functions on powers of $L$ with graphs in $\mathcal T$. There are arbitrarily large $c$ such that each $G_m$ sends arguments below $c$ to values below $c$. Take $c$ that serves for the graphs. Suppose $G_m(\vec x)=y\ge c$ with $\vec x$ below $c$. Take a family letter over $(c,y)$ and by (★) a member $f$ with $y$ in its domain. Then $G_m(\vec x)=f(y)>y$, a contradiction.
5. **Pairing.** There is a bijection $p:L^2\to L$ with graph in $\mathcal T$ and $x,y\le p(x,y)$. The proof in GK (vii) uses recursion, least elements and closure points, and a jump at one place only. There, a letter $s$ is supposed to be no code, which gives $p(r,0)<s$ for all $r$. One takes $c\ge s$, $c>0$, that serves for the graph of $p$, and a jump over $(c,c)$. Here take a family letter over $(c,c)$ and a member $f$ defined at $c$. It fixes $0$ and $p(c,0)<s\le c$, and $f(c)>c$. So $p(c,0)=p(f(c),0)$, which contradicts injectivity.
6. Since $L$ has no last element and $b$ is arbitrary in 3 and 4, we may always take $c$ above any given letters.

**A better order.** The theory $\Sigma$ of GK, section 5, for $m=1$, is taken over with the following changes. The symbol $H$ is replaced by $D$, with the axioms on $D$ of $\Sigma_0$. Clause (d) is replaced by: $L$ is good, in the sense of section 4.3, for each finite list of formulas with parameters. So the language has $<$, $D$, a unary $A$, a binary $E$, and a symbol $K_\varphi(w;q)$ for each formula $\varphi(w,v;q)$ built before. The axioms are:

* (a) the axioms of $\Sigma_0$ on $<$ and $D$;
* (b) $K_\varphi(\cdot;q)$ is a greedy kernel of the graph $\varphi(\cdot,\cdot;q)$;
* (c) every nonempty definable set of letters has a least element;
* (d) $L$ is good for each finite list of formulas with parameters;
* (e) $E(x,y)$ implies $A(x)$, $A(y)$, $x<y$. Different letters in $A$ have different sets of $E$-predecessors. Each definable subset of $\{x\in A:x<b\}$, for any $b$, is the set of $E$-predecessors of some letter in $A$.

**Lemma 5.** $\Sigma$ has a model.

*Proof.* This is GK, Lemma 4. Its proof takes a finite part of $\Sigma$ and finds $A,E\in\mathcal T$ by one recursion along a power of $L$, for which the finite part of (e) holds. Of $L$ it uses only this: $\mathcal T$ is closed under first-order definitions and recursion along $L^k$; least elements and uniqueness of kernels in $\mathcal T$; closure points; and the pairing $p$. These are facts 1, 2, 4 and 5. Jumps are not used in any other way. I went through that proof with this question. Once $A,E\in\mathcal T$ are found, the symbols $K_\varphi$ have meanings in $\mathcal T$ by fact 1. So (b), (c) and (d) hold by facts 1, 2 and 3, whatever $A$ and $E$ are. $\square$

From now on $L$ is a model of $\Sigma$, and $\mathcal T$ is the set of relations definable with parameters in its language. Clause (b) gives kernels. Recursion along $L^k$ follows from kernels by GK (iv). So facts 1 to 6 hold again.

**The model.** Let $M=(A,E)$, with the relations of $\mathcal T$ on $A$ as classes. By (e) the sets are exactly the bounded classes.

* Extensionality, Foundation, class comprehension, pairs, unions, Separation and global choice are as in GK: they use (e), fact 1 and fact 2. Replacement and Infinity use closure points: the image of a set $x$ under a class function $G$ lies below any $c>x$ that is closed under $G$.
* *Power Set.* Let $x\in A$. Let $\operatorname{Sub}(y)$ say that $y\in A$ and all $E$-predecessors of $y$ are $E$-predecessors of $x$. Let $c>x$ serve for $E$ and $\operatorname{Sub}$. Suppose $\operatorname{Sub}(y)$ with $y\ge c$. Take a family letter over $(c,y)$ and one member $f$ with $y$ in its domain. Then $f(y)>y$ and $\operatorname{Sub}(f(y))$. Every $u<x$ is in the domain of this same $f$ and is fixed, so $E(u,y)\iff E(u,f(y))$. All predecessors of $y$ and of $f(y)$ are below $x$. So $y$ and $f(y)$ have the same predecessors, which contradicts (e). Hence all subsets of $x$ are below $c$ and form a set.
* *Ordinals.* As in GK there is an isomorphism $o$ in $\mathcal T$ from $(L,<)$ onto the ordinals of $M$. The proof uses recursion, least elements, closure points and (e).
* *Rec$_d$.* Pull a class graph on $\mathrm{Ord}^d$ back by $o$, take its kernel, and carry it over.

**VJ holds in $M$.** Let $R\subseteq\mathrm{Ord}^4$ be a class of $M$. Let $R_o=\{\vec x\in L^4:R(o(\vec x))\}$. This is in $\mathcal T$. Take arbitrarily large $c$ that serve for $R_o$, and put $\kappa=o(c)$. Let $\beta=o(t)\ge\kappa$ and let $a$ be a family letter over $(c,t)$. For $q\in Q_a$ put
$$g_q=\{(o(x),o(f_q(x))):x\in\operatorname{dom}f_q\}.$$

* Each $g_q$ is a set of $M$. It is a class, and it is the image of a subset of $\beta+1$ under a class function.
* *The collection $\mathcal P=\{g_q:q\in Q_a\}$ is a set of $M$.* All $q\in Q_a$ are below $a$. So $\{o(q):q\in Q_a\}$ is a class bounded by $o(a)$, and hence a set. The function $o(q)\mapsto g_q$ is a class, because its graph is definable from relations in $\mathcal T$. Use Replacement.
* $\mathcal P$ is a $(\kappa,\beta)$-family for $R$. Each item in the definition is the corresponding item for family letters.

So $M$ with its classes is a model of $W$. This proves one half of Theorem 1. $\square$

Note that $\mathcal P$ is one set of $M$ only because the family is named by a single letter $a$. Without it one would have a class of functions for each request, and no forcing.

## 6. From a model of W to the finite question

Let $(M,\mathcal S)$ be a model of $W$, where $\mathcal S$ is its set of classes. It need not be well-founded, and its natural numbers may be nonstandard. Let $n\ge3$, $d\ge2$ and $F$ be given in the real world. We find a finite witness among the ordinals of $M$. Until "Stages" we argue inside $M$.

**Labels.** The alphabet is $\mathrm{Ord}$. Let $e:\mathrm{Ord}\to V$ be a class bijection. Every ordinal is $3\xi+\varepsilon$ for exactly one $\xi$ and one $\varepsilon<3$, and $3\xi\ge\xi$. Call a set $p$ an *upward matching* if it is an injective function on a set of ordinals and each of its inputs is smaller than each of its outputs. We treat $p$ as the matching with pairs $\{x,p(x)\}$.

* If $\varepsilon\in\{1,2\}$ and $e(\xi)=(\mathcal C,p,\gamma)$, where $\gamma$ is an ordinal, $\mathcal C$ is a set of upward matchings, $p\in\mathcal C$ and all letters of $p$ are below $3\xi$: the letter $3\xi+\varepsilon$ carries $p$.
* If $\varepsilon=0$ and $e(\xi)=(\mathcal C,\gamma,\gamma')$ with such a $\mathcal C$ and ordinals $\gamma,\gamma'$: the letter $3\xi$ carries all pairs $(3\zeta+1,3\zeta+2)$ with $3\zeta+2<3\xi$ and $e(\zeta)=(\mathcal C,p,\gamma)$ for a $p\in\mathcal C$.
* All other letters carry the empty matching.

*Every nonempty set $\mathcal C$ of upward matchings has a name.* Let $\sigma$ be above all letters of members of $\mathcal C$. Only a set of $\gamma$ occur in some $e(\xi)=(\mathcal C,p,\gamma)$ with $\xi\le\sigma$. Choose $\gamma$ outside this set. Then for each $p\in\mathcal C$ the index of $(\mathcal C,p,\gamma)$ is above $\sigma$, so its two letters $3\xi+1,3\xi+2$ carry $p$. In the same way choose $\gamma'$ such that the index $\xi$ of $(\mathcal C,\gamma,\gamma')$ is above all these letters. Then the letter $a=3\xi$ moves exactly these letters, two for each member of $\mathcal C$. Call $a$ a name of $\mathcal C$.

**Greedy set.** The matchings form a class. Draw an arrow from $w$ to $v$, for words in $\mathrm{Ord}^d$, if $v<w$ and $w,v$ are neighbors for $F$. By Rec$_d$ there is a class $K$ with: $w\in K$ if and only if $w$ has no earlier neighbor in $K$. This is the place where the long recursion is used.

**Families.** By VJ and Lemma 1 there are arbitrarily large $\kappa$ that serve for $K\subseteq\mathrm{Ord}^d$. Call them good. For a good $\kappa$ and $\beta\ge\kappa$ let $\mathcal P$ be a $(\kappa,\beta)$-family for $K$, and let $\mathcal C=\{f\restriction[\kappa,\beta]:f\in\mathcal P\}$.

* Each member is an upward matching from $[\kappa,\beta]$ to ordinals above $\beta$.
* *One request.* If $p=f\restriction[\kappa,\beta]$ and $x\in[\kappa,\beta]$, take $f'\supseteq f$ in $\mathcal P$ with $x$ in its domain. Then $p\subseteq f'\restriction[\kappa,\beta]$.
* *Preservation.* Let the letter $q$ carry $p=f\restriction[\kappa,\beta]$. Let $w$ be a word whose letters are below $\kappa$ or are inputs of $p$. Then $s_q(w)=f(w)$, because $q$ does not move letters below $\kappa$, and $\kappa\subseteq\operatorname{dom}f$. So $w\in K\iff s_q(w)\in K$.

Write $a(\kappa,\beta)$ for a name of this $\mathcal C$.

**Stages.** Now we work outside $M$ and use that $n$ is standard. Let $b_0>0$ be good and $X_0=\{0,b_0\}$. Given a finite $X_l$ with largest letter $b_l$ and $l<n$, let $X_{l+1}$ consist of

* the letters of $X_l$, and $s_a(x)$ for $a,x\in X_l$;
* the letters of one earlier neighbor in $K$ for each word in $X_l^d$ that is not in $K$;
* if $1\le l<n-1$: for each $i<l$ the letter $a_{il}=a(b_i,b_l)$ and one letter that it moves;
* if $l<n-1$: for all $i<j<l$, all $q\in X_l$ moved by $a_{ij}$ and all $x\in[b_i,b_j]\cap X_l$, a letter $r$ moved by $a_{ij}$ with $M_q\subseteq M_r$ and $x\in D_r$;
* a good $b_{l+1}$ above $b_l$ and above all letters just listed.

Let $A=X_n$. Each $M_a$ is restricted to pairs with both letters in $A$, and $K$ to $A^d$. This is a finite chain with matchings of earlier letters, $0=\min A\in X_0$, and $b_l=\max X_l$ strictly increases.

**Checks.** Whether two words over $A$ are neighbors depends only on pairs inside $A$. So restriction does not change it.

* *Rule 1.* Swap images are in the next stage. Let $w\in X_l^d$, $l<n$. If $w\notin K$, a witness was added to $X_{l+1}$. If $w\in K$, there is no earlier neighbor in $K$ at all.
* *Rule 2, first part.* Let $i<j<n-1$ and $a=a_{ij}\in X_{j+1}$. The moved letter added with it is in $X_{j+1}\subseteq X_{n-1}$. Its partner is in $X_{j+2}\subseteq A$. So $D_a\cap X_{j+1}\ne\varnothing$ also after restriction. Let $q\in D_a\cap X_{n-1}$. Then $q$ carries a part of a member of $\mathcal C$, so its pairs join letters of $[b_i,b_j]$ to letters above $b_j$. If $w$ is a word over $X_{n-1}$ whose letters are below $b_i$ or in $[b_i,b_j]\cap D_q$, then $s_q(w)$ is over $A$, and preservation was shown above.
* *Rule 2, requests.* Let $j+1\le l<n-1$, $q\in D_a\cap X_l$ and $x\in[b_i,b_j]\cap X_l$. A letter $r\in X_{l+1}$ was added. Since $l+1\le n-1$, the partners $s_a(r)$ and $s_r(x)$ are in $X_{l+2}\subseteq A$. So $r\in D_a$ and $x\in D_r$ after restriction, and $M_q\subseteq M_r$ remains true.

So every instance of $P_1$ holds. This completes Theorem 1. $\square$

One can also ask that all matchings are increasing, as R does. The matchings of the families are restrictions of increasing functions.

## 7. Comparison with the neighbours

**Theorem 2, part 1.** *$T_1$ proves $\operatorname{Con}(W)$.* Let $\delta$ be virtually Woodin. It is inaccessible, by Proposition 4.4 of Dimopoulos, Gitman and Nielsen. Take the sets in $V_\delta$ with all subsets of $V_\delta$ as classes. This is a model of GBC. Rec$_d$ holds, because $\delta^d$ is well-ordered lexicographically and every subset is a class. For VJ let $R\subseteq\delta^4$ and $b<\delta$. Let $A\subseteq H_\delta$ code, with three tags, the class $R$, the ordinal $b$ and the set of all ordinals below $\delta$. By Dimopoulos, Gitman and Nielsen, Theorem 4.5(iii), there is $\kappa<\delta$ such that for each regular $\theta\in(\kappa,\delta)$ some set forcing adds an elementary $\pi:(H_\theta,\in,A\cap H_\theta)\to(H_\mu,\in,A\cap H_\mu)$ with critical point $\kappa$ and $\pi(\kappa)>\theta$.

* $\kappa>b$. Otherwise take $\theta>b$. The ordinal $b$ is defined in both structures by the same formula, so $\pi(b)=b$. But $\pi(b)\ge\pi(\kappa)>\theta>b$.
* Given $\beta\in[\kappa,\delta)$, take a regular $\theta\in(\beta,\delta)$ and $g=\pi\restriction(\beta+1)$. By the third tag its values are below $\delta$. Below a condition that decides $\pi(\beta)$ they have a fixed bound below $\delta$. Lemma 2, with this condition as $p_0$, gives a $(\kappa,\beta)$-family for $R$. Its members are functions between bounded sets of ordinals, so it is an element of $V_\delta$.

So $(V_\delta,\mathcal P(V_\delta))$ is a model of $W$. $\square$

**Part 2.** *$W$ proves $\operatorname{Con}(S)$.* Work in $W$. As in GK, section 7, recursion along $\mathrm{Ord}$ (for classes of assignments, see GK, section 3) gives a class $\mathrm{Sat}$ that says which formulas of set theory are true in $V$ at which assignments. Here "formula" includes those of nonstandard length. For each formula and assignment of parameters the defined collection is a class. So Separation, Replacement and VJ for it are instances of axioms of $W$. Hence every axiom of $S$ is true in the sense of $\mathrm{Sat}$. Truth passes along proofs, by induction on their length. A contradiction is not true. $\square$

**Part 3.** *$S$ proves $\operatorname{Con}(T_{\rm rem})$.* Work in $S$. Recall $E(\kappa,\lambda)$ from section 4 of the source note: $\operatorname{Col}(\omega,\lambda)$ forces over $L$ that there is an elementary $j:L_\lambda\to L_\theta$ with critical point $\kappa$ and $j(\kappa)>\lambda$. (In this part $L$ is the constructible universe.)

*There are arbitrarily large $\kappa$ such that $E(\kappa,\lambda)$ holds for all $L$-cardinals $\lambda>\kappa$.* Let $e$ be the canonical enumeration of $L$ by ordinals. It maps each uncountable $L$-cardinal $\lambda$ onto $L_\lambda$. Apply VJ with Lemma 1 to these definable relations on ordinals: "$e(x)=\xi$"; "$e(s)$ is a finite sequence of length $k$ from $L_\lambda$"; "$e(s)$ has value $e(x)$ at place $k$"; "$L_\lambda$ satisfies formula number $\psi$ at the sequence $e(s)$". Let $\kappa>\omega$ serve for them, and let $\lambda>\kappa$ be an $L$-cardinal. Take a family for $\beta=\lambda$ and the generic $g$ of Lemma 2. Finite sequences from $L_\lambda$ have indices below $\lambda$. So $h(e(x))=e(g(x))$, for $x<\lambda$, is an elementary map from $L_\lambda$ to $L_{g(\lambda)}$. It agrees with $g$ on ordinals, so its critical point is $\kappa$ and $h(\kappa)>\lambda$. By remark (i) of the source note $E(\kappa,\lambda)$ holds.

Let $r$ be a natural number. Take $r+1$ such cardinals $\kappa_1<\dots<\kappa_r<\kappa^*$. By Lemma 2 of the source note, applied in $L$, $\kappa^*$ is remarkable in $L$, so it is inaccessible in $L$. Hence $L_{\kappa^*}$ is a model of ZFC and $V=L$. By remark (ii) there, $L_{\kappa^*}$ satisfies $E(\kappa_i,\lambda)$ for all its cardinals $\lambda>\kappa_i$. By the same Lemma 2, applied in $L_{\kappa^*}$, the cardinals $\kappa_1,\dots,\kappa_r$ are remarkable there. (Section 11, item 1, says why $\kappa^*$ and the $\kappa_i$ are cardinals of $L$.) So each finite part of $T_{\rm rem}$ has a model. $\square$

**Proof of the corollary.**

* $P\Rightarrow P_2$ is trivial. $P_2$ implies $\operatorname{Con}(T_1)$ by virtual.md. By part 1, $T_1$ proves that $W$ has a model. So a contradiction in $W$ would give one in $T_1$. Hence $\operatorname{Con}(T_1)$ implies $\operatorname{Con}(W)$, which is $P_1$. In the same way $\operatorname{Con}(W)$ implies $\operatorname{Con}(S)$, and $\operatorname{Con}(S)$ implies $\operatorname{Con}(T_{\rm rem})$. The last is R, by Theorem 4 of the source note.
* *R does not give $P_1$.* By parts 2 and 3 and Theorem 4 of the source note, $W$ proves ZFC + R. So $P_1$ implies $\operatorname{Con}(\mathrm{ZFC}+R)$. If ZFC + R proved $P_1$, it would prove its own consistency.
* *$P_1$ does not give $P_2$.* By part 1, $T_1$ proves $\operatorname{Con}(W)$, hence ZFC + $P_1$. So $P_2$ implies $\operatorname{Con}(\mathrm{ZFC}+P_1)$. If ZFC + $P_1$ proved $P_2$, it would prove its own consistency.
* *$\operatorname{Con}(S)$ does not give $P_1$.* If ZFC proved that $\operatorname{Con}(S)$ implies $P_1$, then $W$ would prove $\operatorname{Con}(S)$, hence $P_1$, hence $\operatorname{Con}(W)$. So $W$ would be inconsistent. $\square$

## 8. All words, compared by largest letter first

Let $P_1^{\max}$ be $P_1$ with one change. Words are compared first by their largest letter, and lexicographically if the largest letters are equal. All words of length $d$ are still allowed, and "earlier" and "later" in the definition of neighbors and in rule 1 refer to the new order.

> **Proposition 3.** For each $n\ge3$, ZFC with at least $n-2$ remarkable cardinals proves $P_1^{\max}$ for this $n$ and all $d,F$. So over ZFC, $\operatorname{Con}(T_{\rm rem})$, and hence R, implies $P_1^{\max}$. If ZFC + R is consistent, ZFC + R does not prove that $P_1^{\max}$ implies $P_1$.

*Proof.* The proof of Theorem 2 of the source note ([section 5 there](README.md#5-upper-bound)) works with the new order. It uses three properties of the order on words, and all three hold.

* Words over the ordinals are well-ordered and each has only a *set* of predecessors. So the greedy set $K$ exists, by ordinary recursion.
* *Locality.* A word with largest letter $u$ has only predecessors with all letters at most $u$. Membership of these words in $K$ is defined by a recursion on sets that uses only letters up to $u$ and their matchings. So it has the uniform $\Delta_1$ definition that the source uses, and an elementary $j:L_\lambda\to L_\theta$ preserves $K$ on words over $\lambda$.
* *Records.* The letters of an earlier neighbor are at most the largest letter of the given word. So adding witnesses to $X_{l+1}$ does not disturb the record $b_{l+1}$.

Labels, families and stages are as in the source. Start with $X_0=\{0,b_0\}$, since $P_1$ asks for the least letter in $X_0$. The tested words are all words over $X_{n-1}\cap(A_{<b_i}\cup(B\cap D_q))$. For such a word $w$ and a condition that forces $p\subseteq\dot\jmath$, the word $s_q(w)$ is $\dot\jmath(w)$, as in the source.

For the second sentence, an instance of $P_1^{\max}$ is a bounded search, by the thinning argument of virtual.md, section 2, which does not depend on the order of the words. If it fails, this is provable in arithmetic, so $T_{\rm rem}$ is inconsistent. For the last sentence, suppose that ZFC + R proves the implication. Then ZFC + R proves $P_1$, against the corollary. $\square$

**The lower bound (sketch only).** I expect that $P_1^{\max}$ also gives $\operatorname{Con}(T_{\rm rem})$, so that it has exactly the strength of R. The coding in section 6.2 of the source uses words whose first letter $u$ is largest. From such a word, a target with first letter $u$ is earlier only if all its letters are at most $u$, and then the two orders agree. The calls that lower the first letter from $u$ to $u'$ need a change. Now the target may have auxiliary letters between $u'$ and $u$, and its bit may be wrong. One can try to make such targets rejected: let each target of such a call also see a word with the same head, a higher flag and only letters up to $u'$, which is always kept. That word is earlier exactly when the target has a letter above $u'$. I did not write out the coding with this change.

## 9. What this says about the source note

* **Both changes count.** The source note asked how much of the drop from virtually Woodin to remarkable is due to local words. With one interval, local words alone lower the strength from $W$ to remarkable cardinals, passing $S$ on the way. With full words, one interval instead of arbitrarily many lowers it from finitely many virtually Woodin cardinals to $W$.
* **Where the strength of $P_1$ comes from.** The moves give "Ord is virtually Woodin". The lexicographic scan of full words gives the long recursions, and with them a truth predicate for the whole universe. That is why $P_1$ lies strictly above $S$, where VJ is asked for definable classes only.
* **The pattern is the one of Greedy Words.** With one actual map in place of a family, GK finds the same theory with the Vopěnka principle in place of VJ. So replacing a map by a family of partial maps replaces "Ord is Vopěnka" by "Ord is virtually Woodin" and changes nothing else.
* **The place among published notions.** By [Gitman and Hamkins](https://ar5iv.labs.arxiv.org/html/1706.00843), the generic Vopěnka principle is equivalent to the form of Lemma 3 in which $j(\kappa)>\lambda$ is not demanded. So $W$ proves that principle. They also report, from work of Bagaria, Gitman and Schindler, that the levels of the generic Vopěnka scheme are equiconsistent with proper classes of virtually $C^{(n)}$-extendible cardinals. I expect $S$ to have the same consistency strength as that scheme. This is not proved here and not used.
* **By the project's criteria** $P_1$ is not a better principle than R or $P$. Its statement is shorter than that of $P$ by the intervals. Its exact strength is a theory of classes and not a familiar cardinal. I would keep it as a comparison and not list it on its own.

## 10. What is not shown

1. **No independent reader.** Both readers are the same model as the writer. A reading by another vendor is wanted. The steps I would read first: the Coding Lemma, in particular (T1), (T2) and the recursive call along tuples; the claim in Lemma 5 that GK's proof uses only the four facts named there; and the proof that $\mathcal P$ is a set of $M$.
2. **Largest letter first.** For $P_1^{\max}$ only the upper bound is proved. **The smallest open question left here: does $P_1^{\max}$ imply R over ZFC?** Section 8 has a sketch.
3. **Local words with many intervals** were not studied. So it is not known what the intervals add when words are local.
4. **$P_2$ and fixed $m$.** The method suggests that $P_m$ is equivalent to the consistency of $W$ with $m-1$ virtually Woodin cardinals, as GK shows for Greedy Words. That needs families below each boundary with parameters from above it. I did not write it out.
5. **One number of stages.** Nothing is claimed for a fixed $n$.
6. **Base theory.** Everything is over ZFC. Nothing is claimed over PA.
7. **VJ and the generic Vopěnka principle.** It is not shown whether $W$ keeps its consistency strength when VJ is replaced by the generic Vopěnka principle.
8. **Literature.** I opened the web versions of the two papers named in Lemma 3 and read automated extracts of the statements used. I did not read their proofs. I made no search for other work on the theory $W$.

**The script.** `python3 full_words_check.py` uses only the standard library. On 2027-01-01 it ran for 2.3 seconds. It printed

```
part 1: transitions tested: 1500
part 2: bits compared, of which true: (1176, 169)
no failure; seconds: 2.3
```

Part 1 takes 6 random systems of matchings on 13 letters and 250 random lists of one to three transitions for each. It checks by complete search over the auxiliary letters that the demands can be met exactly when some transition has all atoms true. Part 2 takes 6 random systems on 14 letters and one recursion along pairs of letters with two unbounded quantifiers. It compares the recursion with the bits that equation (1) gives at the top gate. Both parts are tests of single steps on well-ordered finite examples. They do not test $P_1$, and no complete set $F$ was built.

## 11. Changes after review

Written by Claude (claude-opus-5-6) on 2027-01-01, in a separate job that combined the two reports. It wrote neither the first text of this note nor the reports. Both readers found that the note holds as written. They named no false step and no gap, so nothing is withdrawn. Their remarks are answered here. The label in brackets is the report and the number of the finding.

1. **Why $\kappa^*$ and the $\kappa_i$ are cardinals of $L$** (a1; Theorem 2, part 3). A remarkable cardinal is by definition a cardinal, and the proof did not say why these ordinals are. The argument is the one at the end of the proof of Lemma 3. Let $E(\kappa,\lambda)$ hold for all $L$-cardinals $\lambda>\kappa$, and suppose that some $q\in L$ maps an ordinal $\mu<\kappa$ onto $\kappa$. Let $\lambda$ be an $L$-cardinal with $q\in L_\lambda$, and let $j:L_\lambda\to L_\theta$ be as in $E(\kappa,\lambda)$. Then $j(q)$ maps $j(\mu)=\mu$ onto $j(\kappa)$. But for $\xi<\mu$ we have $j(q)(\xi)=j(q(\xi))=q(\xi)<\kappa$, and $j(\kappa)>\kappa$. This is a contradiction. The proof now points to this item. Its steps are the same.
2. **Inaccessible** (a2; Theorem 2, part 1). Proposition 4.4 of the cited paper is now named at the place where it is used.
3. **The comparison after Lemma 3** (a3). The published statement asks for one $\kappa$ for each $A$. The text now names this difference and says why it is harmless. Lemma 3 is used for nothing else.
4. **The target $H_\mu$** (a4; Theorem 2, part 1). The reader found in an extract of the paper no condition on $\mu$, and asked for no change. The proof puts no condition on $\mu$: the third tag keeps the values below $\delta$ in any case.
5. **The part of virtual.md that is used** (b1). "Depends on" named section 6. The argument for two intervals is in sections 4 and 5. This job also added two uses that the list left out: section 6 for the last row of the table, and the thinning argument of section 2 for Proposition 3.
6. **Which parts assume published results** (b2). Section 3 now gives the full list.
7. **Recursion for classes of arbitrary sets** (b3). Sections 2 and 7 now point to section 3 of GK. There it is explained that the kernels give these recursions only when all $d$ are taken together, and that sets are coded by ordinals.
8. **The source note** has one added line that points to this note, because it calls the strength of one interval with full words open.
9. **Status.** It rises from draft to "checked by a second reader", since both verdicts are "holds as written" and only wording and pointers were changed. The sketch after Proposition 3 stays a draft.

No statement was changed, and no step of a proof was replaced. The script is the one that both readers ran.
