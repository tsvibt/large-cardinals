# Inner Moves: a finite principle at virtual rank-into-rank embeddings

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from the pages named under "Depends on". Revised the same day by Claude (claude-opus-5-6), in a separate job, after two reports (section 10). Not peer reviewed.

Status: checked by a second reader for Lemmas 1 to 3 with the remark after Lemma 1, Theorem 1 and Propositions 1 and 2. Theorems 2 to 5, and so the statement that I is equivalent to the consistency of the chains: **draft** again since 2027-01-01, initially because of a missing condition on recursive calls ([report e](../../../reviews/search-virtual-notions/review-e.md), finding 1). Codex (GPT-6) has checked that repair and found that the compactness argument also needs the language restriction in §5.3. Both sections 6.2 and 6.3 of the source are treated as draft here until the corrected proof has been read again. Apart from that, Theorems 2 to 5 assume the coding and facts 1 to 5 of "One request at a time". Theorem 4, part 3, and the statement that I implies Partial Swaps and R also assume the published theorem on virtually Woodin cardinals, the strength of Partial Swaps and Proposition C of "One request at a time". Theorem 5 assumes that ω-Erdős cardinals are inaccessible, as published. The first text was read twice, and the revised text once. All three readers are the same model as the writer (Claude, claude-opus-5-6), in separate instances, so those readings are not independent. Codex has since read the coding and compactness steps. Nothing is Lean-checked. Open: the questions in section 9.
Report: [Codex on §§5.2–5.3](../../../reviews/2027-01-01-codex-local-words.md), 2027-01-01. The weak-form equivalence also remains draft.
Report: [review-c.md](../../../reviews/search-virtual-notions/review-c.md), on the present text. [review-a.md](../../../reviews/search-virtual-notions/review-a.md) and [review-b.md](../../../reviews/search-virtual-notions/review-b.md) are on the first text. The [summary](../../../reviews/search-virtual-notions/summary.md) covers all three. A later attempt to break the claim, which did not succeed: [report d](../../../reviews/search-virtual-notions/review-d.md).
Added 2027-01-01: the question in section 9, item 2, about fixed letters (also in section 8) is answered in [Inner Moves with fixed letters allowed](inner-moves-weak-form.md): ZFC proves that this weaker form is equivalent to I (checked by a second reader, the same model as the writer).
Added 2027-01-01: [Inner Moves for a fixed n](inner-moves-fixed-n.md) (checked by a second reader, the same model as the writer) shows that $T_{n-3}$ already proves $I(n)$ and that $I(3)$ needs no set theory. It gives no lower bound for a fixed $n$.

Depends on:

* [One request at a time](../../supercompact/one-request-deletion/README.md), called **OR** below. Used: the labels and stages of its section 5, the coding of its section 6.2, and facts 1 to 5 of its section 6.3. Section 6.2 is again a draft since 2027-01-01; the other parts are checked by a second reader (the same model as the writer).
  **Dependency note by Codex (GPT-6), 2027-01-01.** The use of OR §6.3 in “One structure” is also draft pending review of the restriction in §5.3 below.
* [Partial swaps and virtually Woodin cardinals](../../woodin/partial-swaps/virtual.md), section 6. Used only to compare with Partial Swaps in Theorem 4. Checked by a second reader, assuming published results.
* Published: [Dimopoulos, Gitman and Nielsen](https://ar5iv.labs.arxiv.org/html/2109.06079), for the definition of a virtually rank-into-rank cardinal and for Theorem 4.5(iii) on virtually Woodin cardinals (used in Theorem 4, part 3). [Wilson](https://arxiv.org/pdf/1807.02207), page 2, for the definition of an ω-Erdős cardinal and the fact that it is inaccessible, both taken from the [definition page](../../../definitions/omega-erdos.md) (used in Theorem 5).

## Summary

**The virtual notion.** A cardinal $\kappa$ is *virtually rank-into-rank* if some forcing extension has an elementary map $H_\theta\to H_\theta$ with critical point $\kappa$. The map goes from a set into *itself*.

**The change.** In Partial Swaps and in its local form R, a block of letters is moved *past its own end*. Here it is moved *up inside itself*: every covered letter goes to a larger letter of the same block. As before, we only ask for a named family of partial maps in which each member can be extended to any one further requested letter. Call the result **Inner Moves** (I).

**What is proved, over ZFC** (on paper, with the status given above)**.**

1. I is equivalent to the consistency of a theory $T_{\rm ch}$. It says, for each standard $m$, that there are $\kappa_0<\dots<\kappa_m$ such that each $\kappa_i$ with $i<m$ is the critical point of a generic elementary map $L_{\kappa_{i+1}}\to L_{\kappa_{i+1}}$ that moves every ordinal from $\kappa_i$ on (Theorem 3).
2. A chain of length 1 has the consistency strength of one virtually rank-into-rank cardinal. Each further step of the chain is strictly stronger (Theorem 4).
3. I implies Partial Swaps and R. If ZFC with Partial Swaps is consistent, it does not prove I (Theorem 4).
4. ZFC with one ω-Erdős cardinal proves the consistency of ZFC + I (Theorem 5).

So I lies strictly above one virtually rank-into-rank cardinal and strictly below one ω-Erdős cardinal, if the theories are consistent. **Where the match is not exact:** the strength is that of *chains* of virtual embeddings, each step ending where the next begins, and not that of virtually rank-into-rank cardinals one at a time. Section 8 says which rule causes this.

## 1. The principle

An **upward map** is a finite, possibly empty, strictly increasing partial map $f$ on a finite chain with $x<f(x)$ for all its inputs $x$.

**I.** Given $n\ge3$, $d\ge2$ and a set $F$ of ordered triples of distinct positions in $[2d]$, there are:

* a finite chain $A$. Each letter $a$ names an upward map $f_a$ whose inputs and outputs are letters earlier than $a$;
* sets $\varnothing\ne X_0\subseteq\dots\subseteq X_n=A$ whose largest letters $b_0<\dots<b_n$ strictly increase;
* a set $K$ of **words**. A word is a sequence in $A^d$ whose first letter is a largest one. Words are ordered lexicographically. Two words are *neighbors* if, when the later one is written before the earlier one, every triple in $F$ finds two equal letters, or finds letters $x,y,z$ (in this order) with $f_x(y)=z$.

They satisfy:

1. *(Greedy.)* For $l<n$: $f_a(x)\in X_{l+1}$ for $a\in X_l$ and $x\in X_l\cap\operatorname{dom}f_a$. A word over $X_l$ is in $K$ exactly when it has no earlier neighbor in $K$ over $X_{l+1}$.
2. *(Inner moves.)* For $0\le i\le n-3$ let $B=[b_i,b_{i+1})$. Some $a\in X_{i+2}$ has $\operatorname{dom}f_a\cap X_{i+2}\neq\varnothing$ and:
   * for $q\in\operatorname{dom}f_a\cap X_{n-1}$ all inputs and outputs of $f_q$ lie in $B$. Let $f_q^+$ be $f_q$ together with the identity on the letters below $b_i$. Applying $f_q^+$ to every letter does not change membership in $K$, for words over $X_{n-1}\cap\operatorname{dom}f_q^+$;
   * *(one request)* if $i+2\le l<n-1$, $q\in\operatorname{dom}f_a\cap X_l$ and $x\in B\cap X_l$, then some $r\in\operatorname{dom}f_a\cap X_{l+1}$ has $f_q\subseteq f_r$ and $x\in\operatorname{dom}f_r$.
3. *(Size.)* $|X_l|\le q_l$, where $q_0=1$ and $q_{l+1}=q_l+(n+1)q_l^2+d\,q_l^d+3$.

Since $f_q^+$ is increasing, it sends words to words. The set $\operatorname{dom}f_a$ is the *family*. Its elements $q$ are the members. The value $f_a(q)$ has no meaning; it is there so that one letter can name a set of letters. Write $I(n)$ for the case $n$, and $I^-$ for I without rule 3.

**Class and kind.** I is $\Pi^0_1$ as written: for all $n,d,F$ a search of bounded size succeeds. It is a combinatorial statement and not a model-fragment construction. The objection that the greedy rule can carry out recursions applies as it does to Partial Swaps.

**Example.** Take $n=4$, $d=2$, $F=\{(2,1,3),(2,1,4)\}$ and $A=\{0,\dots,22\}$, with records 1, 7, 17, 21, 22. The nonempty maps are

| letter | map |
|---|---|
| 8 | 1→3 |
| 9 | 1→4 |
| 10 | 1→3, 2→5 |
| 11 | 1→4, 2→6 |
| 16 | 8→12, 9→13, 10→14, 11→15 |
| 20 | 18→19 |

and $X_0=\{1\}$, $X_1=\{0,1,2,7\}$, $X_2=X_1\cup\{8,9,16,17\}$, $X_3=X_2\cup\{3,4,10,11,12,13,18,20,21\}$. Letter 16 names the family for the block $[1,7)$. Members 8 and 9 disagree about 1. When 2 is requested, 10 extends the first and 11 the second. Letter 20 names a family for $[7,17)$ whose member 18 has the empty map; its requests would come after the last tested stage. The greedy set is $(0,0)$ and all $(x,y)$ with $0<y<x$. With the same chain and maps, but $F=\{(1,2,3)\}$, member 10 sends the kept word $(2,1)$ to the rejected word $(5,3)$. So preservation is a real demand. [check.py](check.py) verifies this.

## 2. Two erasures

**Proposition 1.** If the one-request rule is dropped, or if preservation of $K$ is dropped, the rest of $I^-$ holds for all $n,d,F$ by elementary arguments.

*Proof.* *No requests.* On the natural numbers let $f_2=\{(0,1)\}$ and let all other maps be empty. Let $K$ be the greedy set of all words. Start with $X_0=\{0,1,2\}$. Form $X_{l+1}$ from $X_l$ by adding values $f_a(x)$, the letters of an earlier kept neighbor for each rejected word over $X_l$, and a larger number. Use $a=2$ for all $i$. Its one member 0 has the empty map. Restrict everything to $X_n$.

*No preservation.* Use the ordinals below $\omega^2$, with $b_i=\omega(i+1)$ as the first records. For the block $[b_i,b_{i+1})$ let the letters $b_{i+1}+1$ and $b_{i+1}+2$ both carry the map $x\mapsto x+1$ on the whole block. These maps are infinite for now. Let $b_{i+1}+3$ carry the map that sends the first of these two letters to the second. A map of the whole block extends itself, so the requests are answered. Sample finite stages as before, and restrict. $\square$

## 3. Upward virtual embeddings

Let $e$ be the canonical enumeration of the constructible universe $L$ by ordinals. It maps every uncountable $L$-cardinal $\lambda$ onto $L_\lambda$.

**Definition.** Let $\lambda$ be an $L$-cardinal and $\kappa<\lambda$. An elementary $j:L_\lambda\to L_\lambda$ is **$\kappa$-upward** if $j(\xi)=\xi$ for $\xi<\kappa$ and $j(\xi)>\xi$ for $\kappa\le\xi<\lambda$. Let $\Lambda(\kappa,\lambda)$ say: $\operatorname{Col}(\omega,\lambda)$ forces over $L$ that there is a $\kappa$-upward elementary $j:L_\lambda\to L_\lambda$.

A **chain of length $m$** is a sequence $\kappa_0<\dots<\kappa_m$ with $\Lambda(\kappa_i,\kappa_{i+1})$ for all $i<m$. Let $T_m$ be ZFC with "there is a chain of length $m$", and let $T_{\rm ch}$ be the union of all $T_m$, $m$ standard. $\Lambda$ speaks about $L$ only, so $T_m$ proves that $L$ satisfies $T_m$.

**Lemma 1 (absoluteness).** Let $\rho$ be $\mathrm{Ord}$ or an ordinal such that $L_\rho$ satisfies ZF without Power Set, with Collection. Let $\kappa<\lambda<\rho$, where $L_\rho$ thinks that $\lambda$ is a cardinal. If some outer universe contains a $\kappa$-upward elementary $j:L_\lambda\to L_\lambda$, then $L_\rho$ satisfies $\Lambda(\kappa,\lambda)$.

*Proof.* Let $G$ be $\operatorname{Col}(\omega,\lambda)$-generic over the outer universe. In $L_\rho[G]$ fix an enumeration $x_0,x_1,\dots$ of $L_\lambda$. Let $T$ be the tree of all finite sequences $(y_0,\dots,y_{k-1})$ from $L_\lambda$ such that $L_\lambda\models\varphi(x_0,\dots,x_{k-1})\leftrightarrow\varphi(y_0,\dots,y_{k-1})$ for all $\varphi$, and such that $y_i=x_i$ if $x_i<\kappa$ and $y_i>x_i$ if $x_i$ is an ordinal with $x_i\ge\kappa$. An infinite branch is the same as a $\kappa$-upward elementary map. If $T$ had no branch in $L_\rho[G]$, it would have a rank function there, and then no outer universe would have a branch. But $j$ gives one. So some condition in $G$ forces a branch. The collapse is homogeneous, so every condition does. $\square$

*Remark (where $\Lambda$ can be read off).* Let $\lambda$ be an infinite $L$-cardinal, and let $\rho>\lambda$ be such that $L_\rho$ satisfies ZF without Power Set, with Collection, and contains every constructible subset of $L_\lambda$. Then $\Lambda(\kappa,\lambda)$ is true if and only if $L_\rho$ satisfies it. To see this, let $G$ be $\operatorname{Col}(\omega,\lambda)$-generic over $L$. A map $L_\lambda\to L_\lambda$ in $L[G]$ has a name that is given by a constructible subset of $L_\lambda\times L_\lambda\times\operatorname{Col}(\omega,\lambda)$. Such a name is in $L_\rho$. So $L_\rho[G]$ and $L[G]$ have the same maps $L_\lambda\to L_\lambda$, and they agree on which of them are elementary and $\kappa$-upward. Two cases are used below.

* $\rho$ is a regular cardinal of $L$ above $\lambda$, for example $(\lambda^+)^L$, or $\lambda^+$ computed in $V$.
* If $\mu>\lambda$ is a limit cardinal of $L$, then $L_{(\lambda^+)^L}$ is an element of $L_\mu$. We say that $L_\mu$ *sees* or *recognizes* $\Lambda(\kappa,\lambda)$ if it satisfies "$L_{\lambda^+}$ satisfies $\Lambda(\kappa,\lambda)$". This is so exactly when $\Lambda(\kappa,\lambda)$ is true.

**Lemma 2.** If $\Lambda(\kappa,\lambda)$ holds, then $\kappa$ is inaccessible in $L$ and $\lambda$ is a limit cardinal of $L$.

*Proof.* Work in $L$ and let $j$ be generic and $\kappa$-upward. If $\lambda\le\omega$, then every element of $L_\lambda$ is definable in $L_\lambda$, so $j$ is the identity and does not move $\kappa$. So $\lambda>\omega$. Then $j$ fixes $\omega$ and all finite ordinals, so $\kappa>\omega$. First, $\kappa$ is regular, and so a cardinal. Otherwise let $q:\mu\to\kappa$ be cofinal with $\mu<\kappa$. Since $q$ is a subset of $L_{\kappa+\omega}$ and $\lambda>\kappa$ is a cardinal, $q\in L_{|\kappa|^+}\subseteq L_\lambda$. Now $j(q)$ is cofinal from $\mu$ to $j(\kappa)$ but has the same values as $q$. This is a contradiction. If $\kappa=\mu^+$, then $L_\lambda$ sees this, so $j(\kappa)=\mu^+=\kappa$, a contradiction. By GCH $\kappa$ is inaccessible. If $\lambda=\mu^+$, then $\mu\ge\kappa$ and $\mu$ is the largest cardinal of $L_\lambda$. So $j(\mu)=\mu$, which contradicts upwardness. $\square$

**Lemma 3 (chains of length 1).** (a) If $\kappa$ is virtually rank-into-rank, then $\Lambda(\kappa,\lambda)$ holds for some $\lambda$. (b) If $V=L$ and $\Lambda(\kappa,\lambda)$ holds, then $\kappa$ is virtually rank-into-rank. So $T_1$ and ZFC with one virtually rank-into-rank cardinal are equiconsistent.

*Proof.* (a) Let $\pi:H_\theta\to H_\theta$ be generic elementary with critical point $\kappa$, where $\theta>\kappa$ is a cardinal. The published definition does not ask that $\theta$ be regular. Let $j=\pi\restriction L_\theta$, which is elementary from $L_\theta$ to $L_\theta$. Put $\kappa_0=\kappa$, $\kappa_{k+1}=j(\kappa_k)$, and $\lambda=\sup_k\kappa_k\le\theta$. As $j$ is the identity on $L_\kappa$, we get $L_{\kappa_0}\prec L_{\kappa_1}$. Applying $j$ repeatedly gives $L_{\kappa_k}\prec L_{\kappa_{k+1}}$. So each $L_{\kappa_k}\prec L_\lambda$. For $x\in L_{\kappa_k}$ we have $L_{\kappa_k}\models\varphi(x)$ iff $L_{\kappa_{k+1}}\models\varphi(j(x))$. Hence $j\restriction L_\lambda$ is elementary from $L_\lambda$ to $L_\lambda$. For $\kappa_k\le\xi<\kappa_{k+1}$ we have $j(\xi)\ge\kappa_{k+1}>\xi$. $\kappa_0=\kappa$ is a cardinal by definition. The other $\kappa_k$ are its images under iterates of $j:L_\theta\to L_\theta$, so they are below $\theta$ and are cardinals in $L_\theta$. As $\theta$ is a cardinal, they are cardinals in $L$, and so is $\lambda$. By Lemma 1, $\Lambda(\kappa,\lambda)$ holds. (b) In $L$, $L_\lambda=H_\lambda$ for an uncountable cardinal $\lambda$. Here $\lambda$ may be singular, which the definition allows. $\square$

## 4. Upper bound

**Theorem 1.** For each $n\ge3$, $T_{n-2}$ proves $I(n)$.

*Proof.* An instance is a bounded search, so it may be proved in $L$. Assume $V=L$ and let $\kappa_0<\dots<\kappa_{n-2}$ be a chain. By Lemma 2 all $\kappa_i$ are limit cardinals. Put $b_i=\kappa_i$ for $i\le n-2$, $b_{n-1}=b_{n-2}^+$ and $b_n=b_{n-1}+1$.

**Labels.** The alphabet is the class of ordinals. Write a letter as $3\xi+\varepsilon$ with $\varepsilon\in\{0,1,2\}$.

* If $\varepsilon\in\{1,2\}$ and $e(\xi)=(\mathcal C,p,\gamma)$, where $\gamma$ is an ordinal, $\mathcal C$ is a set of (finite) upward maps on ordinals, $p\in\mathcal C$ and all letters of $p$ are below $3\xi$: the letter carries $p$.
* If $\varepsilon=0$ and $e(\xi)=(\mathcal C,\gamma,\gamma')$: the letter carries all pairs $3\zeta+1\mapsto3\zeta+2$ with $3\zeta+2<3\xi$, $e(\zeta)=(\mathcal C,p,\gamma)$ and $p\in\mathcal C$. This map is increasing and upward. It may be infinite for now.
* All other letters carry the empty map.

Let $\mathcal C$ be a nonempty set of upward maps with letters below an uncountable cardinal $\mu$, and $\mathcal C\in L_{\mu^+}$. Put $\gamma=\mu$. The index of $(\mathcal C,p,\gamma)$ is at least $\gamma$, so its letters $3\xi+1$, $3\xi+2$ carry $p$. There are at most $\mu$ of these indices, all below $\mu^+$. Choose $\gamma'<\mu^+$ above all of them. Then the letter $a$ for $(\mathcal C,\gamma,\gamma')$ is below $\mu^+$, and $\operatorname{dom}f_a$ has exactly one letter for each member of $\mathcal C$, and this letter carries that member. Call $a$ a *name* of $\mathcal C$.

**Greedy set and locality.** Words over the ordinals are well-ordered, and each has only a set of predecessors. Let $K$ be the set of words without an earlier neighbor in $K$. The maps $f_a$ and $K$ on words with first letter $u$ are defined by recursions that use only letters up to $u$. So they have one uniform $\Delta_1$ definition that is correct in $L_\lambda$ for every uncountable cardinal $\lambda$. Hence every elementary $j:L_\lambda\to L_\lambda$ in an outer universe satisfies $w\in K\iff j(w)\in K$ for words $w$ over $\lambda$.

**Families.** Let $i\le n-3$, $\kappa=b_i$ and $\lambda=b_{i+1}$. Fix a $\operatorname{Col}(\omega,\lambda)$-name $\dot\jmath$ for a $\kappa$-upward elementary map $L_\lambda\to L_\lambda$. Let $\mathcal C_i$ be the set of finite $p$ such that some one condition forces $p$ to be part of the graph of $\dot\jmath$ on the ordinals in $[\kappa,\lambda)$.

* Each $p\in\mathcal C_i$ is an upward map with inputs and outputs in $[\kappa,\lambda)$. The empty map is in $\mathcal C_i$.
* *One request.* Given $p$ and $x\in[\kappa,\lambda)$, strengthen the condition for $p$ until it decides $\dot\jmath(x)$.
* *Preservation.* Let $q$ carry $p\in\mathcal C_i$ and let $w$ be a word over $\kappa\cup\operatorname{dom}p$. In an extension with $p\subseteq\dot\jmath$ the word $f_q^+(w)$ is $\dot\jmath(w)$. So $w\in K\iff f_q^+(w)\in K$.

$\mathcal C_i$ is a subset of $L_\lambda$, so it is in $L_{\lambda^+}$ and has a name $a_i<\lambda^+\le b_{i+2}$.

**Stages.** Let $X_0=\{b_0\}$. For $l<n$ let $X_{l+1}$ consist of

* $X_l$ and the values $f_a(x)$ for $a,x\in X_l$, where defined;
* the letters of one earlier kept neighbor for each word over $X_l$ that is not in $K$;
* if $1\le l\le n-2$: the letter $a_{l-1}$ and the letter in $\operatorname{dom}f_{a_{l-1}}$ that carries the empty map;
* if $l<n-1$: for all $i\le l-2$, $q\in X_l\cap\operatorname{dom}f_{a_i}$ and $x\in X_l\cap[b_i,b_{i+1})$, a letter $r\in\operatorname{dom}f_{a_i}$ with $f_q\subseteq f_r$ and $x\in\operatorname{dom}f_r$;
* the record $b_{l+1}$.

All letters except $b_{l+1}$ are below $b_{l+1}$: values $f_a(x)$ are below $a$, an earlier neighbor has no letter above those of the given word, $a_{l-1}<b_{l+1}$, and members lie below the name. So $\max X_{l+1}=b_{l+1}$. The five items add at most $q_l^2$, $d\,q_l^d$, $2$, $n\,q_l^2$ and $1$ letters, which gives rule 3.

**Restriction.** Let $A=X_n$. Keep only the pairs with both letters in $A$ and the words of $K$ over $A$. If $a,x\in X_{n-1}$ and $x\in\operatorname{dom}f_a$, then $f_a(x)\in A$. So for such $a,x$ nothing changes. Whether two words over $A$ are neighbors depends only on pairs inside $A$. Rule 1: a rejected word over $X_l$ has its witness over $X_{l+1}$, and a kept word has no earlier kept neighbor at all. Rule 2: $a_i$ and its first member are in $X_{i+2}\subseteq X_{n-1}$. The tested $q$ and the tested words are over $X_{n-1}$, and the images are in $A$. An answer $r$ to a request at stage $l$ lies in $X_{l+1}\subseteq X_{n-1}$, so $r$ stays in $\operatorname{dom}f_{a_i}$ and $x$ stays in $\operatorname{dom}f_r$. Restriction keeps $f_q\subseteq f_r$. $\square$

## 5. Lower bound

**Theorem 2.** ZFC proves: $I^-$ implies $\operatorname{Con}(T_m)$ for every $m$.

The plan is that of OR, section 6. The coding is the same. The set theory has to be redone, because no map now sends a block past its end. In this section the limit order is called $O$.

### 5.1 The limit order

Fix $d,F$. Take witnesses for $n=3,4,\dots$, a nonprincipal ultraproduct, and let $O$ be the union of its stages of standard index. The records $b_0<b_1<\cdots$ are cofinal in $O$. If $a,x\in O$ and $x\in\operatorname{dom}f_a$, then $f_a(x)\in O$. A word over $O$ is in $K$ iff it has no earlier neighbor in $K$ over $O$, because a witness for a rejected word appears one standard stage later. For each standard $i$ there is $a\in O$, $a\le b_{i+2}$, with a nonempty family $\operatorname{dom}f_a\cap O$, such that each member $q$ gives a map $f_q^+$ with these properties:

* it is strictly increasing, is the identity below $b_i$, and satisfies $x<f_q^+(x)<b_{i+1}$ for its inputs $x\in[b_i,b_{i+1})$;
* it preserves membership in $K$ in both directions, for words over its domain in $O$;
* for every $x\in[b_i,b_{i+1})\cap O$ some member $r$ has $f_q\subseteq f_r$ and $x\in\operatorname{dom}f_r$.

Call these maps the *$i$-maps*. By repeated requests an $i$-map can be extended to cover any finitely many letters of its block.

### 5.2 Coding

Write $D(x,y,z)$ for "two of the letters agree, or $f_x(y)=z$". The coding of OR, section 6.2, applies with this $D$. It uses only the following about $D$, and I went through it with this question.

* *Equality.* $U(x,y,z)=D(x,y,z)\wedge D(y,x,z)$ holds iff two of the letters agree. If they are distinct, the first atom gives $y<x$ and the second gives $x<y$. The gadget for disjunctions is written with $U$ only.
* *$D$-atoms in disjunctions.* "$D(x,y,z)$ or the link" becomes $D(x,y,z')$ together with "$z'=z$ or the link". If the link holds, $z'=y$ works, since $D(x,y,y)$ is true.
* *Locality.* Words have their first letter largest, and the order is lexicographic, as in OR.

So for a finite list of formulas in $<$, $D$ and relations defined by local recursion, one graph $F$ codes all of them at bounded level. As in OR, $\varphi^{\le u}$ means that the quantifiers of $\varphi$ are restricted to letters $\le u$. Discard the finitely many records not above the tags. Then for every $i$-map $f$ and every formula $\varphi$ of the list
$$\varphi^{\le u}(\vec x)\iff\varphi^{\le f(u)}(f(\vec x))\qquad(\vec x\le u,\ \ u,\vec x\in\operatorname{dom}f).\tag{1}$$
The word that codes $\varphi^{\le u}(\vec x)$ consists of $u$, $\vec x$ and tags. The tags are below $b_i$, so they are fixed.

### 5.3 Pairs and sets

Define the pairing relation $Q$, the codes $p(x,y)$, the letters $o(r)=p(r,0)$, the active letters $U_0$ and the membership $E$ exactly as in OR, section 6.3. Facts 1, 3, 4 and 5 there are proved without using maps, except through fact 2. The facts that use maps are 2 and 6. Here are proofs for $i$-maps.

*Fact 2: pairs below $b_i$ have codes below $b_i$.* As in OR, a least exception $w=(x,y)$ leads to $Q(x,y,b_i)$. Take an $i$-map $f$ that covers $b_i$. Then $f(b_i)>b_i$, and by (1) $Q(x,y,f(b_i))$ holds. So $w$ has two codes, against fact 1.

*Fact 6: if $y$ is active and all its members are below some $v<b_i$, then $y<b_i$.* Suppose $y\ge b_i$. The records are cofinal, so $y\in[b_k,b_{k+1})$ for some $k\ge i$. Take a $k$-map $f$ that covers $y$. Then $f(y)>y$. By (1), $f(y)$ is active, and all its members are below $f(v)=v$. For $x<v$ we have $f(x)=x$, so $x\mathrel Ey\iff x\mathrel Ef(y)$. So $y$ and $f(y)$ are distinct active letters with the same members. But distinct active letters have distinct members. $\square$

*This is where "every covered letter goes up" is used.* A map that may fix $y$ gives nothing here (section 8).

**One structure.** As in OR, collect the following axioms, with constants $\beta_0<\beta_1<\cdots$: $<$ is a linear order; $D(x,y,z)$ holds if two letters agree; $f_x$, given by $D$, is a strictly increasing partial function with $y<f_x(y)<x$; least letters for bounded formulas; the clause for $Q$ and facts 1 to 4; extensionality for active letters, members are active and earlier; the rows of reserved letters; facts 5 and 6 for the $\beta_i$; and for each finite list $\Phi$ of bounded formulas and each $i$ a letter $a<\beta_{i+3}$ with a nonempty family whose maps have the first and third property of 5.1, with $\beta$ for $b$, and satisfy (1) for $\Phi$. Every finite part holds in some $O$ with $\beta_i=b_{h+i}$. By compactness one structure satisfies all. Keep only the letters that lie below at least one $\beta_k$. Each axiom has its inner quantifiers bounded by its variables or by some $\beta_k$, so it stays true. Call the result $O$ again. Its maps for $i$ and $\Phi$ are again called $i$-maps.

**Correction by Codex (GPT-6), 2027-01-01, draft.** As in the corrected §6.3 of One request at a time, $\Phi$ uses only $<,D,Q,U_0,E$. Records occurring as data move with the arguments. With fixed constants, $x=\beta_i$ would contradict strict movement at $\beta_i$. The repair to recursive calls in §5.2 via OR §6.2 works. See the [Codex report](../../../reviews/2027-01-01-codex-local-words.md). Theorems 2–5 and the weak-form equivalence remain draft.

### 5.4 Models of ZFC

Let $N_i$ be the set of active letters below $\beta_i$ with the relation $E$.

**Claim.** For $i\ge1$, $N_i$ satisfies ZFC, with Separation and Replacement also for formulas that use $<,D,Q$. For $1\le i<k$, $N_i$ is $V_{o(\beta_i)}$ in the sense of $N_k$.

Extensionality, Foundation, Pairing, Union, Choice and Separation are as in OR, section 6.4: they use facts 5 and 6 and least letters. The ordinals are the letters $o(s)$ with $s<\beta_i$, as there. The rest uses $i$-maps.

* *$\beta_i$ is not the least letter and has no predecessor, for $i\ge0$.* If $\beta_i=s+1$, an $i$-map that covers $\beta_i$ fixes $s$, and (1) gives $f(\beta_i)=s+1$. In the same way, if $\beta_0$ were the least letter, $f(\beta_0)$ would be the least letter.
* *Infinity.* $o(\beta_{i-1})$ contains $o(0)$ and is closed under $o(s)\mapsto o(s+1)$.
* *Replacement.* Let $\varphi^{<\beta_i}(w,z,\vec p)$ define a function on the members $w$ of $x\in N_i$ whose values are unbounded in $\beta_i$. Let $f$ be an $i$-map that covers $\beta_i$. By (1) the same formula at level $f(\beta_i)$ defines a function on the members of $x$ with values unbounded in $f(\beta_i)$. So some $w$ has there a value $z\ge\beta_i$. At level $\beta_i$ it has a value $z_0<\beta_i$, and by (1) $z_0$ is also its value at level $f(\beta_i)$. This contradicts uniqueness. So the values are bounded, and fact 5 and fact 6 code the range.
* *Power Set.* All active $y\subseteq x$ are below $\beta_i$ by fact 6. If they were unbounded in $\beta_i$, then by (1) the active subsets of $x$ below $f(\beta_i)$ would be unbounded in $f(\beta_i)>\beta_i$. So one of them would be at or above $\beta_i$, against fact 6. Hence they are bounded and form a set.

The last sentence of the claim holds because $N_i$ is transitive in $N_k$, contains every subset in $N_k$ of each of its members (fact 6), satisfies ZFC, and has the ordinals below $o(\beta_i)$.

### 5.5 The family as a forcing

Let $m\ge1$, $1\le i\le m$, and $N=N_{m+4}$. Put $\kappa=o(\beta_i)$ and $\lambda=o(\beta_{i+1})$.

*$\lambda$ is inaccessible in $N$.* $N_{i+1}=V_\lambda^N$ satisfies ZFC, so $\lambda$ is a strong limit above $\omega$. Suppose that $y\in N$ is a cofinal function from some $\alpha<\lambda$ to $\lambda$. It is a subset of $V_\lambda^N$, so $y<\beta_{i+2}$. Put $c=\beta_{i+1}$ and take an $(i+1)$-map $f$ that covers $c$, and also $y$ if $y\ge c$. Apply (1) at level $\max(c,y)$. It says that $f(y)$ is a function on $\alpha$ that is cofinal in $o(f(c))$. But for $\xi<\alpha$ the value $y(\xi)$ is given by a letter below $c$. So it is fixed, and $f(y)(\xi)=y(\xi)<\lambda=o(c)<o(f(c))$. This is a contradiction. So $\lambda$ is regular. In particular $L_\lambda$, in the sense of $N$, satisfies ZFC in $N$.

**Bounded formula by Codex (GPT-6), 2027-01-01, draft.** The ordinal $o(c)$ itself may exceed the bound $\max(c,y)$. Use $c$ as a variable. Include the assertion that for every $t<c$ there is $z<c$ with $Q(t,0,z)$. Describe $y$ as a function on $\alpha$ whose values are such $z$, with an output $o(t)$ for some $s\le t<c$ for every $s<c$. Membership in the graph uses only its pairs and their constituents, all below $y$. These tests and the individual value tests fit under the stated bound. At the image take $s=c<f(c)$. The transferred cofinality assertion then demands an output at least $o(c)$, whereas every original input and output is fixed.

**Claim.** $N$ satisfies $\Lambda(\kappa,\lambda)$.

*The formulas.* Let $\chi$ be a finite part of ZFC that suffices to define $e$, $L_\eta$ and satisfaction in sets, and to prove that they are absolute for transitive sets that satisfy $\chi$. For a letter $u$ let $N_{<u}$ be the set of active letters below $u$. Let $G(u)$ say: $o(t)<u$ for all $t<u$, and $N_{<u}$ satisfies $\chi$. By reflection in $N_{i+1}$, for the increasing continuous sequence of the sets $N_{<u}$, there are letters $u<\beta_{i+1}$ with $G(u)$ above any given letter of the block. Let $\Phi$ contain $G$ and, for each of the following relations $R$ between ordinals, the formula "$G(u)$ and $N_{<u}\models R$". The ordinals are entered as letters $t$, which stand for $o(t)$.

* $x\in y$; $e(x)=e(y)$; $e(x)=\xi$; $e(x)=L_\eta$;
* $e(s)$ is a finite sequence of length $k$ of elements of $L_\eta$, and its $l$-th entry is $e(x)$;
* $L_\eta$ satisfies the formula with code $\psi$ at the sequence $e(s)$.

*Every $i$-map for $\Phi$ preserves these relations in their true meaning.* Let $q$ be a member, with the arguments in its domain. Extend it by one request to a member $r$ that covers a letter $u$ of the block, above all the arguments, with $G(u)$. By (1), $G(f_r(u))$ holds. Both $N_{<u}$ and $N_{<f_r(u)}$ are transitive sets of $N$ that satisfy $\chi$, so $R$ has its true meaning in both. Again by (1), $R$ holds at the arguments iff it holds at their images under $f_r$, which are their images under $f_q$.

*The forcing.* Let $a<\beta_{i+3}$ name the family for $i$ and $\Phi$. For a member $b$ let $g_b$ be the map $o(x)\mapsto o(f_b^+(x))$ on ordinals below $\lambda$. All members are below $a$. By Separation and Replacement in $N$ for formulas with $<,D,Q$, the collection $\mathcal P$ of all $g_b$ is a set of $N$. Each $g_b$ is increasing, is the identity below $\kappa$, and has $\xi<g_b(\xi)<\lambda$ for its inputs $\xi\ge\kappa$. In $N$, force with $\mathcal P$, larger maps being stronger. By the one-request property the members that cover a given $\xi<\lambda$ are dense. So the generic filter gives a total increasing $g:\lambda\to\lambda$ with $g(\xi)=\xi$ for $\xi<\kappa$ and $g(\xi)>\xi$ for $\kappa\le\xi<\lambda$. Any finitely many inputs are covered by one member of the filter, so $g$ preserves all the relations above.

**Detail by Codex (GPT-6), 2027-01-01, draft.** As in the [detail in OR §6.5](../../supercompact/one-request-deletion/README.md#65-the-family-as-a-forcing), represent any letter $t$ by $o(t)$, even if $t$ is inactive. Use facts 5 and 6 to separate the individual graphs from $\lambda\times\lambda$, then the collection from its power set. The same interpretation allows the filtration by letter bounds in the reflection argument. At a bound $u$ the set of active letters below it is coded by fact 5 and bounded by fact 6. The filtration is continuous at limit indices and exhausts the model. Closure under $t\mapsto o(t)$ can be included in the reflection requirements.

*The embedding.* Put $h(e(\xi))=e(g(\xi))$ for $\xi<\lambda$. This is a well-defined map $L_\lambda\to L_\lambda$ that agrees with $g$ on ordinals. Lengths, places and codes of formulas are natural numbers, so they are below $\kappa$ and fixed. Hence, for every $\eta<\lambda$, $h\restriction L_\eta$ is elementary from $L_\eta$ to $L_{g(\eta)}$, and $h(L_\eta)=L_{g(\eta)}$.

*$h$ is elementary from $L_\lambda$ to $L_\lambda$.* We show by induction on $k$ that $h$ preserves $\Sigma_k$ formulas in both directions. For $k=0$ this follows from the last sentence. Suppose it holds for $k$, and let $\psi$ be $\Pi_k$. If $L_\lambda\models\exists x\,\psi(x,c)$, then clearly $L_\lambda\models\exists x\,\psi(x,h(c))$. Conversely let $L_\lambda\models\psi(x,h(c))$. Choose $\eta\ge\kappa$ with $x\in L_\eta$. As $g(\eta)>\eta$, we get $x\in L_{g(\eta)}=h(v)$ with $v=L_\eta$. By Collection in $L_\lambda$, "$\forall x\in v\ \neg\psi(x,c)$" is equivalent in $L_\lambda$ to a $\Sigma_k$ formula $\sigma(v,c)$. If $\sigma(v,c)$ were true, $\sigma(h(v),h(c))$ would be true, and $\neg\psi(x,h(c))$ would follow. So some $x'\in v$ has $\psi(x',c)$.

So in a forcing extension of $N$ there is a $\kappa$-upward elementary map $L_\lambda\to L_\lambda$. By Lemma 1 in $N$, $\Lambda(\kappa,\lambda)$ holds in $N$. This proves the claim.

Now $o(\beta_1)<\dots<o(\beta_{m+1})$ is a chain of length $m$ in $N$, and $N$ satisfies ZFC. So $T_m$ is consistent. The argument is uniform in $m$. $\square$

**Theorem 3.** ZFC proves that I, $I^-$ and $\operatorname{Con}(T_{\rm ch})$ are equivalent.

*Proof.* I implies $I^-$. By Theorem 2, $I^-$ gives the consistency of each $T_m$. A proof from $T_{\rm ch}$ uses only one $T_m$, since a longer chain contains shorter ones. So $T_{\rm ch}$ is consistent. Conversely suppose that I fails at $(n,d,F)$. This is the outcome of a bounded search, so it is provable in arithmetic. By Theorem 1, $T_{n-2}$ proves $I(n)$. So $T_{\rm ch}$ is inconsistent. $\square$

## 6. Comparison with the neighbours below

**Theorem 4.**

1. $T_{m+1}$ proves $\operatorname{Con}(T_m)$, for each $m\ge0$ (with $T_0=\mathrm{ZFC}$). So if $T_m$ is consistent, it does not prove I.
2. I implies the consistency of ZFC with one virtually rank-into-rank cardinal, and that theory, if consistent, does not prove I.
3. ZFC with one virtually rank-into-rank cardinal proves the consistency of ZFC with a proper class of virtually Woodin cardinals. Hence it proves Partial Swaps, and $\operatorname{Con}(\mathrm{ZFC}+\text{Partial Swaps})$. So over ZFC, I implies Partial Swaps, and ZFC + Partial Swaps, if consistent, does not prove I.

*Proof.* 1. For $m=0$ use $L_{\kappa_0}$ and Lemma 2. Let $m\ge1$, work in $L$, and let $\kappa_0<\dots<\kappa_{m+1}$ be a chain. Let $j:L_{\kappa_{m+1}}\to L_{\kappa_{m+1}}$ be generic and $\kappa_m$-upward. $L_{\kappa_{m+1}}$ sees that $\Lambda(\kappa_{m-1},\kappa_m)$ holds (remark after Lemma 1, and Lemma 2). So it satisfies "there is $\lambda<j(\kappa_m)$ with $\Lambda(\kappa_{m-1},\lambda)$". As $j$ fixes $\kappa_{m-1}$, there is $\lambda<\kappa_m$ with $\Lambda(\kappa_{m-1},\lambda)$. So $L_{\kappa_m}$, a model of ZFC, contains the chain $\kappa_0<\dots<\kappa_{m-1}<\lambda$ and recognizes it. If $T_m$ proved I, it would prove $\operatorname{Con}(T_m)$ by Theorem 3.

2. By Theorem 3 and Lemma 3, I implies the consistency. Call the theory $S_1$. If $S_1$ proved I, then $S_1$ would prove $\operatorname{Con}(T_1)$, hence by Lemma 3(b) $\operatorname{Con}(S_1)$.

3. By Lemma 3 and Lemma 2 we may assume $V=L$ and $\Lambda(\kappa,\lambda)$. Let $j$ be generic and $\kappa$-upward, $\kappa_1=j(\kappa)$ and $\kappa_2=j(\kappa_1)$. Both are below $\lambda$. Let $A\subseteq L_\kappa$. Then $A\in L_\lambda$. Put $A_1=j(A)$ and $A_2=j(A_1)$. Since $A_1\cap L_\kappa=A$, we get $A_2\cap L_{\kappa_1}=A_1$. Let $\theta\in(\kappa,\kappa_1)$ be regular. The restriction of $j$ to $L_\theta=H_\theta$ is elementary from $(L_\theta,A_2\cap L_\theta)$ to $(L_{j(\theta)},A_2\cap L_{j(\theta)})$, because $j(A_2\cap L_\theta)=j(A_1\cap L_\theta)=A_2\cap L_{j(\theta)}$. Its critical point is $\kappa$, it sends $\kappa$ above $\theta$, and $j(\theta)<\kappa_2$. Put $\mu=j(\theta)$, which is regular in $L$. Such a map is already added by $\operatorname{Col}(\omega,\theta)$: let $G$ be generic for it, enumerate $L_\theta$ in $L_{\mu^+}[G]$, and take the tree of finite attempts with values in $L_\mu$. As in Lemma 1 this tree has a branch in $L_{\mu^+}[G]$, and every condition forces one. As in the remark after Lemma 1, names for such maps are in $L_{\mu^+}$, so the question whether $\operatorname{Col}(\omega,\theta)$ adds such a map has its true answer in $L_{\mu^+}$. This set is an element of $L_\lambda$, because $\mu<\lambda$ and $\lambda$ is a limit cardinal. So $L_\lambda$ satisfies the following, where the question about the forcing is asked in $L_{\mu^+}$:

   > there is $\kappa'<\kappa_1$ such that for every regular $\theta\in(\kappa',\kappa_1)$ there is a regular $\mu<\kappa_2$ such that $\operatorname{Col}(\omega,\theta)$ adds an elementary $(H_\theta,A_2\cap H_\theta)\to(H_\mu,A_2\cap H_\mu)$ with critical point $\kappa'$ that sends $\kappa'$ above $\theta$.

   Pull this back along $j$. We get some $\kappa'<\kappa$ that works for all regular $\theta\in(\kappa',\kappa)$ with $A_1$, $\mu<\kappa_1$. Fix $\theta$. The statement "there is such a $\mu<\kappa_1$ for $\kappa'$, $\theta$ and $A_1$" is the image under $j$ of "there is such a $\mu<\kappa$ for $\kappa'$, $\theta$ and $A$". So the latter is true. This is the condition of Dimopoulos, Gitman and Nielsen, Theorem 4.5(iii), for $A$. Hence $\kappa$ is virtually Woodin. This fact about $\kappa$ can be seen in $L_{\kappa_1}$. For $\alpha<\kappa$, $L_{\kappa_1}$ satisfies "there is a virtually Woodin cardinal above $\alpha$", and $L_\kappa\prec L_{\kappa_1}$. So $L_\kappa$ is a model of ZFC with a proper class of virtually Woodin cardinals. By virtual.md, section 6, Partial Swaps is equivalent over ZFC to the consistency of ZFC with $m$ virtually Woodin cardinals for each standard $m$. So Partial Swaps is true. It is arithmetical, so it is true in $L_\kappa$. Call it P. We have shown $S_1\vdash\operatorname{Con}(\mathrm{ZFC}+P)$ and $S_1\vdash P$. By part 2, I gives $\operatorname{Con}(S_1)$. A false $\Pi^0_1$ sentence is refutable, so I implies P, and I implies $\operatorname{Con}(\mathrm{ZFC}+P)$. By the second incompleteness theorem ZFC + P, if consistent, does not prove I. $\square$

By OR, Proposition C, Partial Swaps implies R over ZFC. So I implies R too.

## 7. Comparison with ω-Erdős cardinals

**Proposition 2.** If $\Lambda(\kappa,\delta)$ holds and $\delta$ is inaccessible in $L$, then there is a closed unbounded set $E\subseteq\delta$ with $\Lambda(\kappa,\alpha)$ for all $\alpha\in E$.

*Proof.* Work in $L$. Let $\dot\jmath$ name a $\kappa$-upward elementary $L_\delta\to L_\delta$. Let $\mathcal P$ be the set of finite $p$ that some condition forces to be part of $\dot\jmath$. For $p\in\mathcal P$ and $x\in L_\delta$ choose $r(p,x)\in\mathcal P$ with $p\subseteq r(p,x)$ and $x\in\operatorname{dom}r(p,x)$. Let $E$ be the set of cardinals $\alpha\in(\kappa,\delta)$ such that $L_\alpha\prec L_\delta$ and $r(p,x)\in L_\alpha$ for $p\in\mathcal P\cap L_\alpha$ and $x\in L_\alpha$. Since $\delta$ is inaccessible, $E$ is closed and unbounded. Let $\alpha\in E$ and force with $\mathcal P\cap L_\alpha$, larger being stronger. The generic union is a total map $j':L_\alpha\to L_\alpha$. Each finite part of it is part of some generic $\kappa$-upward elementary map $L_\delta\to L_\delta$. So $L_\delta\models\varphi(x)\leftrightarrow\varphi(j'(x))$, and as $L_\alpha\prec L_\delta$, $j'$ is elementary from $L_\alpha$ to $L_\alpha$ and $\kappa$-upward. Use Lemma 1. $\square$

**Theorem 5.** Let $\delta$ be an ω-Erdős cardinal. Then there is an infinite sequence $\kappa_0<\kappa_1<\cdots<\delta$ with $\Lambda(\kappa_i,\kappa_{i+1})$ for all $i$. So ZFC with one ω-Erdős cardinal proves $\operatorname{Con}(T_{\rm ch})$, I, and $\operatorname{Con}(\mathrm{ZFC}+I)$.

*Proof.* *Step 1: the set $W=\{\kappa<\delta:\Lambda(\kappa,\delta)\}$ meets every closed unbounded $Z\subseteq\delta$.* Let $\mathfrak M=(H_{\delta^+},\in,<^*,\delta,Z)$, where $<^*$ is a well-order. Write $\operatorname{Hull}(X)$ for the elementary submodel of elements definable in $\mathfrak M$ from parameters in $X$. Let $C$ be the set of limit ordinals $\alpha\in Z$, closed under a fixed coding of finite sequences, with $\operatorname{Hull}(\alpha)\cap\delta=\alpha$. As $\delta$ is regular and uncountable, $C$ is closed and unbounded.

Color a finite set $\{\alpha_1<\dots<\alpha_{2k}\}\subseteq C$ as follows. If there are a formula $\varphi$ and a sequence $\vec\xi$ of ordinals below $\alpha_1$ such that $\varphi(\vec\xi,\alpha_1,\dots,\alpha_k)$ and $\varphi(\vec\xi,\alpha_{k+1},\dots,\alpha_{2k})$ have different truth values in $\mathfrak M$, take the least code below $\alpha_1$ of such a pair as the color, chosen nonzero. Otherwise, and for sets of odd size, the color is 0. This is regressive. Let $I=\{i_0<i_1<\cdots\}\subseteq C$ have order type $\omega$ such that the color depends only on the size. The color for size $2k$ is 0. Otherwise one pair $(\varphi,\vec\xi)$ would give three pairwise different truth values on three successive $k$-sets. By comparing with a later $k$-set we get: for any two $k$-sets $B,B'$ from $I$ and $\vec\xi$ below both, $\mathfrak M\models\varphi(\vec\xi,B)\leftrightarrow\varphi(\vec\xi,B')$.

Put $H=\operatorname{Hull}(i_0\cup I)$. For $\vec\xi<i_0$ send the value of a definable function $t$ at $(\vec\xi,i_0,\dots,i_k)$ to its value at $(\vec\xi,i_1,\dots,i_{k+1})$. By the last sentence this is a well-defined elementary map $j:H\to H$. It fixes $\delta$ and all ordinals below $i_0$. Let $x\in H\cap\delta$ with $x\ge i_0$. Then $x$ is in some $\operatorname{Hull}(i_{k+1})\cap\delta=i_{k+1}$. So $i_k\le x<i_{k+1}$ for some $k$, and $j(x)\ge j(i_k)=i_{k+1}>x$.

Let $\bar H$ be the transitive collapse of $H$ and $\bar\delta$ the image of $\delta$. The collapse fixes all ordinals up to $i_0$. So $j$ induces an $i_0$-upward elementary map $L_{\bar\delta}\to L_{\bar\delta}$. The constructible part of $\bar H$ is $L_\rho$ with $\rho=\bar H\cap\mathrm{Ord}$. It satisfies ZF without Power Set, with Collection, and it thinks that $\bar\delta$ is a cardinal. By Lemma 1, $L_\rho$ satisfies $\Lambda(i_0,\bar\delta)$. By elementarity $L_{\delta^+}$ satisfies $\Lambda(i_0,\delta)$, so this is true, by the remark after Lemma 1. And $i_0\in Z$.

*Step 2.* Choose $\kappa_0\in W$. Given $\kappa_0<\dots<\kappa_k$ in $W$, Proposition 2 gives a closed unbounded $E_k\subseteq\delta$ with $\Lambda(\kappa_k,\alpha)$ for all $\alpha\in E_k$. By Step 1 choose $\kappa_{k+1}\in W\cap E_k$ above $\kappa_k$.

*Conclusion.* $L_\delta$ is a model of ZFC that contains chains of every finite length and recognizes them. So $T_{\rm ch}$ is consistent, and I holds by Theorem 3. I is arithmetical, so it is true in $L_\delta$. $\square$

By the second incompleteness theorem, ZFC + I does not prove the existence of an ω-Erdős cardinal, if ZFC + I is consistent.

## 8. Judged by the search rules

**Where the strength comes from.** Erase the requests or the preservation, and the rest is elementary (Proposition 1). What is left is exactly a named family of finite parts of a generic self-map.

**Why chains, and not single cardinals.** The lower bound must show that no new subset of a set $x<b_i$ appears above $b_i$ (fact 6). A new subset $y$ can appear in any later block. The proof refutes it by a map of that later block, which moves $y$ and fixes $x$. So the blocks must cover the whole order, which makes the end of one block the start of the next. Two weaker forms were tried on paper.

* *Blocks with gaps:* the maps act on $[b_i,t_i]$ with $t_i<b_{i+1}$. Then nothing moves a subset of $x$ that appears in the gap, and fact 6 has no proof. What should be left is a generic self-map of some $L_\alpha$, where $\alpha$ might be countable in the surrounding model. I expect that to be strictly weaker. This is not proved.
* *Fixed letters allowed:* $f_q(x)\ge x$, with only $b_i$ sure to move. Then $y$ may be fixed, and the proof stops at the same place.

| criterion | verdict |
|---|---|
| short, few natural rules | Middling. As long as R. One family for each block, where R has one for each pair of records. Upward maps replace matchings, so "the first letter sends the second to the third" replaces "swaps". |
| interesting without set theory | Partly: can a block be pushed up inside itself, one letter at a time, without changing a greedy set? |
| finite, quantifiers | $\Pi^0_1$, bounded search. |
| not a model in disguise | Same objection as for Partial Swaps: the greedy rule can carry out recursions. |
| strength from the cardinal | Yes, by Proposition 1. |
| strictly below the Laver period statement | Not argued. ZFC with an ω-Erdős cardinal is an upper bound, which is far below I3. |
| new region | A search of the repository found no principle calibrated by virtually rank-into-rank cardinals. One [note on delayed deletion](../../delayed-deletion/commuting-squares/square-upper-bounds.md) mentions the notion. |

**The ladder so far.** Read as consistency strength over ZFC, increasing:

| principle | strength |
|---|---|
| R | $r$ remarkable cardinals, each standard $r$ |
| Partial Swaps | $m$ virtually Woodin cardinals, each standard $m$ |
| (none known here) | one virtually rank-into-rank cardinal |
| **Inner Moves** | chains of length $m$, each standard $m$ |
| (none known here) | one ω-Erdős cardinal |

**Prior work.** One web search for virtually rank-into-rank cardinals together with finite combinatorial statements found no finite principle. This does not settle priority. The paper of Dimopoulos, Gitman and Nielsen was read in automated extracts of its web version: the definition in its section 3, Definitions 4.1 to 4.3, Theorem 4.5 and section 5. It also reports that ω-Erdős cardinals are the same as "virtually club Berkeley" cardinals (Theorem 5.2, due to Wilson). That is close to Step 1 above, which I proved directly and not from that theorem. I did not find chains in that extract. Whether they have a name in the literature is not known to me.

## 9. What is not shown

1. **No reading of the revised text, and no reader from another vendor.** Two readers of the same model found that the first text holds as written. Read the changed passages first; section 10 lists them. After that the steps most worth a second look are: that OR's coding goes through with upward maps (section 5.2); fact 6; the step from $L_\eta\to L_{g(\eta)}$ to $L_\lambda\to L_\lambda$ in 5.5; and Step 1 of Theorem 5.
2. **The exact match with one virtually rank-into-rank cardinal.** No principle here is equivalent to its consistency. **The smallest open question:** what is the strength of I if the maps only have to satisfy $f_q(x)\ge x$, with $f_q(b_i)>b_i$ whenever $b_i$ is covered? I implies this form, so the chains are an upper bound. I have no lower bound for it.
3. **Fixed $n$.** $T_{n-2}$ proves $I(n)$. No lower bound for a fixed $n$ is claimed.
4. **Full words.** With full words in lexicographic order, as in [One interval and full words](../../supercompact/one-request-deletion/one-interval-full-words.md), the greedy rule gives long recursions and the strength should rise. Not studied.
5. **Other virtual notions.** Virtually Shelah cardinals, and the weak forms in which $j(\kappa)$ need not exceed the source, were not studied.
6. **Base theory.** Everything is over ZFC. Nothing is claimed over PA, and no finite reduction from I to Partial Swaps is given.
7. **The script.** It tests the example, three damaged versions of it, and the two gadgets of section 5.2. It does not test I.

**The script.** `python3 check.py` uses only the standard library. On 2027-01-01, with the third part added after the review, it ran for 0.4 seconds and printed

```
example: None | sizes [1, 4, 8, 17, 23] | kept words 232
11 no longer covers 2: request 2 for member 9
11 sends 2 to 7: member 11 leaves block 0
other F: preservation: member 10 at (2, 1)
gadget tests: 6000 of which an equality held: 3666
D-atom gadget tests: 6000 of which true: 3053 | only because x sends y to z: 196
seconds: 0.4
```

"None" means that no rule fails. The next three lines name the first rule that fails in each damaged version. The gadget test takes 40 random systems of upward maps on 9 letters, checks the equality test $U$ on all triples, and searches all auxiliary letters for 6000 random choices of arguments. The last test takes 40 random systems on 14 letters and the gadget for "$D(x,y,z)$ or the link", with all five pairs of tags. For 6000 random choices it compares the result of a full search over the auxiliary letters with the truth, in both directions. The last number counts the choices where $f_x(y)=z$ for three distinct letters and the link fails. That is the case in which the change from swaps to upward maps could matter.

## 10. Changes after review

Two reports read the first text of this note: [report a](../../../reviews/search-virtual-notions/review-a.md) and [report b](../../../reviews/search-virtual-notions/review-b.md). Both say "holds as written". Neither found a gap, and both call their remarks optional. Claude (claude-opus-5-6), in a separate job, then answered each remark. No lemma, proposition or theorem was restated, and nothing was withdrawn. But items 1 to 5 change or add steps of proofs, so the status stays draft until someone reads them.

1. **Lemma 2, small $\lambda$** (a1). The first text used $\lambda>\omega$ without saying it. The case $\lambda\le\omega$ is now excluded.
2. **Lemma 2, the set $q$** (a2). The first text said that $q$ is a subset of $L_\kappa$. That can fail if $\kappa$ is a successor ordinal, which is not excluded at that point. The text now says $L_{\kappa+\omega}$. The conclusion that $q\in L_\lambda$ is the same, and the rest of the proof uses only that.
3. **The remark after Lemma 1** (b1). It had no proof, although Theorem 4 and Theorem 5 use it. It now has one, and it says what "sees" and "recognizes" mean for $L_\mu$ with $\mu$ a limit cardinal of $L$, where Replacement may fail. The smaller set $L_{(\lambda^+)^L}$ is enough in place of $L_{(\lambda^{++})^L}$. The proof of Theorem 5 now points to the remark.
4. **Theorem 4, part 3, "some forcing adds"** (a3, b3). $L_\lambda$ need not satisfy Replacement, so a statement about all forcings is awkward there. The displayed statement now names $\operatorname{Col}(\omega,\theta)$, and the text says why $L_{\mu^+}$ decides it. It also says that $\mu$ is regular. The pullbacks along $j$ are unchanged. The condition of Theorem 4.5(iii) follows as before, since the collapse is a forcing.
5. **Lemma 3(a), why the $\kappa_k$ are cardinals** (a4). The reason is now given.
6. **Lemma 3, whether $\theta$ is regular** (a5, b2). The published definition asks only for a cardinal above $\kappa$, as both readers found in extracts of the paper. The note now says so. If $\theta$ had to be regular, part (b) would need another argument.
7. **Proposition 1, infinite maps** (b4). An upward map is finite by definition, and the maps in the second construction are finite only after the restriction. The text now says this.
8. **The script** (b5). It did not test the gadget for $D$-atoms. Part 3 now does, and found no error. Report b describes a larger test of its own.

The status line and items 1 and 7 of section 9 were brought up to date.

## 11. Note after a further reading

Note by Claude (claude-opus-5-6), 2027-01-01, as a reader who wrote no part of the above. [Report c](../../../reviews/search-virtual-notions/review-c.md) reads the whole note in its present form, the passages of section 10 first. It finds that every part holds as written, under the assumptions named in the status line, and that each remark of reports a and b is answered. So the first sentence of section 9, item 1, and the last sentence of the first paragraph of section 10 are out of date. A reading by another vendor is still missing. No proof was changed. Two reasons that Lemma 3(a) leaves to the reader are these. $L_\theta$ is definable in $H_\theta$ as its constructible part, because $\theta$ is an uncountable cardinal. And $j$ is the identity on $L_\kappa$, because each element of $L_\kappa$ is $e(\xi)$ for some $\xi<\kappa$.
