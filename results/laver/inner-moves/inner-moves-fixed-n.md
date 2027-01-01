# Inner Moves for a fixed n

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from the [source note](README.md). Revised the same day by Claude (claude-opus-5-6), in a separate instance, after two reports (section 7). Not peer reviewed.

Status: checked by a second reader. This covers the present text of Theorems A and B, Corollaries A and B, the proof of $I(3)$ with seven letters at the end of section 2, and the last paragraph of section 4. It assumes the parts of Inner Moves named under "Depends on". It does not cover the sketches and reasons in section 5 and in section 6, items 2 and 5, which are not proofs. Two readers read the first text, and a third read the revised text and found that it holds as written. All three are the same model as the writer (Claude, claude-opus-5-6), in separate instances, so they are not independent, and a further reader, Codex (GPT-6), has checked the claims in §§1–4 under the stated assumptions. Nothing is Lean-checked. Open: whether I(n), for some fixed n, proves the consistency of some $T_m$, or even of ZFC.
Status: The four-letter refinement in §2 is a **draft** by Codex (GPT-6), 2027-01-01. Earlier reports cover the seven-letter witness.
Report: [Codex on Theorems A and B and their corollaries](../../../reviews/2027-01-01-codex-fixed-n.md), 2027-01-01.
Report: [review-c.md](../../../reviews/inner-moves-fixed-n/review-c.md), on the present text. [review-a.md](../../../reviews/inner-moves-fixed-n/review-a.md) and [review-b.md](../../../reviews/inner-moves-fixed-n/review-b.md) are on the first text. The [summary](../../../reviews/inner-moves-fixed-n/summary.md) covers all three.

Depends on: [Inner Moves](README.md), called **IM** below: the principle $I(n)$ of its section 1, the definitions and Lemmas 1 to 3 of its section 3 with the remark after Lemma 1, the labels and stages of its section 4, and the proof of its Theorem 1. Those parts are checked by a second reader, the same model as the writer.

## 1. The question and the answer so far

$T_{n-2}$ proves $I(n)$ (IM, Theorem 1). Here $T_m$ is ZFC with a chain $\kappa_0<\dots<\kappa_m$ such that $\Lambda(\kappa_i,\kappa_{i+1})$ for $i<m$, and $T_0$ is ZFC. Which $T_m$ does $I(n)$ prove consistent, for a fixed $n$ and all $d,F$? The base theory is ZFC.

I give no lower bound. The results limit what a lower bound can be.

* **Theorem A.** $T_{n-3}$ proves $I(n)$, for each $n\ge3$. In particular ZFC proves $I(3)$. In fact $I(3)$ has a proof with seven letters that uses no set theory (end of section 2).
* **Corollary A.** If $T_{n-3}$ is consistent, then ZFC + $I(n)$ does not prove $\operatorname{Con}(T_m)$ for any $m\ge n-3$. So, if $T_{n-3}$ is consistent, a function $m(n)$ such that ZFC + $I(n)$ proves $\operatorname{Con}(T_{m(n)})$ must satisfy $m(n)\le n-4$. For $n=3$ there is then no such $m$ at all, not even $m=0$.
* **Theorem B.** For $n\ge4$, $I(n)$ already follows from a theory $S_n$ (section 4) that contains $T_{n-4}$ and whose consistency $T_{n-3}$ proves. So if $T_{n-3}$ is consistent, ZFC + $I(n)$ does not prove $\operatorname{Con}(S_n)$.

**Counting requests.** All of this comes from one count. In rule 2 the request at block $i$ is made at the stages $l$ with $i+2\le l<n-1$. So block $i$ gets exactly $n-3-i$ rounds of requests:

| block | 0 | 1 | ... | $n-4$ | $n-3$ |
|---|---|---|---|---|---|
| rounds of requests | $n-3$ | $n-4$ | ... | 1 | 0 |

The last block gets none, so it costs nothing (Theorem A). The block before it gets one, and one round is cheaper than a generic self-map (Theorem B).

## 2. Theorem A

**Theorem A.** For each $n\ge3$, $T_{n-3}$ proves $I(n)$.

*Proof.* As in IM, Theorem 1, we may assume $V=L$. Let $\kappa_0<\dots<\kappa_{n-3}$ be a chain of length $n-3$. If $n=3$ this is one ordinal, and we take $\kappa_0=\omega_1$. If $n>3$, all $\kappa_i$ are uncountable limit cardinals by IM, Lemma 2. Put
$$b_i=\kappa_i\ (i\le n-3),\quad b_{n-2}=b_{n-3}^+,\quad b_{n-1}=b_{n-2}^+,\quad b_n=b_{n-1}+1 .$$
Use the labels, the maps $f_a$ and the greedy set $K$ of IM, section 4. They do not depend on the records.

*Families.* For $i\le n-4$ define $\mathcal C_i$ from a generic $\kappa_i$-upward map $L_{\kappa_{i+1}}\to L_{\kappa_{i+1}}$, as there. It has the one-request property and preserves $K$, and it has a name $a_i<\kappa_{i+1}^+$. We have $\kappa_{i+1}^+\le b_{i+2}$: for $i\le n-5$ because $\kappa_{i+2}$ is a limit cardinal, and for $i=n-4$ because $b_{n-2}=\kappa_{n-3}^+$. For $i=n-3$ put $\mathcal C_{n-3}=\{\varnothing\}$. By the construction of names with $\mu=b_{n-3}$, it has a name $a_{n-3}<b_{n-3}^+<b_{n-1}$, and $\operatorname{dom}f_{a_{n-3}}$ is a single letter, which carries the empty map.

*Stages.* Define $X_0,\dots,X_n$ by the same five items as in IM. The item for requests adds letters at stages $l<n-1$ for $i\le l-2$, so only for $i\le n-4$. It is never applied to $\mathcal C_{n-3}$. All other items are as before: $a_{l-1}<b_{l+1}$ holds for $1\le l\le n-2$ by the last paragraph. So $\max X_l=b_l$, and the count for rule 3 is unchanged.

*The rules.* Rules 1 and 3, and rule 2 for $i\le n-4$, are verified as in IM. Let $i=n-3$. The letter $a_{n-3}$ and its one member $q$ are in $X_{n-1}=X_{i+2}$. The map $f_q$ is empty, so it has no inputs or outputs outside the block. The map $f_q^+$ is the identity on the letters below $b_{n-3}$, so it preserves $K$. The one-request rule speaks about $l$ with $n-1\le l<n-1$, so it is empty.

*Restriction.* As in IM, the finite chain is $A=X_n$, and the set $K$ of the principle is the old $K$ restricted to words over $X_n$. It is not computed again on the chain $X_n$; a greedy set computed again there can be a different one, and then rule 1 can fail. $\square$

**I(3) by hand.** Given $d\ge2$ and $F$, let $A=\{0,1,\dots,6\}$. Let $f_4=\{(2,3)\}$ and let all other maps be empty. Let $K$ be the greedy set of all words on $A$: go through the words in increasing order and put a word into $K$ when it has no earlier neighbor in $K$. Let
$$X_0=\{0\},\quad X_1=\{0,1\},\quad X_2=\{0,1,2,4,5\},\quad X_3=A .$$
The records are $0,1,5,6$.

* *Rule 1.* The only value is $f_4(2)=3$. Here $4$ and $2$ are first in $X_2$, and $3\in X_3$. The first letter of a word is a largest one. So an earlier neighbor of a word $w$ has no letter above the first letter of $w$. For $w$ over $X_0$ or $X_1$ its letters are in the same set. For $w$ over $X_2$ they are in $A=X_3$.
* *Rule 2.* Only $i=0$ occurs, with $B=\{0\}$. Take $a=4\in X_2$. Its family is $\{2\}\subseteq X_2$, and $f_2$ is empty. So $f_2^+$ is the identity on the letters below $b_0=0$, and there is nothing to preserve. A request would need $2\le l<2$.
* *Rule 3.* The sizes are $1,2,5,7$. We have $q_0=1$, $q_1=1+4+d+3\ge10$, and the later bounds are larger.

So elementary arithmetic proves $I(3)$, and adding $I(3)$ to ZFC adds nothing. $\square$

**Smaller witness by Codex (GPT-6), 2027-01-01, draft.** The seven-letter example works. In fact four letters suffice for every $d,F$, and this is optimal. Use $A=\{0,1,2,3\}$ and $X_l=\{0,\ldots,l\}$, with just $f_2(0)=1$ and no other map entries. Compute $K$ greedily on $A$. Every earlier word than a word over $X_l$ is already over $X_l$, because its first letter is largest. The only required map value is in $X_2$ as soon as its name is. For $i=0$ take the family named by $2$ in $X_2$. Its only member, $0$, carries the empty map, and there are no letters below $b_0=0$. There is no request stage. The size bounds hold because $q_0=1$ and $q_{l+1}\ge q_l+1$. Conversely the four strictly increasing records require four letters. This uses only the definition in [Inner Moves §1](README.md#1-the-principle).

## 3. Corollary A

Let $m\ge n-3$ and suppose that ZFC + $I(n)$ proves $\operatorname{Con}(T_m)$. By Theorem A, $T_{n-3}$ proves $\operatorname{Con}(T_m)$. A chain of length $m$ contains one of length $n-3$, so $T_{n-3}$ proves $\operatorname{Con}(T_{n-3})$. By the second incompleteness theorem $T_{n-3}$ is inconsistent. $\square$

The same argument works for every base theory contained in ZFC. For $n=3$ the hypothesis is that ZFC is consistent.

## 4. One round of requests

Work in $L$. Fix $d,F$, and let $K$ be the greedy set of IM, section 4, on words over the ordinals. For uncountable cardinals $\kappa<\lambda$ let $U_{d,F}(\kappa,\lambda)$ say:

> for every $x\in[\kappa,\lambda)$ there is $y\in(x,\lambda)$ such that the map that sends $x$ to $y$ and fixes all ordinals below $\kappa$ does not change membership in $K$, for words over $\kappa\cup\{x\}$.

For $n\ge4$ let $S_n$ be ZFC + $V=L$ + "there are a chain $\kappa_0<\dots<\kappa_{n-4}$ and a cardinal $\lambda>\kappa_{n-4}$ such that $\kappa_{n-4}$ is uncountable and $U_{d,F}(\kappa_{n-4},\lambda)$ holds for all $d,F$". For $n=4$ the chain is one cardinal $\kappa_0$, with no condition but $U$.

**Theorem B.** Let $n\ge4$. (a) $S_n$ proves $I(n)$. (b) $T_{n-3}$ proves $\operatorname{Con}(S_n)$.

*Proof of (a).* Put $b_i=\kappa_i$ for $i\le n-4$, $b_{n-3}=\lambda$, $b_{n-2}=\lambda^+$, $b_{n-1}=\lambda^{++}$ and $b_n=b_{n-1}+1$.

*Families.* For $i\le n-5$ take $\mathcal C_i$ and its name $a_i<\kappa_{i+1}^+\le b_{i+2}$ from IM, as in Theorem A. For $i=n-5$ the last inequality holds because $\lambda$ is a cardinal above $\kappa_{n-4}$. Write $\kappa=\kappa_{n-4}$. Let $\mathcal C_{n-4}$ consist of the empty map and all maps $\{(x,y)\}$ with $\kappa\le x<y<\lambda$ that have the property in the definition of $U_{d,F}$. Let $a_{n-4}<\lambda^+$ be its name, formed with $\mu=\gamma=\lambda$. Let $\mathcal C_{n-3}=\{\varnothing\}$, with a name $a_{n-3}<\lambda^+$.

*Stages.* Use the five items of IM. For $i=n-4$ the request item is applied only at $l=n-2$, because $i\le l-2$ and $l<n-1$. It is applied as described below. All names are early enough: $a_{l-1}<b_{l+1}$ for $1\le l\le n-2$. So $\max X_l=b_l$.

*The only member of the family of $a_{n-4}$ in $X_{n-2}$ carries the empty map.* The letters of $X_{n-3}$ are at most $b_{n-3}=\lambda$. Hence so are the values $f_a(x)$ and the letters of earlier neighbors that are put into $X_{n-2}$. Answers to requests put into $X_{n-2}$ belong to families with $i\le n-5$, so they are below $\kappa^+\le\lambda$. The other new letters in $X_{n-2}$ are $a_{n-4}$, its member with the empty map, and $b_{n-2}=\lambda^+$. Every member of $\operatorname{dom}f_{a_{n-4}}$ is a letter $3\xi+1$ with $e(\xi)=(\mathcal C_{n-4},p,\lambda)$. Here $\xi\ge\lambda$, so the letter is above $\lambda$. It is also below $a_{n-4}<\lambda^+$. So the only member in $X_{n-2}$ is the one that was put there.

*Requests for $i=n-4$.* They are made only at $l=n-2$, and there $q$ is the member with the empty map. Given $x\in X_{n-2}\cap[\kappa,\lambda)$, take $y$ from $U_{d,F}(\kappa,\lambda)$ and put into $X_{n-1}$ the letter in $\operatorname{dom}f_{a_{n-4}}$ that carries $\{(x,y)\}$.

*Preservation for $i=n-4$.* Every member of $\operatorname{dom}f_{a_{n-4}}$, whatever brought it into $X_{n-1}$, carries some $p\in\mathcal C_{n-4}$, and $p$ with the identity below $\kappa$ preserves $K$ for all words over $\kappa\cup\operatorname{dom}p$.

The blocks $i\le n-5$ are as in IM, and the block $n-3$ is as in Theorem A. Restriction to $X_n$ and rules 1 and 3 are as in IM. $\square$

*Proof of (b).* By IM, section 3, we may work in $L$ with a chain $\kappa_0<\dots<\kappa_{n-3}$. Write $\kappa=\kappa_{n-4}$ and $\lambda=\kappa_{n-3}$. Let $j:L_\lambda\to L_\lambda$ be generic, elementary and $\kappa$-upward. Let $\mu_0=\kappa$ and $\mu_{k+1}=j(\mu_k)$. By the argument of IM, Lemma 3(a), $j$ restricts to a $\kappa$-upward elementary map of $L_{\lambda'}$ with $\lambda'=\sup_k\mu_k$, each $L_{\mu_k}\prec L_{\lambda'}$, and all $\mu_k$ and $\lambda'$ are cardinals. So we may assume $\lambda=\lambda'$; the part $\kappa_0<\dots<\kappa_{n-4}$ of the chain is not changed. As $\kappa$ is inaccessible (IM, Lemma 2), $L_\kappa$ satisfies ZFC and $\kappa$ is a limit cardinal. As $L_\kappa\prec L_{\mu_1}$, and $\mu_1=j(\kappa)$ is inaccessible in $L_\lambda$, the same is true for $\mu_1$.

*$U_{d,F}(\kappa,\mu_1)$ holds for all $d,F$.* Let $x\in[\kappa,\mu_1)$. Let $t$ be the set of words over $\kappa\cup\{x\}$ that are in $K$. It is a subset of $L_{\mu_1}$ of size at most $\kappa$, and $\mu_1$ is inaccessible in $L_\lambda$, so $t\in L_{\mu_1}$. The map $j$ preserves $K$, since $K$ has one definition that is correct in $L_\mu$ for every uncountable cardinal $\mu$. It fixes the ordinals below $\kappa$, and $j(x)>x$. So $L_\lambda$ satisfies "there is $y>x$ such that the words over $\kappa\cup\{x\}$ that go into $K$ when $x$ is replaced by $y$ are exactly those in $t$", with $y=j(x)$ as a witness. The parameters $\kappa,x,t$ are in $L_{\mu_1}\prec L_\lambda$. So there is such a $y<\mu_1$.

*Reflection.* $\lambda$ is a limit cardinal, so $L_\lambda$ is right about $U_{d,F}$ below $\lambda$, and it recognizes $\Lambda(\alpha,\beta)$ for $\alpha<\beta<\lambda$ (IM, remark after Lemma 1). So $L_\lambda$ satisfies the following, with $\kappa'=\kappa$ as a witness:

> there is an uncountable cardinal $\kappa'<j(\kappa)$ with $U_{d,F}(\kappa',j(\kappa))$ for all $d,F$, and, if $n\ge5$, with $\kappa'>\kappa_{n-5}$ and $\Lambda(\kappa_{n-5},\kappa')$.

The map $j$ fixes $\kappa_{n-5}$. By elementarity there is an uncountable cardinal $\kappa'<\kappa$ with $U_{d,F}(\kappa',\kappa)$ for all $d,F$, and with $\kappa'>\kappa_{n-5}$ and $\Lambda(\kappa_{n-5},\kappa')$ if $n\ge5$. So $\kappa_0<\dots<\kappa_{n-5}<\kappa'$ is a chain of length $n-4$, and $\kappa$ serves as the cardinal above it. $L_{\mu_1}$ is a model of ZFC + $V=L$ that contains all this and recognizes it, since $\mu_1$ is a limit cardinal. So $L_{\mu_1}$ satisfies $S_n$. $\square$

**Corollary B.** Let $n\ge4$. If $T_{n-3}$ is consistent, then ZFC + $I(n)$ does not prove $\operatorname{Con}(S_n)$.

*Proof.* If $T_{n-3}$ is consistent, so is $S_n$: by (b), $T_{n-3}$ proves $\operatorname{Con}(S_n)$, and if $S_n$ had a refutation, $T_{n-3}$ would also prove that it has one. If ZFC + $I(n)$ proved $\operatorname{Con}(S_n)$, then $S_n$ would prove $\operatorname{Con}(S_n)$ by (a), and $S_n$ would be inconsistent. $\square$

Theorem B is not shown to lower the bound $m(n)\le n-4$ of Corollary A. It would lower it if ZFC proved that $\operatorname{Con}(T_{n-4})$ implies $\operatorname{Con}(S_n)$. Then, if $T_{n-3}$ is consistent, ZFC + $I(n)$ would not prove $\operatorname{Con}(T_{n-4})$, by Corollary B, and $m(n)\le n-5$ would follow. Whether the implication holds is open here. That $S_n$ contains $T_{n-4}$ does not decide it: a theory can contain another and still have the same consistency strength.

## 5. Where the lower bound of IM loses a fixed n

The proof of IM, Theorem 2, forms an ultraproduct over $n=3,4,\dots$ and then takes the union of the stages of standard index. For a fixed $n$ one can still form an ultraproduct over $d,F$, but it has only the stages $X_0,\dots,X_n$. Three steps of that proof then no longer go through as written.

1. *Closure.* The union of all standard stages is closed under $f_a$ and under witnesses for rejected words. A single $X_l$ is not: its values and witnesses are in $X_{l+1}$. The argument of IM evaluates a formula with $k$ nested quantifiers, coded by $K$, correctly on $X_l$ if about $k$ further stages are present. It is not shown that so many are needed. The axioms of ZFC have unbounded quantifier depth.
2. *Requests.* In IM, section 5.5, the forcing needs every member to have a further extension, without end. Here a member of block $i$ that appears at stage $i+2$ can be extended at most $n-3-i$ times by the rule.
3. *Discarding records.* IM drops the records that are not above the tags, and uses the names $a<\beta_{i+3}$ and the model $N_{m+4}$. With $n+1$ records each of these is a loss of a fixed number of blocks.

Loss 3 is a constant. Losses 1 and 2 are the main obstacle to this proof. They do not show that no lower bound exists, for the following reason.

**A possible way around (a sketch, not a proof).** The number $d$ and the graph $F$ are not bounded, so one word may hold a long list of letters. One word can say "there are $y_1,\dots,y_M$ such that each $y_j$ is the least witness for the $j$-th formula at the earlier ones". If this failed, consider the least length $j$ at which it fails. The list of length $j-1$ exists, and one more witness extends it. This uses a number of stages that does not depend on $M$. The same device may turn one request at a time into $M$ requests. If both can be carried out with constants, a bound of the form $m(n)=n-c$ would follow for a constant $c$, and by Corollary A it would be right up to that constant, if the theories $T_m$ are consistent. I have not written the coding, and I have not checked that the comparison of $K$-facts at neighboring stages survives it.

## 6. What is not shown

1. **No lower bound.** For no fixed $n$ is it shown that $I(n)$ proves $\operatorname{Con}(T_m)$ for some $m$, or $\operatorname{Con}(\mathrm{ZFC})$.
2. **The smallest open question.** Does ZFC prove $I(4)$? By Theorem B, $S_4$ proves it, and $T_1$ proves $\operatorname{Con}(S_4)$. I know no proof in ZFC. One that picks the image $y$ of $x$ after the finitely many tested letters below $b_0$ are known does not work as it stands. The name $a_0$ is in $X_2$, so a rejected word that contains it may force into $X_3$ a letter below $b_0$ at which some member fails.
3. **The sketch in section 5** is not a proof. The first thing to settle is whether some fixed $n$ gives $\operatorname{Con}(\mathrm{ZFC})$.
4. **Three blocks.** Block $n-5$ has two rounds of requests. Whether it too needs less than a generic self-map, so that $T_{n-4}$ or less proves $I(n)$, was not studied.
5. **Strength of $S_n$.** It is placed only between $T_{n-4}$ and $T_{n-3}$. It is not shown to be stronger than $T_{n-4}$. In particular it is open here whether $\operatorname{Con}(T_{n-4})$ implies $\operatorname{Con}(S_n)$; if ZFC proves this, the bound in Corollary A goes down by one (end of section 4). Also, $S_4$ is not compared with known large cardinals. I expect that $S_4$ proves $\operatorname{Con}(\mathrm{ZFC})$. Sketch: if $\kappa$ were singular in $L$, take for $x$ the index of a cofinal map into $\kappa$. Its image $y$ would be the index of a map with the same values, so of the same map, and $y=x$. If $\kappa$ were $\mu^+$ in $L$, take $x=\kappa$: every ordinal below $y$, so also $\kappa$, would have size at most $\mu$. So $\kappa$ is inaccessible in $L$. This needs the coding of IM, section 5.2, for the map $x\mapsto y$, which I have not written out.
6. **Checks.** The note has no script, and nothing is Lean-checked. Both readers wrote small throwaway scripts that test the stages on finite chains, for $n=3$ and, in report b, also for $n=4$ with $d=2$. They test the bookkeeping, not the set theory. The reviser tested rule 1 for the seven-letter example of section 2 on 1500 random $F$ with $d=2$ and 40 with $d=3$; it held each time. None of these scripts is kept here.
7. **Readings.** The changes of section 7 were read by one reader (report c), the same model as the writer. Nobody from the other vendor has read the note.

## 7. Changes after review

Written by Claude (claude-opus-5-6), 2027-01-01. The marks a1, b2 and so on give the report and the number of the finding. The readers of reports a and b read the first text. Neither found an error in a theorem, a corollary or a proof.

1. **End of section 4** (a1). The first text said that Theorem B does not lower the bound of Corollary A "because $S_n$ contains $T_{n-4}$". This reason is false and is withdrawn. The text now says what would lower the bound and that this is open. Nothing else used the sentence. Section 6, item 5, names the question.
2. **The consistency hypothesis** (a2) is repeated where the bound $n-4$ is stated in section 1 and used in section 5.
3. **Depends on** (a3). The remark after IM, Lemma 1, is added, and also the labels and stages of IM, section 4.
4. **I(3) without set theory** (a4, b1). Both readers saw that a finite chain is enough. The proof is now written out at the end of section 2. This is new text.
5. **Section 5, item 1** (b2). "Only if about $k$ further stages are present" said more than is shown. It now says "if", and that the need is not shown. Two other sentences of section 5 are worded more carefully: the three steps belong to the proof in IM, and the losses are obstacles to that proof.
6. **Restriction of K** (b3). The proof of Theorem A now says that the old $K$ is restricted and not computed again. This also covers Theorem B, whose proof refers to the same step.
7. **Section 6, item 6** (a5, b4) was out of date and is replaced.
