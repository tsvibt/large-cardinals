# Report: Inner Moves for a fixed n (reader c, on the revised text)

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/laver/inner-moves/inner-moves-fixed-n.md`, the text last changed in commit ab8ac5d. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6); revised by the same model in a separate instance
reader: Anthropic Claude (claude-opus-5-6), a separate instance (reader c) that wrote no part of the note
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: Over ZFC, $T_{n-3}$ proves $I(n)$ for each $n\ge3$ (Theorem A), and $I(3)$ has an elementary proof with seven letters. If $T_{n-3}$ is consistent, ZFC + $I(n)$ proves $\operatorname{Con}(T_m)$ for no $m\ge n-3$ (Corollary A). For $n\ge4$ a theory $S_n$ proves $I(n)$, and $T_{n-3}$ proves $\operatorname{Con}(S_n)$ (Theorem B). So if $T_{n-3}$ is consistent, ZFC + $I(n)$ does not prove $\operatorname{Con}(S_n)$ (Corollary B). If ZFC proved that $\operatorname{Con}(T_{n-4})$ implies $\operatorname{Con}(S_n)$, the bound of Corollary A would go down by one.
verdict: holds as written

| part | verdict |
|---|---|
| Theorem A | holds as written |
| I(3) by hand (end of section 2) | holds as written |
| Corollary A | holds as written |
| Theorem B (a) and (b) | holds as written |
| Corollary B | holds as written |
| last paragraph of section 4 (what would lower the bound) | holds as written |
| section 5; section 6, items 2 and 5 (sketches and reasons) | not claimed as proved by the note, and not covered here |

The verdict assumes *Inner Moves* (IM): the definitions and Lemmas 1 to 3 of its section 3 with the remark after Lemma 1, and the proof of its Theorem 1.

## Checked

**I(3) by hand.** I compared each line with the three rules of IM, section 1.

* *The data.* The map of letter 4 is $2\mapsto3$. It is upward, and its letters are earlier than 4. The sets grow, $X_0$ is not empty, and the maxima 0, 1, 5, 6 increase strictly.
* *Rule 1.* The only value is $f_4(2)=3$, first needed for $X_2$, and $3\in X_3$. An earlier neighbor of $w$ has a first letter that is at most the first letter of $w$, and its first letter is its largest. So its letters are at most the largest letter of $w$. For $X_0$ and $X_1$, which are initial segments of $A$, they stay in the same set. For $X_2$ they are in $A=X_3$. No assumption on $F$ or $d$ is used. The empty $F$ is allowed.
* *Rule 2.* For $n=3$ only $i=0$ occurs. The family must meet $X_{i+2}=X_2$, and $2\in X_2$. The member 2 has the empty map, and no letter is below $b_0=0$. So the domain of $f_2^+$ is empty, and no word is tested. Requests need $2\le l<2$.
* *Rule 3.* $q_0=1$ and $q_1=1+4+d+3\ge10$. The sizes 1, 2, 5, 7 are within the bounds.

**The last paragraph of section 4.** Suppose that ZFC proves the implication and that $T_{n-3}$ is consistent. If ZFC + $I(n)$ proved $\operatorname{Con}(T_m)$ for some $m\ge n-4$, it would prove $\operatorname{Con}(T_{n-4})$, hence $\operatorname{Con}(S_n)$, against Corollary B. So $m(n)\le n-5$. The sentence that containment does not decide the question is right.

**Theorem A.** The index ranges were checked again. The chain of length $n-3$ gives $\Lambda(\kappa_i,\kappa_{i+1})$ for exactly the blocks $i\le n-4$, which are the blocks with requests. The name $a_{l-1}$ enters at $X_{l+1}$ and is below $b_{l+1}$ for $1\le l\le n-2$. For $n=3$ the set $b_0=\omega_1$ is uncountable, as the construction of names needs.

**Theorem B (a).** The step to $X_{n-2}$ was followed through all five items, also for $n=4$. A letter that carries a member of the family has index at least $\lambda$, because the enumeration maps $\lambda$ onto $L_\lambda$ and is one to one. So it is above $\lambda$, and only the empty member can be in $X_{n-2}$. Further members in $X_{n-1}$ preserve $K$ by the choice of the family and get no request.

**Theorem B (b).** The restriction of $j$ below $\sup_k\mu_k$, the bound $t\in L_{\mu_1}$, and the use of $L_{\mu_1}\prec L_\lambda$ are right. In the reflection, both parameters $j(\kappa)$ and $\kappa_{n-5}$ are values of $j$, at $\kappa$ and at $\kappa_{n-5}$. The new chain has $n-3$ terms, so its length is $n-4$.

**Corollaries.** Both uses of the second incompleteness theorem are right.

**The other changes in section 7.** Each was compared with the text.

* The consistency hypothesis is now stated in section 1 and in section 5.
* "Depends on" names the remark after IM, Lemma 1, and the labels and stages. IM's status line covers all the parts named.
* Section 5, item 1, now says only that about $k$ further stages suffice for the argument of IM. This is what that argument gives.
* The remark on restricting $K$ is right, and the word "can" is justified: see the second test below.

**Computation.** Two throwaway scripts, written for this report and not kept.

* *Rule 1 for the seven letters:* all 301 sets $F$ with at most two triples for $d=2$, 4000 random $F$ with at most five triples for $d=2$, and 100 for $d=3$. It held each time.
* *Restriction of $K$:* 16452 random finite chains with 21 letters, $d=2$ and five stages. With the old $K$ restricted to the last stage, rule 1 held each time. With a greedy set computed again on the last stage, the set was different in 3181 cases, and rule 1 failed in 11 of them.

## The findings of the earlier reports

| finding | state in the present text |
|---|---|
| a1, false reason at the end of section 4 | closed. The reason is withdrawn and the new text is right |
| a2, consistency hypothesis | closed |
| a3, "Depends on" | closed |
| a4 and b1, I(3) without set theory | closed by the proof at the end of section 2 |
| b2, "only if" in section 5 | closed |
| b3, restriction of $K$ | closed |
| a5 and b4, out-of-date sentence on readers | closed. The sentences that replaced it are brought up to date with this report |

## Not checked

* IM, Theorem 2. Section 5 of the note describes its proof. The theorems here do not use it.
* The sketch in section 5, and the sketch in section 6, item 5, that $S_4$ proves $\operatorname{Con}(\mathrm{ZFC})$.
* The reason in section 6, item 2, why one approach to $I(4)$ in ZFC does not work as it stands.

## Findings

1. Place: section 6, item 5.
   Problem: none that affects a proof. Two remarks in this item are connected, and the text does not say so. Suppose that $S_4$ proves $\operatorname{Con}(\mathrm{ZFC})$, as the sketch expects. If ZFC proved that $\operatorname{Con}(T_0)$ implies $\operatorname{Con}(S_4)$, then $S_4$ would prove its own consistency. So, if $S_4$ is consistent, the implication would not be provable for $n=4$, and the possible gain at the end of section 4 would not occur there.
   Repair (optional): add this sentence to the item.

## What the result depends on

* [Inner Moves](../../results/laver/inner-moves/README.md), sections 1, 3 and 4, as named above. Status there: checked by a second reader, the same model as the writer.
* Gödel's second incompleteness theorem.
