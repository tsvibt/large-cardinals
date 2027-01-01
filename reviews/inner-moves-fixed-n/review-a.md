# Report: Inner Moves for a fixed n

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/laver/inner-moves/inner-moves-fixed-n.md`, read in the working tree on top of commit e1f89bf68d8d. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance (reader a)
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: Over ZFC, $T_{n-3}$ proves $I(n)$ for each $n\ge3$ (Theorem A), and for $n\ge4$ a theory $S_n$ proves $I(n)$ while $T_{n-3}$ proves $\operatorname{Con}(S_n)$ (Theorem B). Corollaries A and B draw the unprovability statements. No lower bound is claimed.
verdict: holds with repairs named

The theorems and corollaries hold as written. The one repair that is needed is to the last sentence of section 4, a remark that gives a wrong reason. Nothing else uses it.

## Checked

The source note *Inner Moves* (IM) was read through section 6, part 3, of its text. Its Lemmas 1 to 3, the remark after Lemma 1 and the proof of its Theorem 1 were followed step by step, because this note reuses them.

**Count of requests.** The stages are $i+2\le l\le n-2$, which is $n-3-i$ stages. Correct for every block.

**Theorem A.**

* Base theory: $I(n)$ for all $d,F$ is a statement about bounded searches, and $T_m$ proves that $L$ satisfies $T_m$. So the passage to $L$ is allowed.
* $n=3$: the chain is one ordinal, $b_0=\omega_1$, $b_1=b_0^+$, $b_2=b_1^+$. The only block is $i=0=n-3$, and its requests range over $2\le l<2$, which is empty. No large cardinal is used.
* $n>3$: the bounds $a_i<\kappa_{i+1}^+\le b_{i+2}$ were checked for $i\le n-5$, for $i=n-4$ and for $i=n-3$. Each name $a_{l-1}$ with $1\le l\le n-2$ is below $b_{l+1}$, so the records are the maxima of the stages.
* The family $\{\varnothing\}$ is a nonempty set of upward maps, so the construction of names applies. Its name has exactly one member, and $\operatorname{dom}f_a\cap X_{i+2}$ is not empty. IM's rule 2 asks for a nonempty family, not for a nonempty map.
* Rule 3: no item adds more letters than before.

**Corollary A.** A chain of length $m\ge n-3$ contains one of length $n-3$, so $\operatorname{Con}(T_m)$ gives $\operatorname{Con}(T_{n-3})$. The use of the second incompleteness theorem is correct, also for $n=3$.

**Theorem B (a).**

* $S_n$ is one theory with one added axiom: $K$ has a uniform definition from $d,F$, and "for all $d,F$" is a quantifier over natural numbers inside the axiom.
* The name bounds hold. For $i=n-5$ one needs only that $\lambda$ is a cardinal above $\kappa_{n-4}$.
* The claim that only the empty member of the family of $a_{n-4}$ is in $X_{n-2}$ is the step where a slip was most likely. I went through all five items that build $X_{n-2}$. The letters of $X_{n-3}$ are at most $\lambda$, and $\lambda$ itself has the form $3\xi$, so it is not a member. Members have $\xi\ge\lambda$, so they are above $\lambda$. Answers put in at that stage come only from families with $i\le n-5$, whose names are below $\kappa^+\le\lambda$. The letters $a_{n-4}$, $a_{n-3}$ and $\lambda^+$ cause no trouble ($a_{n-3}$ enters only at $X_{n-1}$). The claim holds, also for $n=4$, where $X_{n-3}=X_1$.
* So each request extends the empty map to one pair, which $U_{d,F}$ supplies. A member that enters $X_{n-1}$ by another way has the preservation property because the whole family was defined by it. There is no circular step: the family is fixed before the stages are built.

**Theorem B (b).**

* Cutting $\lambda$ down to $\sup_k\mu_k$ is as in IM, Lemma 3(a). It leaves the lower part of the chain unchanged.
* $U_{d,F}(\kappa,\mu_1)$: the set $t$ is in $L$, has size at most $\kappa$ and is a subset of $L_{\mu_1}$ with $\mu_1$ inaccessible in $L$, so $t\in L_{\mu_1}$. The witness $j(x)$ is an ordinal of $L_\lambda$, although $j$ is generic. The statement reflected to $L_{\mu_1}$ is first order with parameters $\kappa,x,t$ only, and does not mention $j$. $K$ is computed correctly in $L_{\mu_1}$ and $L_\lambda$.
* Reflection below $\kappa$: the parameters are $j(\kappa)$ and $\kappa_{n-5}$, and $j$ fixes the second. The new chain $\kappa_0<\dots<\kappa_{n-5}<\kappa'$ has $n-3$ terms, so length $n-4$, as required. The model is $L_{\mu_1}$ and not $L_\kappa$, which is right, because $\kappa$ must be an element of it. The case $n=4$ has no condition $\Lambda$.

**Corollary B.** Correct. Consistency of $S_n$ is derived from consistency of $T_{n-3}$, since $T_{n-3}$ proves every true $\Sigma_1$ sentence.

**Section 5.** The three losses agree with IM, sections 5.1 to 5.5. I tried to break the sketch at the point where the least failing length $j$ is chosen. Its witness list appears one or two stages later than the word. This is harmless, because the word is also a word over the next stage. So the use of few stages is plausible. This is not a proof, and the note says so.

**Computation.** The note has no script of its own. I wrote a small one for the case $n=3$: letters are natural numbers, $f_2=\{(0,1)\}$, all other maps are empty, $X_0=\{0\}$, and $K$ is the greedy set. It verified rule 1, rule 3 and the nonempty family of rule 2 for 3000 random $F$ with $d=2$ and 60 with $d=3$. The script is not kept in the repository.

## Not checked

* IM, Theorem 2 and its coding, except to compare section 5 of the note with it. Theorems A and B and the corollaries do not use it.
* The coding that the sketches in section 5 and in section 6, item 5, would need.
* No external work is cited by the note, and none was looked up.

## Findings

1. Place: section 4, last sentence ("Theorem B does not lower the bound ... because $S_n$ contains $T_{n-4}$").
   Problem: the reason given is not valid. Containing $T_{n-4}$ is compatible with being equiconsistent with $T_{n-4}$. If ZFC proved that $\operatorname{Con}(T_{n-4})$ implies $\operatorname{Con}(S_n)$, Corollary B would exclude $m=n-4$ and lower the bound to $n-5$. Section 6, item 5, says that this has not been decided.
   Repair: "Theorem B is not shown to lower the bound. It would do so if $\operatorname{Con}(T_{n-4})$ implied $\operatorname{Con}(S_n)$, which is open here." Add this question to section 6, item 5.
2. Place: section 1, "So a function $m(n)$ as asked for must satisfy $m(n)\le n-4$", and section 5, "by Corollary A it would be right up to that constant".
   Problem: both rest on the consistency of $T_{n-3}$. The hypothesis is in the sentence before the first one, but not near the second.
   Repair: repeat "if $T_{n-3}$ is consistent". Wording only.
3. Place: header, "Depends on".
   Problem: the proof of Theorem B (b) uses the remark after IM, Lemma 1, which the list does not name. That remark is covered by IM's status line.
   Repair: add it to the list.
4. Place: Theorem A, case $n=3$.
   Remark, not a gap: much less than ZFC is enough. Use the natural numbers as letters, as in IM, Proposition 1, with $f_2=\{(0,1)\}$, all other maps empty, and $X_0=\{0\}$. For $n=3$ there are no requests, so that proof gives the rest of $I(3)$, and the size rule holds with $q_0=1$. One sentence could say this, since it shows that $I(3)$ has no strength at all.
5. Place: section 6, item 6.
   Problem: "no second reader has read this note" is out of date once the reports are filed.
   Repair: update it with the status line.

## What the result depends on

* [Inner Moves](../../results/laver/inner-moves/README.md), sections 1, 3 and 4: the definitions, Lemmas 1 to 3, the remark after Lemma 1, and the proof of Theorem 1. Status there: checked by a second reader, the same model as the writer.
* Gödel's second incompleteness theorem.
