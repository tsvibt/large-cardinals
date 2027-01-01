# Ramsey lengths in stages: a finite form

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01. Made from [Two Ramsey lengths](README.md), whose section 11, item 1, asks for this. The idea of stages is taken from [Greedy Words](../../unf/copying-jumps/Vopenka-greedy-words.md#1-the-finite-question), by OpenAI Codex. Wording clarified the same day by a separate job of the same model, after two reports; see [section 8](#8-changes-after-review). Not peer reviewed.

Status: **checked by a second reader**: Theorem 1, Theorem 2, Proposition 3, Remark 4 and the complexity claims of section 3. Theorem 2 rests on Theorems 1 and 2 and Corollary 3 of the source note, which the readers did not check again. Both readers read the whole first text and found that it holds as written. The clarifications of section 8 were made afterwards and no reader has seen them in place. The writer, both readers and the job that made the changes are the same model (claude-opus-5-6), so these readings are not independent. No reader of another vendor has seen the note.

Reports: [summary](../../../reviews/ramsey-lengths-finite-form/summary.md), [a](../../../reviews/ramsey-lengths-finite-form/review-a.md), [b](../../../reviews/ramsey-lengths-finite-form/review-b.md).

Depends on: [Two Ramsey lengths](README.md), Theorem 1 and Corollary 3, for one arrow of Theorem 2 and for its consequences; Lemma 1 (a), (b) of that note and steps (i), (ii) of the [note on greedy kernels](../../vopenka/greedy-kernels/README.md#4-what-the-greedy-rule-gives) for the rest. All of these are checked by a second reader of the same model as the writer.

**In short.** The statement $\mathsf{RL}_m$ asks for one countable order with a countable family of relations in which $m+1$ lengths have the Ramsey property. Here it is replaced by a statement about finite orders, $\mathsf{FRL}_m$. A finite list of rules is given. Rule by rule one makes a greedy set of words, and then functions whose values are homogeneous for that set. Every demand on a finite set of letters is answered one stage later. As written the statement is $\Pi^0_2$. With an explicit size bound it is $\Pi^0_1$. Over ZFC it is equivalent to $\mathsf{RL}_m$. So three lengths, $\mathsf{FRL}_2$, give the consistency of ZFC with a weakly compact cardinal. The infinite family is gone, but the finite list of rules does its work. I still count the statement as a **model-fragment construction**.

## 1. The finite statement

Fix $m\ge1$. Words are compared **lexicographically**: the first place where they differ decides.

**Rules.** Let $d\ge3$ and $N\ge1$. A **list of rules** is $\theta_1,\dots,\theta_N$. Each $\theta_j(w,v)$ is a Boolean combination of conditions on the letters of two words $w,v$ of length $d$. The allowed conditions are, with $i<j$ and $1\le r\le m+1$:

* $a<b$;
* $(a_1,\dots,a_d)\in K_i$;
* $F_{i,r}(a_1,\dots,a_{d-1})=b$, which counts as false if the left side is undefined.

Here $a,b,a_1,\dots$ are any letters of $w$ and $v$, repetitions allowed. So rule $j$ may speak of the sets and functions of earlier rounds only. Read $\theta_j(w,v)$ as "$w$ points to $v$".

> **$\mathsf{FRL}_m$.** For every $d\ge3$, every list of rules $\theta_1,\dots,\theta_N$ on words of length $d$ and every $n\ge1$ there are
>
> * finite linearly ordered sets $X_0\subseteq X_1\subseteq\dots\subseteq X_n$, and letters $c_1<\dots<c_m$ in $X_0$ with at least three letters of $X_0$ below $c_1$. Write $I_r=\{x\in X_n:x<c_r\}$ for $r\le m$, and $I_{m+1}=X_n$;
> * for each $j\le N$ a set of words $K_j\subseteq X_n^d$ and, for each $r\le m+1$, a partial function $F_{j,r}:X_n^{d-2}\times I_r\to I_r$,
>
> such that for all $j\le N$, $r\le m+1$ and $i<n$:
>
> 1. **Greedy.** A word $w\in X_i^d$ is **not** in $K_j$ if and only if it points, by $\theta_j$, to some earlier word $v<w$ with $v\in K_j$ and all letters of $v$ in $X_{i+1}$.
> 2. **Ramsey.** For $q\in X_i^{d-2}$ and $x\in X_i\cap I_r$ the value $F_{j,r}(q,x)$ is defined and lies in $X_{i+1}$. For every $q\in X_n^{d-2}$ the partial function $f=F_{j,r}(q,\cdot)$ is strictly increasing, and "$(q,f(x),f(y))\in K_j$" has the same truth value for all $x<y$ at which $f$ is defined.

In words: scan the words in order, and drop a word if it points to an earlier kept word. Then, for each fixed beginning $q$, the kept words $(q,x,y)$ color the pairs $x<y$. In each of the $m+1$ initial segments one wants an increasing copy of the segment on which the color is constant. Nothing has to be finished: what stage $i$ asks for may appear at stage $i+1$.

**Order of choice.** The rules and the number $n$ are given first. The finite sets and the cuts may depend on all of them.

**One number instead of three.** It is enough to ask for $k$ rules on words of length $k$ and $k$ stages, for every $k\ge3$. Smaller cases follow: add rules that are never true, drop later stages and keep only the letters of the last stage that is left (section 3), and lengthen words as in step 2 of section 4.

## 2. A worked case

Take $m=1$, $d=3$ and two rules. Write words as $(p,x,y)$.

* $\theta_1$: $(p,x,y)$ points to $(p',x',y')$ if $p=p'$ and $y=y'$.
* $\theta_2$: the same, and moreover $F_{1,2}(p,x')=x$.

Use letters $0,1,2,\dots$ and above them $c,c+1,\dots$, with the cut $c_1=c$.

*Round 1.* For fixed $p,y$ the first word is $(p,0,y)$. It is kept, and every other one points to it. So $K_1=\{(p,x,y):x=0\}$. The identity is not homogeneous, since the pairs $(0,1)$ and $(1,2)$ get different colors. The shift $F_{1,r}(p,x)=x+1$ works in both segments, where $(c+k)+1=c+(k+1)$.

*Round 2.* Now $(p,x,y)$ points to $(p,x-1,y)$ if $x$ has a predecessor. So kept and dropped alternate: $0$ kept, $1$ dropped, $2$ kept, and the same from $c$ on. $K_2$ consists of the words whose middle letter is $k$ or $c+k$ with $k$ even. The shift fails for this set. Doubling works: $F_{2,r}(p,k)=2k$ and $F_{2,r}(p,c+k)=c+2k$.

*Stages.* Let $X_0=\{0,1,2,c\}$. From $a$ letters $0,\dots,a-1$ one needs at the next stage the letters up to $\max(a,2a-2)$, and the same after $c$. So the numbers of letters below and from $c$ on are
$$
3+1,\quad 5+2,\quad 9+3,\quad 17+5,\ \dots
$$
The script [ramsey_lengths_finite_form.py](ramsey_lengths_finite_form.py) tests every clause on every word for this one list and $n=1,2,3$. It also changes one thing in the structure with $n=2$, in seven ways. It printed:

```
n=1: stage sizes [4, 7], result: all clauses hold
n=2: stage sizes [4, 7, 12], result: all clauses hold
n=3: stage sizes [4, 7, 12, 22], result: all clauses hold
damaged structures (n=2):
  drop a kept word in round 1: clause 1, round 1, stage 0
  keep a blocked word in round 1: clause 1, round 1, stage 0
  keep a blocked word in round 2: clause 1, round 2, stage 0
  round 1 uses the identity: clause 2 (one color), round 1
  round 2 uses the shift: clause 2 (one color), round 2
  a value is missing: clause 2 (stage), round 2
  a value leaves the segment: clause 2 (stage), round 2
```

These two rules need no large cardinal. The case shows how the statement is read, and nothing about its strength.

## 3. Complexity

**As written: $\Pi^0_2$.** For all $d$, rules and $n$ there is a finite object that passes a finite check.

**With a bound: $\Pi^0_1$.** Put
$$
s_0=m+3,\qquad s_{i+1}=s_i+N d\,s_i^{\,d}+N(m+1)\,s_i^{\,d-1}.
$$

> **Lemma (thinning).** If there is a witness for $d$, $\theta_1,\dots,\theta_N$, $n$, there is one with $|X_i|\le s_i$ for all $i\le n$.

*Proof.* Let $Y_0$ consist of the cuts and three letters of $X_0$ below $c_1$. Given $Y_i\subseteq X_i$ with $i<n$, form $Y_{i+1}$ as follows. Keep $Y_i$. For each $j$ and each $w\in Y_i^d\setminus K_j$ add the letters of one word $v$ as in clause 1; they lie in $X_{i+1}$. For all $j,r$, all $q\in Y_i^{d-2}$ and $x\in Y_i\cap I_r$ add $F_{j,r}(q,x)$, which is in $X_{i+1}$ by clause 2. So $Y_{i+1}\subseteq X_{i+1}$ and the bound holds. Restrict the order, the sets $K_j$ and the graphs of the $F_{j,r}$ to $Y_n$. The rules have no quantifiers, so $\theta_j(w,v)$ keeps its truth value for words over $Y_n$. Clause 1: if $w\in Y_i^d$ is not in $K_j$, a suitable $v$ was added. If it points to an earlier kept $v$ over $Y_{i+1}\subseteq X_{i+1}$, it is not in $K_j$ by the old clause. Clause 2: the values were added, and the rest is inherited by parts of a function. ∎

The sizes $s_n$ are at most doubly exponential in $n$, for fixed $d,N,m$. So elementary arithmetic (EFA) is enough for the lemma, and EFA proves that $\mathsf{FRL}_m$ is equivalent to the $\Pi^0_1$ sentence in which $|X_i|\le s_i$ is required. One can take $X_n$ to be a set of numbers below $s_n$.

**Notation.** From now on, $\mathsf{FRL}_m$ may be read in either form.

## 4. The theorems

Here $W_m$, $M_m$, $T_m$ and $\mathrm{Rec}_d$, $\mathrm{Ram}$ are as in [section 3 of the source](README.md#3-the-theorems). $W_m$ is the theory GBC of sets and classes with all greedy recursions on $\mathrm{Ord}^d$, with a homogeneous increasing class function for each class of pairs of ordinals, and with $m-1$ weakly compact cardinals. $T_m$ is ZFC with $m$ weakly compact cardinals. $M_m$ is ZFC with $m-1$ weakly compact cardinals and above them an $n$-Mahlo cardinal, for each standard $n$.

> **Theorem 1.** Let $m\ge1$.
> (a) The weak theory $\mathsf{WKL}_0$ of second-order arithmetic proves $\mathsf{FRL}_m\Rightarrow\mathsf{RL}_m$.
> (b) Primitive recursive arithmetic proves $\mathrm{Con}(W_m)\Rightarrow\mathsf{FRL}_m$.

> **Theorem 2 (ZFC).** For every $m\ge1$ the following are equivalent: $\mathsf{FRL}_m$, $\mathsf{RL}_m$, $\mathrm{Con}(W_m)$, $\mathrm{Con}(M_m)$. Hence:
> 1. $\mathsf{FRL}_1$ holds if and only if ZFC with the scheme "there is an $n$-Mahlo cardinal", $n$ standard, is consistent.
> 2. $\mathrm{Con}(T_m)\Rightarrow\mathsf{FRL}_m\Rightarrow\mathrm{Con}(T_{m-1})$, and $T_m$ proves $\mathsf{FRL}_m$. In particular $\mathsf{FRL}_2$ gives the consistency of ZFC with a weakly compact cardinal. If $T_m$ is consistent, ZFC proves the converse of neither implication.
> 3. $\mathsf{FRL}_m$ holds for all $m$ if and only if $\bigcup_mT_m$ is consistent.

*Proof of Theorem 2 from Theorem 1.* $\mathsf{RL}_m\Rightarrow\mathrm{Con}(W_m)$ and $\mathrm{Con}(W_m)\iff\mathrm{Con}(M_m)$ are Theorems 1 and 2 of the source, over ZFC. With Theorem 1 here the circle closes. The list is Corollary 3 of the source with $\mathsf{FRL}_m$ in place of $\mathsf{RL}_m$. All arguments are uniform in $m$. ∎

### Proof of (a): from finite orders to one countable order

**Step 1. One infinite list of rules.** Let now each round $j$ have its own word length $d_j\ge3$. So $K_j$ is a set of words of length $d_j$, the function $F_{j,r}$ has $d_j-1$ arguments, and the rule $\theta_j$ on words of length $d_j$ may use $K_i$ and $F_{i,r}$ for $i<j$. Fix a computable infinite list of pairs $(d_j,\theta_j)$, $j\ge1$, in which every possible rule, of every length $\ge3$ and with symbols from finitely many rounds, occurs at some place later than these rounds. Such a list is built by recursion: at place $j$ take the first pair not yet used that is well formed for the lengths $d_i$, $i<j$, already fixed.

Let Θ be the following theory. It has symbols for $<$, for the cuts $c_1,\dots,c_m$, for sets $U_0,U_1,\dots$, for all $K_j$ and for the graphs of all $F_{j,r}$. Its axioms say: $<$ is a linear order, $U_i\subseteq U_{i+1}$, the cuts are increasing and in $U_0$, three points of $U_0$ lie below $c_1$, and clauses 1 and 2 hold for every $j\ge1$, $r\le m+1$ and $i\ge0$, with $U_i$ for $X_i$. The part of clause 2 that does not mention stages is required for all points.

**Step 2. Each finite part of Θ has a finite model.** Let the part mention rounds up to $N$ and stages up to $n$, where $n\ge1$. Let $d$ be the largest of $d_1,\dots,d_N$. For a word $u=(q,x,y)$ of length $e$ with $3\le e\le d$ let
$$
\hat u=(q,\underbrace{q_1,\dots,q_1}_{d-e},x,y),
$$
where $q_1$ is the first letter. Write $\hat q$ for the part before $x,y$. Lengthening keeps the lexicographic order: if the beginnings $q$ differ, they decide at the same place as before, and if they agree, so do the added letters.

Let $\hat\theta_j(w,v)$ say: $w=\hat u$ and $v=\hat u'$ for some $u,u'$ of length $d_j$, and $\theta_j(u,u')$ holds when each "$a\in K_i$" is read as $\hat a\in K_i$ and each $F_{i,r}(q,x)=b$ as $F_{i,r}(\hat q,x)=b$. The letters of $u$ and $u'$ stand in $w$ and $v$, and equality is expressed by $<$. So this is a rule on words of length $d$. Take a witness of $\mathsf{FRL}_m$ for $\hat\theta_1,\dots,\hat\theta_N$ and $n$. In it put $u\in K'_j\iff\hat u\in K_j$ and $F'_{j,r}(q,x)=F_{j,r}(\hat q,x)$. Then $\theta_j$, read with $K'_i,F'_{i,r}$, holds of $u,u'$ exactly when $\hat\theta_j(\hat u,\hat u')$ holds. A word $\hat u$ can point only to words of the form $\hat u'$. Since $\hat u$ and $u$ have the same letters, clause 1 for $K_j$ at $\hat u$ is clause 1 for $K'_j$ at $u$. Clause 2 for $F_{j,r}(\hat q,\cdot)$ is clause 2 for $F'_{j,r}(q,\cdot)$. So the finite part of Θ holds, with $X_i$ for $U_i$.

**Step 3. The countable order.** So no finite part of Θ proves a contradiction. By the completeness theorem, which $\mathsf{WKL}_0$ proves, Θ has a countable model. Let $L$ be the union of the sets $U_0,U_1,\dots$ of this model. (In $\mathsf{WKL}_0$ the union need not exist as a set. Take a one-to-one list of its elements instead, and carry the structure over to the indices. If $L$ should be finite, it is a set and the list is finite. This case is excluded at the end of step 4, and nothing before that uses that $L$ is infinite.) The cuts are in $L$. Then:

> (3.1) For every word $u$ over $L$ of length $d_j$: $u\in K_j$ if and only if there is no $v<u$ over $L$ with $\theta_j(u,v)$ and $v\in K_j$.
>
> (3.2) Let $I_r=\{x\in L:x<c_r\}$ for $r\le m$ and $I_{m+1}=L$. For every $q$ over $L$ of length $d_j-2$, $F_{j,r}(q,\cdot)$ is a strictly increasing function from all of $I_r$ to $I_r$, and "$(q,f(x),f(y))\in K_j$", for $f=F_{j,r}(q,\cdot)$, does not depend on $x<y$ in $I_r$.

For (3.1) let $u$ be over $U_i$. If $u\notin K_j$, clause 1 gives $v$ over $U_{i+1}$. If there is such a $v$ over $L$, choose $i'$ so large that $u,v$ are over $U_{i'}$. Then clause 1 at stage $i'$ gives $u\notin K_j$. (3.2) is clause 2 for all $i$.

**Step 4. The family.** Let $\mathcal F$ be all relations on $L$ that are defined by a Boolean combination of the relations $<$, $K_j$ and $F_{j,r}(\cdot)=\cdot$, with parameters from $L$. This is a countable family, and its tests are its members.

*It is greedily closed.* Let $\theta(p;w,v)$ define a graph on $L^e$, where $p$ is a list of parameters. Add parameters that are not used, so that $p$ has length at least $2$. The rule "$(a,w)$ points to $(b,v)$ if $a=b$ and $\theta(a;w,v)$" is some $\theta_j$. By (3.1) the set $\{w:(p,w)\in K_j\}$ is a greedy kernel of the given graph, since $(p,v)<(p,w)$ exactly when $v<w$. It belongs to $\mathcal F$.

*$I_1,\dots,I_{m+1}$ are Ramsey lengths.* Let $R(x,y)$ be a test, defined by $\rho(p;x,y)$. Consider words $(a,b,p,x,y)$ and the rule
$$
(a,b,p,x,y)\ \text{points to}\ (a,a,p,x,y)\quad\text{if } a<b\text{ and }\rho(p;x,y),
$$
and to nothing else. It is some $\theta_j$. Words whose first two letters are equal point to nothing, so they are kept. If $a<b$, then $(a,a,p,x,y)$ is an earlier kept word. So $(a,b,p,x,y)\in K_j$ exactly when $\rho(p;x,y)$ is false. Fix $a<b$ in $L$ and let $f=F_{j,r}((a,b,p),\cdot)$. By (3.2) $f:I_r\to I_r$ is strictly increasing, and $\neg R(f(x),f(y))$, hence $R(f(x),f(y))$, does not depend on $x<y$ in $I_r$. The graph of $f$ is in $\mathcal F$. Each $I_r$ has at least three points.

*$L$ is infinite.* Lemma 1 (b) of the source says that a Ramsey length has no last point. Its proof uses only greedy closure and the Ramsey property of that segment. So $I_1$ has no last point.

The segments $I_1,\dots,I_m$ are $m$ different proper initial segments. So $\mathsf{RL}_m$ holds. ∎

### Proof of (b): from $W_m$ to finite orders

**Step 5. $W_m$ proves each instance.** Let $d$, $\theta_1,\dots,\theta_N$ and $n$ be given. Argue in $W_m$. Let $c_1=\omega$, and let $c_2<\dots<c_m$ be weakly compact cardinals. Put $I_r=c_r$ for $r\le m$ and $I_{m+1}=\mathrm{Ord}$. For $j=1,\dots,N$ in turn I define classes $K_j\subseteq\mathrm{Ord}^d$ and $F_{j,r}$ that satisfy (3.1) and (3.2) with Ord for $L$ and $d$ for $d_j$.

$K_j$ is the greedy kernel of the class graph $\theta_j$, by $\mathrm{Rec}_d$.

*$F_{j,r}$ for $r\le m$.* For each $q\in\mathrm{Ord}^{d-2}$ the coloring of pairs $x<y$ below $c_r$ by "$(q,x,y)\in K_j$" is a set. It has a homogeneous set of size $c_r$, by Ramsey's theorem or by weak compactness. Listed in increasing order, this is a strictly increasing function from $c_r$ to $c_r$. Let $F_{j,r}(q,\cdot)$ be the first such function in the global well-order.

*$F_{j,m+1}$.* One class has to serve all $q$ at once. Fix a definable bijection $\pi$ from $\mathrm{Ord}^{d-2}\times\mathrm{Ord}$ to Ord. For $y\in\mathrm{Ord}$ let $r_y$ be the set of all $\pi(q,x)$ with $x<y$, all entries of $q$ below $y$, and $(q,x,y)\in K_j$. Color $y<y'$ "up" if $r_y=r_{y'}$ or the least element of their difference is in $r_{y'}$, and "down" otherwise. By Ram there is a strictly increasing class function $g:\mathrm{Ord}\to\mathrm{Ord}$ such that all pairs $g(\xi)<g(\xi')$ have the same color.

> Claim. For every ordinal δ there is $s$ such that all $r_{g(\xi)}$ with $\xi\ge s$ have the same intersection with δ.

By induction on δ, which is allowed since the claim has only quantifiers over sets. Let $s(\delta')$ be the least such $s$ for $\delta'<\delta$. For $\delta=0$ there is nothing to show. For a limit δ take the supremum of the $s(\delta')$, by Replacement. Let $\delta=\delta'+1$ and $\xi<\xi'$ with $\xi\ge s(\delta')$. The sets $r_{g(\xi)}$ and $r_{g(\xi')}$ agree below $\delta'$. So if exactly one of them contains $\delta'$, this is their least difference. If the color is up, it must be the second one, so $\delta'$ can enter but never leave. If the color is down, $\delta'$ can leave but never enter. So from some point on nothing changes. This proves the claim.

Let $B$ be the class of all $(q,x)$ such that $(q,x,g(\xi))\in K_j$ for all large ξ. By the claim, and since $g(\xi)\ge\xi$:

> (5.1) For every $q$ and every ordinal δ there are arbitrarily large ordinals $y$ such that for all $x<\delta$: $(q,x,y)\in K_j\iff(q,x)\in B$.

Indeed the codes $\pi(q,x)$ with $x<\delta$ have a common bound, by Replacement. Take $y=g(\xi)$ for ξ large enough for this bound, and above δ and the entries of $q$.

For each $q$ define by recursion $h_q(\xi)$ as the least $y$ above all $h_q(\xi')$, $\xi'<\xi$, such that $(q,h_q(\xi'),y)\in K_j\iff(q,h_q(\xi'))\in B$ for all $\xi'<\xi$. It exists by (5.1). Of the two classes of values $z=h_q(\xi)$ with $(q,z)\in B$ and with $(q,z)\notin B$ at least one is unbounded. Take the first if it is unbounded, otherwise the second, and let $F_{j,m+1}(q,\cdot)$ list it in increasing order. For $x<y$ the truth value of $(q,F_{j,m+1}(q,x),F_{j,m+1}(q,y))\in K_j$ is the chosen one. The definition is uniform in $q$ and quantifies over sets only. So $F_{j,m+1}$ is a class.

*Stages.* Let $X_0=\{0,1,2,c_1,\dots,c_m\}$. Let $X_{i+1}$ be $X_i$ together with the letters of the least $v\in K_j$, $v<w$, with $\theta_j(w,v)$, for each $j$ and each $w\in X_i^d\setminus K_j$, and with the values $F_{j,r}(q,x)$ for all $j,r$, $q\in X_i^{d-2}$, $x\in X_i\cap I_r$. These sets are finite. Restrict all $K_j$ and the graphs of all $F_{j,r}$ to $X_n$. The rules have no quantifiers, so their truth values over $X_n$ do not change, and clauses 1 and 2 hold, as in the proof of the thinning lemma. Also $|X_i|\le s_i$.

**Step 6. Conclusion.** Step 5 describes, for given $d$, $\theta_1,\dots,\theta_N$, $n$, a proof in $W_m$ of the sentence "there is a witness with $|X_i|\le s_i$". This proof is found from the data by a primitive recursive function. Suppose the sentence is false for some data. This is a finite computation, so $W_m$ proves that it is false. Then $W_m$ is inconsistent. ∎

## 5. Why there are rounds

It is tempting to drop the rounds: let one rule speak of the very functions that it is colored by. That is too much.

> **Proposition 3 ($\mathsf{WKL}_0$).** Let $\mathsf{FRL}^*_m$ be $\mathsf{FRL}_m$ with the change that $\theta_j$ may also use the functions $F_{j,r}$ of its own round. Then $\mathsf{FRL}^*_m$ is false for every $m\ge1$.

*Proof.* Suppose it is true. Steps 1 to 4 go through with the larger supply of rules. The list of step 1 now also contains the rules $\theta_j$ that name the functions $F_{j,r}$ of their own round $j$, and in step 2 these symbols are read at $\hat q$, like those of earlier rounds. They give $L$ and a greedily closed $\mathcal F$ with (3.1) and (3.2), and $L$ is infinite. On words $(a,b,x,y)$ take the rule
$$
(a,b,x,y)\text{ points to }(a,a,x,y)\text{ if } a<b\text{ and }\big(F(a,b,x)=y\ \text{ or }\ (F(a,b,x)=x\text{ and }x=a)\big),
$$
where $F=F_{j,m+1}$ is the function of the same round $j$. Let $\rho(x,y)$ be the condition in the large bracket. As in step 4, for $a<b$ the word $(a,b,x,y)$ is kept exactly when $\rho(x,y)$ is false. Let $a$ be the least point of $L$, which exists by step (ii) of the note on greedy kernels. Let $b>a$, and $f=F(a,b,\cdot):L\to L$. So $\rho(f(x),f(y))$ does not depend on $x<y$. By Lemma 1 (a) of the source, which uses only greedy closure and that the graph of $f$ is in $\mathcal F$, $f(x)\ge x$ for all $x$.

Let $f$ be the identity. Take $a<x<y$. Then $\rho(a,y)$ is true, and $\rho(x,y)$ is false. This is a contradiction.

Otherwise let $f(z)>z$, and write $z_1=f(z)$, $z_2=f(z_1)$, $z_3=f(z_2)$. As $f$ is strictly increasing, $z<z_1<z_2<z_3$. The pairs $(z,z_1)$ and $(z,z_2)$ go to $(z_1,z_2)$ and $(z_1,z_3)$. Now $\rho(z_1,z_2)$ is true, since $f(z_1)=z_2$. And $\rho(z_1,z_3)$ is false, since $f(z_1)=z_2$ is neither $z_3$ nor $z_1$. This is again a contradiction. ∎

So a rule cannot be allowed to use the functions of its own round freely. This does not exclude a single scan with some restricted kind of self-reference, as in Greedy Words.

**Remark 4. Functions, not sets.** In clause 2 one could ask for less: a homogeneous set that is unbounded in $I_r$, with a next member one stage later, and not an increasing copy of $I_r$. Then ZFC proves the statement for every $m$. Take the order $\omega\cdot(m+1)$ with cuts $\omega\cdot r$. Kernels exist because the order is well-founded. In each segment there is an unbounded homogeneous set inside its last copy of ω, by Ramsey's theorem. Choose one for each $j$, $r$, $q$, round by round, and form the stages as in step 5. So the strength lies in the demand that $f$ carries the whole segment into itself in increasing order.

## 6. Judgement by the criteria

Against the [criteria](../../../method/criteria.md).

| criterion | verdict |
|---|---|
| 1, simple to ask | Better than $\mathsf{RL}_m$ in that there is no family. Still two paragraphs: rules, rounds, stages, two clauses. Each clause is short. |
| 3, really finite | Yes. |
| 4, not a model in disguise | Fails. A longer list of rules computes more first-order definitions and recursions, and step 4 shows how directly. Mark: **model-fragment construction**. |
| 5, few and natural rules | Two natural clauses, the greedy scan and Ramsey's theorem for pairs. The free list of rules is the unnatural part. |
| 6, quantifiers | $\Pi^0_2$ as written, $\Pi^0_1$ with the bound. |
| 10, strength from the cardinal's own ability | Good: the partition property is used as it stands. |
| 13, lower bound | Exact, over ZFC (Theorem 2). |
| 15, new | No literature was searched for this note. What the [source](README.md#10-what-collapses-and-why) says about precedents applies here too. |

**Compared with [Greedy Words](../../../principles/gw.md).** There one scan serves for everything and there are no rounds. The moving maps have bounded domains and are listed in the order itself. Here the functions are defined on whole segments, the topmost one included, and Proposition 3 shows that a round may not refer to its own functions.

## 7. What is not shown

1. **The whole equivalence over a weak theory.** Over $\mathsf{WKL}_0$ this note proves $\mathrm{Con}(W_m)\Rightarrow\mathsf{FRL}_m\Rightarrow\mathsf{RL}_m$. The remaining arrow $\mathsf{RL}_m\Rightarrow\mathrm{Con}(W_m)$ is taken from the source, where it is proved over ZFC. So the implication from the infinite form to the finite form is proved here over ZFC only. Much less should do. I did not check this.
2. **No direct proof from the infinite form to the finite form.** In $\mathsf{RL}_m$ the function $f$ may depend on the parameter $q$ in any way. In $\mathsf{FRL}_m$ one function $F_{j,r}(q,x)$ serves all $q$. The proof passes through a model of $W_m$ to get this uniformity.
3. **No single rule.** $\mathsf{FRL}_m$ speaks of all lists. Is there one short rule, used again in every round, that is enough? This is the smallest question whose answer would make the statement much simpler. It is open here.
4. **Small lists.** How strong is $\mathsf{FRL}_m$ for a fixed number $N$ of rounds, with $d$ and $n$ free? Nothing is claimed.
5. **Not free of the disguise.** The source asks for a form with no family of relations in it. This is answered only to the letter. The family is replaced by a finite list of rules, and the strength still comes from letting that list grow.
6. **The script** checks one list of two easy rules for three values of $n$. It is no evidence for the theorems.
7. **Steps to read first.** The uniform choice of $F_{j,m+1}$ in step 5. The lengthening of words in step 2. In step 4, that the function of the same round answers every test $R$.

## 8. Changes after review

2027-01-01. Both reports say "holds as written" and name no gap and no false step. No statement of a theorem, and no step of a proof, was changed or withdrawn. The letter and number give the report and the finding.

1. **$L$ might be finite in step 3** (a1, b3). A sentence now says that this does no harm and where the case is excluded. Lemma 1 (b) of the source gives that $I_1$ has no last point, and its proof does not use that $L$ is infinite.
2. **The list of rules in Proposition 3** (a2, b2). A sentence now says that the list contains rules naming the functions of their own round, and how step 2 reads them.
3. **What counts as a possible rule in step 1** (a3). This depends on the lengths already fixed. The text now says that the list is built by recursion.
4. **"So some order of rounds is needed"** (b1). This sentence after Proposition 3 said more than the proposition shows, and is withdrawn. The new sentence says only that free use of the functions of the same round is impossible. Nothing depended on the old one.
5. **A weaker theory for Proposition 3** (a4). Report a remarks that primitive recursive arithmetic should prove it too, by a conservation theorem that the reader took on trust. This is not claimed here.
