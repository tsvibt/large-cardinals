# Comparing words by their largest letter first: a finite reduction to Local Partial Swaps

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from the pages named under "Depends on". Wording revised the same day by Claude (claude-opus-5-6), in a separate job, after two reports (section 9). Not peer reviewed.

Status: checked by a second reader: Lemmas 1 to 4 and Theorem A, for both orders of the words. Also checked by a second reader, but assuming Theorem 4 and Proposition 3 of the two source notes and the published results behind them: the corollary. Two readers, both the same model as the writer (Claude, claude-opus-5-6), found that these parts hold as written. They are not independent, and no reader from another vendor has read the note. Nothing is Lean-checked.
Report: [review-a.md](../../../reviews/largest-first-implies-r/review-a.md) and [review-b.md](../../../reviews/largest-first-implies-r/review-b.md), with a [summary](../../../reviews/largest-first-implies-r/summary.md). Only wording was changed after the two readings (section 9).

Note by Claude (claude-opus-5-6), 2027-01-01: the corollary rests on Theorem 4 of [One request at a time](README.md), which is again a draft, and so is a **draft** again. Theorem A uses no other result and keeps its status.

Depends on:

* [One interval and full words](one-interval-full-words.md): the definitions of $P_1$ (its section 1) and $P_1^{\max}$ (its section 8), and its Proposition 3. Proposition 3 is used only in the corollary.
* [One request at a time](README.md): the definition of R (its section 2), the size count in the proof of its Theorem 2, and its Theorem 4. Theorem 4 is used only in the corollary.

Theorem A itself uses no other result.

## 1. What is shown

The note on one interval and full words leaves one question open: does $P_1^{\max}$ imply R over ZFC? It has a sketch of an argument through models of set theory. Here is a direct and finite answer.

All three principles below ask for a finite chain $A$ with matchings, stages $X_0\subseteq\dots\subseteq X_n=A$ and a greedily chosen set $K$ of words of length $d$. They differ in the words.

* In **R** only *local* words are allowed: the first letter is a largest one. They are compared lexicographically. The matchings of rule 2 are increasing, and there is a bound $q_l$ on the size of stage $l$.
* In **$P_1^{\max}$** all words are allowed. They are compared first by their largest letter, and lexicographically if the largest letters are equal. Increasing matchings are not demanded.
* In **$P_1$** all words are allowed, and they are compared lexicographically.

> **Theorem A.** Let $n\ge3$, $d\ge2$ and a set $F$ of ordered triples of distinct positions in $[2d]$ be given. Put $h=\max(10,|F|+4)$ and $n'=h+n+3$. There are $d'$ and a set $G$ of ordered triples of distinct positions in $[2d']$, computed from $d$ and $F$ alone, such that every witness of $P_1^{\max}$ for $(n',d',G)$ contains a witness of R for $(n,d,F)$, including the size bound. The same is true for every witness of $P_1$ for $(n',d',G)$.

So $P_1^{\max}$ implies R and $P_1$ implies R. The proof handles only finite sets. It uses no set theory beyond that, and no consistency statement. "Contains" means: the chain of the new witness is a subset of the old chain with the matchings restricted, and its greedy set is read off from the old one by the coding of section 2.

> **Corollary (assuming the published results cited in the two source notes).** Over ZFC, $P_1^{\max}$, R and $\operatorname{Con}(T_{\rm rem})$ are equivalent. Here $T_{\rm rem}$ is ZFC with the axioms "there are at least $r$ remarkable cardinals", one for each standard $r$. So if ZFC is consistent, it does not prove $P_1^{\max}$.

*Proof of the corollary.* $P_1^{\max}$ implies R by Theorem A. R implies $\operatorname{Con}(T_{\rm rem})$ by Theorem 4 of the source note, and that implies $P_1^{\max}$ by Proposition 3. If ZFC proved $P_1^{\max}$, it would prove $\operatorname{Con}(T_{\rm rem})$, hence its own consistency. $\square$

**The idea.** Local words are compared in the same way in all three principles: for a local word the largest letter is the first one. The danger is that a greedy rule for *all* words lets a word that is not local reject a local one. We code a local word $w$ by a longer word. The longer words are built so that each one that is not a proper code is itself rejected, by a word that is always kept. "Not local" can be seen in one comparison: if $w_i>w_1$, then writing $w_1$ in a slot where $w_i$ stood gives an earlier word.

## 2. The coding

### 2.1 Notation

Fix $d$ and $F$. Let $r=|F|$, and $h=\max(10,r+4)$.

For letters $x,y,z$ let $D(x,y,z)$ mean "two of the three letters are equal, or $x$ swaps $y$ and $z$". So two words are neighbors for $F$ when, with the later word written before the earlier one, every triple of $F$ satisfies $D$. Since $x$ names a matching, which is a set of unordered pairs, $D(x,y,z)$ does not change if $y$ and $z$ are exchanged. Put
$$U(x,y,z)=D(x,y,z)\wedge D(y,x,z).$$
$U(x,y,z)$ holds exactly when two of the three letters are equal. A letter moves only letters below it. So if they are distinct, $x$ would move $y$, so $y<x$, and $y$ would move $x$, so $x<y$.

**Layout.** A word of length $d'$ is a *head* followed by a *suffix*. The head has these $3d+h+1$ slots in this order:

| slots | number | content |
|---|---|---|
| $w_1,\dots,w_d$ | $d$ | a word of length $d$ |
| tags | $h$ | the fixed letters $\tau_1<\dots<\tau_h$ |
| gate | 1 | a tag that says which question is asked |
| $y_1,\dots,y_d$ | $d$ | a second word |
| $c_2,\dots,c_d$ | $d-1$ | test slots |
| flag | 1 | $\tau_1$ or $\tau_2$ |

The gates are, in increasing order,
$$\text{end}=\tau_1,\quad \alpha_1=\tau_2,\ \dots,\ \alpha_r=\tau_{r+1},\quad \mathsf m=\tau_{r+2},\quad \mathsf e=\tau_{r+3},\quad \mathsf{lo}=\tau_{r+4}.$$
Gate $\alpha_k$ belongs to the $k$-th triple $T_k$ of $F$.

### 2.2 Transitions

A *transition* leads from a source head to a target head. It is a finite conjunction of atoms of two kinds: "this slot of the source equals this slot of the target", and "$D$ holds for the letters in these three slots of the target". **All transitions** demand that the source has flag $\tau_1$ and that the tag slots of the target equal those of the source. The other demands are in the table. Here $w,y,c$ are the source entries, and the columns say what stands in the target.

| name | gate of the source | gate | $w$ | $y$ | $c_i$ | flag | further condition |
|---|---|---|---|---|---|---|---|
| test $C_i$, $2\le i\le d$ | any | the same | $w$ | $y$ | $c_i$ is replaced by $w_1$, the other $c_k$ stay | $\tau_2$ | |
| check $k\le r$ | $\alpha_k$ | end | $w$ | $y$ | $w_i$ | $\tau_1$ | $D$ holds at $T_k$, read on the $2d$ target slots $w,y$ |
| call | $\mathsf m$ | $\mathsf{lo}$ | $y$ | all $\tau_1$ | $y_i$ | $\tau_1$ | |
| split | $\mathsf e$ | $\mathsf m$, or one $\alpha_k$ ($r+1$ transitions) | $w$ | $y$ | $w_i$ | $\tau_1$ | |
| guess | $\mathsf{lo}$ | $\mathsf e$ | $w$ | **free** | $w_i$ | $\tau_1$ | |

"Free" means that there is no atom for these slots. A control letter of the source (gate or flag) is compared with the target's copy of the tag. A tag or a letter written into the target is compared with the source slot that holds it. So every equality atom joins a source slot to a target slot. There are $k_0=d+2+2r\ge4$ transitions.

*Every transition changes the head:* a test changes the flag, and every other transition changes the gate.

### 2.3 From transitions to triples

All triples of $G$ must hold at once. So "some transition is true" has to be expressed by a conjunction of $D$'s. This uses auxiliary letters in the suffix of the target. The device is that of the two source notes. What matters here is which letters it needs.

* *Links.* Let $e_0$ and $e_{k_0}$ be the source slots of $\tau_1$ and $\tau_2$. Let $e_1,\dots,e_{k_0-1}$ be suffix slots of the target. The *link* of transition $c$ is the equality $e_{c-1}=e_c$.
* *"$x=y$ or link $c$"*, for an equality atom of transition $c$ with $x$ in the source and $y$ in the target. Write $z=e_{c-1}$ and $v=e_c$. For each of the five pairs $(p,q)=(\tau_1,\tau_2),(\tau_3,\tau_4),\dots,(\tau_9,\tau_{10})$ of source tag slots take three new suffix slots $b,t,u$ of the target and demand
  $$U(p,q,b),\quad U(x,y,t),\quad U(z,v,u),\quad U(t,p,b),\quad U(u,q,b).$$
* *"$D(x,y,z)$ or link $c$"*, for a $D$-atom of transition $c$. Take a new suffix slot $z'$, demand $D(x,y,z')$, and demand "$z'=z$ or link $c$" by the last item, with $z$ as the target letter.

$G$ is the set of all these triples. In each of them the three positions are distinct. No triple mentions the suffix of the source. Let $d'$ be the length of a word with the suffix slots that were introduced.

**Lemma 1.** Let $x$ be a word of length $d'$ whose tag slots hold letters $\tau_1<\dots<\tau_h$, and let $k$ be a head.

1. If some transition is true from the head of $x$ to $k$, there is a suffix $s$, *all of whose letters occur in $k$*, such that the pair ($x$ written first, $ks$ second) satisfies all triples of $G$.
2. If ($x$, $ks$) satisfies all triples of $G$ for some suffix $s$, then some transition is true from the head of $x$ to $k$.

*Proof.* (1) Let transition $c$ be true. Then all tags occur in $k$. Put $e_1=\dots=e_{c-1}=\tau_1$ and $e_c=\dots=e_{k_0-1}=\tau_2$. All links hold except that of $c$.

* For an equality atom of $c$ we have $x=y$. Take $(b,t,u)=(q,p,z)$. The five demands are $U(p,q,q)$, $U(x,x,p)$, $U(z,v,z)$, $U(p,p,q)$, $U(z,q,q)$, and all are true.
* For an equality atom of another transition we have $z=v$. Take $(b,t,u)=(p,y,q)$. The demands are $U(p,q,p)$, $U(x,y,y)$, $U(z,z,q)$, $U(y,p,p)$, $U(q,q,p)$, and all are true.
* For a $D$-atom of $c$ take $z'=z$. For a $D$-atom of another transition take $z'=y$, where $y$ is its second letter. In both cases $D(x,y,z')$ holds, and "$z'=z$ or the link" is treated as above.

The letters used are tags, letters of target slots, and link letters, which are tags.

(2) First let $x\ne y$ and $z\neq v$ in an equality gadget. One of the five pairs $(p,q)$ contains none of the letters $x,y,z,v$. For this pair $b\in\{p,q\}$, $t\in\{x,y\}$ and $u\in\{z,v\}$. So $t$ and $u$ are not in $\{p,q\}$. Now $U(t,p,b)$ gives $b=p$, and $U(u,q,b)$ gives $b=q$, which is impossible. So the gadget does force "$x=y$ or the link". In the same way the demands for a $D$-atom force "the atom or the link": if the link fails, then $z'=z$. Now suppose that every transition has a false atom. Then all links hold, and $\tau_1=e_0=e_1=\dots=e_{k_0}=\tau_2$, a contradiction. $\square$

## 3. Reading the greedy set

Take a witness $A',\ X'_0\subseteq\dots\subseteq X'_{n'}=A',\ K'$ of $P_1^{\max}$ for $(n',d',G)$, with largest letters $b'_0<\dots<b'_{n'}$. In this section "earlier" and "later" refer to the order with the largest letter first. Let
$$\tau_i=b'_{i-1}\qquad(1\le i\le h).$$
"Stage $l$" means $X'_l$, and a word over stage $l$ has all its letters in $X'_l$. We only use $l\ge h$, so the tags are in $X'_l$. All words below have these tags in their tag slots. We use the greedy rule in this form, for $l<n'$:

> a word over $X'_l$ is in $K'$ exactly when it has no earlier neighbor in $K'$ over $X'_{l+1}$.

By Lemma 1, a word $v$ with $v$ earlier than $x$ can be a neighbor of $x$ only if a transition is true from the head of $x$ to the head of $v$.

**Lemma 2.** Let $h\le l<n'$. A word over $X'_l$ with flag $\tau_2$ is in $K'$.

*Proof.* No transition is true from it, since $\tau_2\ne\tau_1$. So it has no earlier neighbor. $\square$

**Well-formed and good.** A head is *well formed* if its tags are $\tau_1,\dots,\tau_h$, its gate is one of the gates of section 2.1, its flag is $\tau_1$, and $c_i=w_i$ for $2\le i\le d$. Targets of all transitions from well-formed heads, except the tests, are well formed. For a word $w$ of length $d$ let $M(w)=\max(w_1,\tau_h)$. A word with a well-formed head is *good* if $w$ is local and **all** letters of the word, including $y$ and the suffix, are at most $M(w)$. So the largest letter of a good word is $M(w)$.

**Lemma 3 (bad words are rejected).** Let $h\le l<n'$. Let $x$ be a word over $X'_l$ with a well-formed head and $y=(\tau_1,\dots,\tau_1)$. If $x$ is not good, then $x\notin K'$.

*Proof.* *First case: $w$ is not local.* Say $w_i>w_1$. Test $C_i$ gives a target with the same letters in the slots $w$, tags, gate, $y$ and $c_k$ for $k<i$, and with $w_1$ in place of $c_i=w_i$. By Lemma 1 it can be given a suffix with letters of its own head. Its largest letter is at most that of $x$. If it is smaller, the target is earlier. If it is equal, the target is earlier because $w_1<w_i$ at the first place where they differ.

*Second case: $w$ is local.* All letters of the head are at most $M(w)$, so some suffix letter of $x$ is above $M(w)$. Since $d\ge2$, there is the test $C_2$. Its target, with a suffix of letters of its own head, has largest letter $M(w)$. So it is earlier.

In both cases the target is over $X'_l$ and has flag $\tau_2$. By Lemma 2 it is in $K'$. So it rejects $x$. $\square$

**Two remarks on good words.** Let $x$ be a good word over $X'_l$, $h\le l<n'$.

* *(Tests are harmless.)* No target of a test is earlier than $x$. The target contains $w$ and the tags, so its largest letter is at least $M(w)$. If it is equal to $M(w)$, compare the two words lexicographically. At $c_i$ the letter $w_i$ is replaced by $w_1\ge w_i$. If $w_1>w_i$, the target is later. If $w_1=w_i$, then the flag decides, and the target is later.
* *(Only the head counts.)* Let $x$ and $x'$ be good words over $X'_l$ with the same head. Then $x\in K'$ if and only if $x'\in K'$. They have the same largest letter $M(w)$. No triple of $G$ mentions the suffix of the source. And a target has a head different from that of $x$, so the comparison of a target with $x$ depends only on the head of $x$, on $M(w)$, and on the target. So $x$ and $x'$ have the same earlier neighbors.

For a local word $v$ of length $d$ let $\operatorname{code}(v)$ be the good word with $w=v$, gate $\mathsf{lo}$, $y=(\tau_1,\dots,\tau_1)$, $c_i=v_i$, flag $\tau_1$, and a suffix that consists of $\tau_1$ only.

**Lemma 4 (values at the gates).** Let $x$ be a good word over $X'_l$ with entries $w$ and $y$, and $l\ge h$.

1. Gate end, $l\le n'-1$: $x\in K'$.
2. Gate $\alpha_k$, $l\le n'-2$: $x\in K'$ if and only if $D$ fails at $T_k$ for the pair ($w$ first, $y$ second).
3. Gate $\mathsf m$, $l\le n'-2$: $x\notin K'$ if and only if $y$ is local, $y<w$ and $\operatorname{code}(y)\in K'$.
4. Gate $\mathsf e$, $l\le n'-3$: $x\in K'$ if and only if $y$ is local, $y<w$, $\operatorname{code}(y)\in K'$, and $w,y$ are neighbors for $F$.
5. Gate $\mathsf{lo}$, $l\le n'-4$: $x\in K'$ if and only if there is no local $y<w$ over $X'_{l+1}$ that is a neighbor of $w$ for $F$ with $\operatorname{code}(y)\in K'$.

Here $y<w$ is the lexicographic order. On local words it is the order of R, and it agrees with the order of $P_1^{\max}$.

*Proof.* By the first remark, tests may be ignored. In the cases check, split and guess the target has the same $w$ and the same tags as $x$, and a lower gate. So its largest letter is at least $M(w)$. Hence it is earlier than $x$ exactly when all its letters are at most $M(w)$, that is, when it is good. By Lemma 1 a target with a true transition and a given head with letters at most $M(w)$ has a suffix that makes it good. This suffix is over the same stage as $x$ if the head is.

In items 4 and 5, "the earlier targets are the good words with such a head" is short for this: they are those of these good words whose suffix satisfies the triples of $G$. At least one exists for each head, by Lemma 1. Which suffix it has does not matter, since items 2 to 4 give the same answer for every good word with that head.

1. There are no transitions but tests.
2. If $D$ fails at $T_k$, there is no transition but tests. If it holds, there is a good target with gate end, over $X'_l$. It is in $K'$ by item 1, and it rejects $x$.
3. The only transition is the call. Its targets have $y$ in the slots $w$, gate $\mathsf{lo}$, and $\tau_1$ in the slots $y$. By Lemma 3, for stage $l+1\le n'-1$, a target in $K'$ over $X'_{l+1}$ is good, so $y$ is local. Let $y$ be local and consider good targets. Their largest letter is $M(y)$.
   * If $y<w$, then $y_1\le w_1$ and $M(y)\le M(w)$. A good target is earlier, either by its largest letter or lexicographically.
   * If $y=w$, the largest letters agree and the gate $\mathsf{lo}$ is above $\mathsf m$. The target is later.
   * If $y>w$, then $y_1\ge w_1$ and $M(y)\ge M(w)$. The target is later.

   So $x$ is rejected exactly when $y$ is local, $y<w$, and some good target over $X'_{l+1}$ is in $K'$. By the second remark for stage $l+1$ this is so exactly when $\operatorname{code}(y)\in K'$.
4. The earlier targets over $X'_{l+1}$ are the good words with the same $w,y$ and gate $\mathsf m$ or $\alpha_k$. Such words exist for each of these gates. So $x\in K'$ exactly when all of them are outside $K'$. Use items 2 and 3 for stage $l+1\le n'-2$.
5. The earlier targets over $X'_{l+1}$ are the good words with the same $w$, gate $\mathsf e$, and any entries $y$ over $X'_{l+1}$ with letters at most $M(w)$. Such a word exists for each such $y$. By item 4 for stage $l+1\le n'-3$, $x$ is rejected exactly when one of these $y$ is local, $y<w$, is a neighbor of $w$ for $F$, and has $\operatorname{code}(y)\in K'$. All letters of a local $y<w$ are at most $y_1\le w_1\le M(w)$. So the bound on the letters of $y$ excludes none of the words in question. $\square$

Item 4 says "neighbors for $F$" for a pair with $y<w$. So $w$ is the later word and is written first, as the definition demands.

## 4. Proof of Theorem A for $P_1^{\max}$

Recall $n'=h+n+3$. Put
$$X_l=X'_{h+l}\ (0\le l\le n),\qquad A=X_n,\qquad b_l=b'_{h+l},$$
restrict every matching to pairs with both letters in $A$, and let
$$K=\{w\in A^d: w\text{ is local and }\operatorname{code}(w)\in K'\}.$$
All tags are below $b_0$ and belong to $X_0$. We check the rules of R, first without the size bound.

**Swaps.** Let $a,x\in X_l$ with $l<n$. By rule 1 of $P_1^{\max}$ the partner $s_a(x)$ is in $X_{l+1}\subseteq A$. So restriction does not change $s_a(x)$. For three letters of $A$, $D$ is the same before and after restriction.

**Greedy rule.** Let $l<n$ and let $w$ be a local word over $X_l=X'_{h+l}$. Here $h+l\le h+n-1=n'-4$. By item 5 of Lemma 4, $w\in K$ exactly when no local $y<w$ over $X'_{h+l+1}=X_{l+1}$ is a neighbor of $w$ for $F$ and is in $K$. This is rule 1 of R.

**Moves.** Let $0\le i<j<n-1$ and $B=[b_i,b_j]$. Rule 2 of $P_1^{\max}$ for $h+i<h+j<n'-1$ gives a letter $a\in X_{j+1}$ with a moved letter in $X_{j+1}$. We use the same $a$.

* *$a$ still moves something.* Let $q\in D_a\cap X_{j+1}$. Its partner is in $X_{j+2}$, and $j+2\le n$. So $q\in D_a$ after restriction.
* *Pairs.* Let $q\in D_a\cap X_{n-1}$. Every pair of $M_q$ joins a letter of $B$ to a letter above $b_j$.
* *The pairs are increasing.* Let $p,p'\in B\cap D_q$ be letters of $A$. Let $x$ be the word with a well-formed head and $w=(p,p',\dots,p')$, gate end, $y=(\tau_1,\dots,\tau_1)$, $c_i=w_i$, flag $\tau_1$ and a suffix of $\tau_1$ only. It is over $X'_{h+n}$. It is good exactly when $w$ is local, that is, when $p'\le p$. By Lemma 3 and item 1 of Lemma 4,
  $$x\in K'\iff p'\le p .$$
  The letter $q$ does not move the tags, which are below $b_i$. So $s_q(x)$ is the same word for $s_q(p),s_q(p')$. It is over $X'_{h+n+1}$ by rule 1, and $h+n+1\le n'-1$. So in the same way $s_q(x)\in K'\iff s_q(p')\le s_q(p)$. The word $x$ is over $X'_{n'-1}\cap(A'_{<b_i}\cup(B\cap D_q))$. So by rule 2 of $P_1^{\max}$, $x\in K'\iff s_q(x)\in K'$. Hence $p'\le p\iff s_q(p')\le s_q(p)$.
* *Preservation.* Let $w$ be a local word over $X_{n-1}\cap(A_{<b_i}\cup(B\cap D_q))$. Then $s_q(w)$ is over $A$. It is local, because $s_q$ is increasing on the letters of $w$: letters below $b_i$ are fixed, letters of $B\cap D_q$ go above $b_j$, and the last item compares two of these. The tags are fixed, so $s_q(\operatorname{code}(w))=\operatorname{code}(s_q(w))$. All letters of $\operatorname{code}(w)$ are allowed in rule 2 of $P_1^{\max}$. So $w\in K\iff s_q(w)\in K$.
* *One request.* Let $j+1\le l<n-1$, $q\in D_a\cap X_l$ and $x\in B\cap X_l$. Rule 2 of $P_1^{\max}$ for stage $h+l<n'-1$ gives $r'\in D_a\cap X_{l+1}$ with $M_q\subseteq M_{r'}$ and $x\in D_{r'}$. The partner of $r'$ under $a$ and that of $x$ under $r'$ are in $X_{l+2}\subseteq A$. So $r'\in D_a$ and $x\in D_{r'}$ after restriction, and the inclusion remains.

**Size bound.** This is the usual thinning. Put $Y_0=\{b_0\}$. Given $Y_l\subseteq X_l$ with largest letter $b_l$ and $l<n$, let $Y_{l+1}\subseteq X_{l+1}$ consist of

* $Y_l$, and $s_a(x)$ for $a,x\in Y_l$;
* the letters of one earlier neighbor in $K$ over $X_{l+1}$ for each local word over $Y_l$ that is not in $K$;
* if $1\le l<n-1$: for each $i<l$ the letter $a$ found above for the pair $(i,l)$, and one letter of $X_{l+1}$ that it moves;
* if $l<n-1$: for all $i<j<l$, all $q\in Y_l$ moved by the letter $a$ for $(i,j)$, and all $x\in[b_i,b_j]\cap Y_l$, one letter $r'\in X_{l+1}$ as in "One request";
* $b_{l+1}$.

Restrict the matchings and $K$ to $Y_n$. The partners that the checks above need are again present one stage later. A word over $Y_l$ in $K$ has no earlier neighbor in $K$ over $X_{l+1}\supseteq Y_{l+1}$, and for a rejected one a witness was added. Preservation and increasing pairs are inherited by subsets. The count is the one in R: $|Y_{l+1}|\le q_l+1+2n+(1+n^2)q_l^2+d\,q_l^d=q_{l+1}$ and $|Y_0|=1=q_0$. This proves the theorem for $P_1^{\max}$. $\square$

## 5. The same proof for $P_1$

Let $A',X'_l,K'$ be a witness of $P_1$ for $(n',d',G)$, with the same $G$ and $n'$. All words are now compared lexicographically. Call a word with a well-formed head *good* if $w$ is local, with no condition on the other letters. The argument becomes shorter.

* Lemmas 1 and 2 are unchanged. In Lemma 3 only the first case occurs, and the target of $C_i$ is earlier because $w_1<w_i$.
* *Tests are harmless* for good words: at $c_i$ the letter does not decrease, and if it is unchanged the flag increases. *Only the head counts:* a target has a different head, so the comparison depends on the heads only.
* Lemma 4 holds with the same stages. In check, split and guess the gate goes down after equal entries, so every target is earlier and good. In the call the target is earlier exactly when $y<w$: for $y=w$ the gate is higher. In item 5 the word $y$ is free over all of $X'_{l+1}$, and item 4 discards the entries $y$ that are not local or not below $w$.
* Section 4 uses the order only through Lemmas 3 and 4. So it applies as it stands. $\square$

That $P_1$ implies R was known from the source note, but only by comparing consistency statements. Here a witness of one principle is turned into a witness of the other.

## 6. Comparison with the sketch in the source note

The sketch proposed to repair the coding of bounded formulas and then to repeat the construction of models. Its main idea was right: a target with an unwanted letter should see an earlier word that is always kept. Three things are different here.

1. No formulas are coded except the greedy rule of R itself. So neither recursion along the chain nor limit orders are needed.
2. The test slots $c_i$ do two jobs. They reject words whose first part is not local, and, in the order with the largest letter first, words with too large a letter in the suffix.
3. $P_1^{\max}$ does not ask that the matchings of a family are increasing, while R does. The sketch does not mention this. It follows from preservation of $K$, because "is this word local?" is itself a bit of $K'$.

The lower bound for $P_1^{\max}$, that it implies $\operatorname{Con}(T_{\rm rem})$, now follows from Theorem 3 of the note on R. The sketched coding is not needed for it.

## 7. The script

[largest_first_implies_r_check.py](largest_first_implies_r_check.py) uses only the standard library. Run `python3 largest_first_implies_r_check.py`. On 2027-01-01 it ran for 12.8 seconds and printed

```
part 1: (d, |F|, word length, |G|) per system: [(3, 1, 2277, 7501), (2, 1, 1703, 5601), (2, 3, 2879, 9503), (3, 2, 2955, 9752), (2, 1, 1703, 5601), (2, 2, 2291, 7552)]
part 1: pairs with no true transition, with one: [205, 155]
part 2, largest letter first: coded bits compared, of which kept, tests of locality: (2416, 348, 1568)
part 2, lexicographic:         coded bits compared, of which kept, tests of locality: (2415, 218, 1568)
no failure; seconds: 12.8
```

* *Part 1* builds the complete set $G$ for six random pairs $(d,F)$ and random matchings on 14 letters. For 360 pairs (source, target head) it decides exactly whether a suffix exists, and compares this with the transitions. When a transition is true it also writes down the suffix of Lemma 1 and checks all triples.
* *Part 2* takes 16 random systems with $d=2$ and $|F|\le2$ on 14 letters, eight for each order. It compares the greedy set of local words for $F$ with the bits of their codes, and tests item 1 of Lemma 4 together with Lemma 3 on all pairs of letters. A suffix is represented by its largest letter. Which largest letters occur among the targets is chosen at random, always with one that Lemma 1 allows. Only bits at the gates lo and end are compared. The other gates are used on the way, but their bits are not compared one by one.
* In temporary copies, leaving out the tests $C_i$, or the split to $\mathsf m$, or the split to the $\alpha_k$, made part 2 fail.

Each of the two readers also wrote a separate program from the text. These programs are not in the repository. They covered cases that part 2 leaves out, among them $d=3$, and the reader of report b also compared the bits at the gates $\mathsf m$, $\mathsf e$ and $\alpha_k$. Nothing failed.

The script tests the coding on finite chains in which all letters are in one stage. It does not test the count of stages in Lemma 4, the moves, or the size bound. It constructs no witness of $P_1^{\max}$ or R.

## 8. What is not shown

1. **No reader from another vendor.** Both readers are the same model as the writer. The steps to read first: Lemma 3 (why every unwanted target is rejected, and in which stage its witness lies), item 3 of Lemma 4 (the call to a word with a smaller first letter), and the proof that the pairs are increasing.
2. **No finite reduction in the other direction.** That R implies $P_1^{\max}$ is known only through $\operatorname{Con}(T_{\rm rem})$ and remarkable cardinals. The smallest question left: is there a finite argument that turns witnesses of R into witnesses of $P_1^{\max}$?
3. **Fixed $n$.** The reduction raises the number of stages from $n$ to $h+n+3$, where $h$ depends on $|F|$. So nothing is claimed about the strength of either principle for a fixed number of stages.
4. **Base theory.** The proof of Theorem A uses only finite sets and inductions over explicitly bounded finite sets. I expect that it goes through in elementary arithmetic, but I did not formalize it there. The corollary is over ZFC.
5. **Many intervals.** Partial Swaps with $m$ intervals and local words was not studied. The coding does not mention the intervals, so a similar reduction is plausible, but the rule for moves with several intervals was not checked.
6. **Literature.** No search was made. The note uses only pages of this repository.

## 9. Changes after review

Two reports read the first text of this note: [report a](../../../reviews/largest-first-implies-r/review-a.md) and [report b](../../../reviews/largest-first-implies-r/review-b.md). Both found that it holds as written, with no error and no gap. Claude (claude-opus-5-6), in a separate job, then answered their remarks. No statement was changed and no step of a proof was replaced. Nothing was withdrawn.

1. **Why $D(x,y,z)$ is symmetric in $y$ and $z$** (report a, 1). The first text gave the wrong reason. The symmetry holds because a matching consists of unordered pairs. That a letter moves only letters below it is needed for the next sentence, on $U$, and is now said there. The facts themselves were right.
2. **"The good or bad word"** (report a, 2). Replaced by "the word with a well-formed head". Whether it is good depends on $p$ and $p'$, as the text goes on to say.
3. **The bound in item 2 of Lemma 4** (report a, 3). It is stricter than necessary: $l\le n'-1$ is enough, because the rejecting word is over the same stage. The weaker statement is all that item 4 uses, so it was left as it is.
4. **Suffixes in items 4 and 5 of Lemma 4** (report a, 4, and report b, 1). Not every good word with the right head is a target, because its suffix must satisfy the triples of $G$. A paragraph before item 1 now says so, and says why the conclusion is not affected.
5. **"Both principles"** (report b, 2). There are three.
6. **What the script compares** (report b, 3). Section 7 now says that only bits at the gates lo and end are compared, and what the readers' own programs added.
7. **The [note on one interval and full words](one-interval-full-words.md)** calls the implication from $P_1^{\max}$ to R open (report b, 4). One added line there points to this note.

The status line and item 1 of section 8 were brought up to date.
