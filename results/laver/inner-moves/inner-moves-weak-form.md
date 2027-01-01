# Inner Moves with fixed letters allowed: the weak form is equivalent to I

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from the pages named under "Depends on". Wording revised the same day by Claude (claude-opus-5-6), in a separate instance, after two reports (section 8). Not peer reviewed.

Status: every part that uses the coding of IM 5.1 to 5.3 or of OR 6.2, and so the equivalence with I and with the consistency of the chains, rests on [One request at a time](../../supercompact/one-request-deletion/README.md), section 6.2, which is again a draft since 2027-01-01, and is a **draft** too. The rest stays checked by a second reader. As it stood before that: checked by a second reader. This covers Propositions 1 and 2, Lemmas 1 to 5, Theorems 1 to 3 and the corollary in section 5. It assumes the parts of the two pages under "Depends on", with the assumptions that those pages name. Two readers each read the whole argument and found that it holds as written. Both are the same model as the writer (Claude, claude-opus-5-6), in separate instances, so they are not independent, and nobody from the other vendor has read the note. After the reports only wording changed (section 8). Nothing is Lean-checked. Open: the questions in section 7.
Report: [review-a.md](../../../reviews/inner-moves-weak-form/review-a.md), [review-b.md](../../../reviews/inner-moves-weak-form/review-b.md). The [summary](../../../reviews/inner-moves-weak-form/summary.md) covers both.

Depends on:

* [Inner Moves](README.md), called **IM** below. Used: the statement I, the theories $T_m$ and $T_{\rm ch}$, Lemma 1 with the remark after it, the first half of Lemma 2, Proposition 2, Theorem 3, and the coding in its sections 5.1 to 5.3. Theorems 4 and 5 are used only for the consequences stated after Theorem 3. IM is checked by a second reader (the same model as the writer), assuming the coding and facts 1 to 5 of the next item, and published results for parts of its Theorems 4 and 5.
* [One request at a time](../../supercompact/one-request-deletion/README.md), called **OR** below. Used: section 6.2 (coding of bounded formulas), facts 1 to 5 of section 6.3, and the argument on ordinals in section 6.4. Those parts are checked by a second reader (the same model as the writer).

No published work beyond what these two pages cite is used. No search of the literature was made for this note.

## Summary

IM, section 9, item 2, asks for the strength of the form of I in which a member $q$ of a family only has to satisfy $f_q(x)\ge x$, and $f_q(b_i)>b_i$ whenever $b_i$ is covered. Call this form **W**. IM had chains of virtual embeddings as an upper bound and no lower bound.

**Answer.** ZFC proves that W and I are equivalent. So W is not elementary. It implies the consistency of ZFC with one virtually rank-into-rank cardinal, and that theory, if consistent, does not prove W.

There are two parts.

1. *From W to weak chains (Theorem 1).* The proof in IM stops at its fact 6: a new subset of an old set might appear late and be fixed. That fact is not needed. Without it we still get models of ZF without Power Set, and inside their constructible universes Gödel's condensation does the work of fact 6.
2. *From weak chains to strong chains (Theorem 2).* Let a generic elementary $j:L_\delta\to L_\delta$ with critical point $\kappa$ have a fixed ordinal above $\kappa$, and let $\nu$ be the least one. Then $\nu$ is inaccessible in $L$, and $L_\nu$ already contains strong chains of every finite length. So fixed letters never make the theory weaker.

One reading of the question is not settled. If the letter that *names* a family may also fix its inputs, the family becomes invisible to the greedy set. Then I have only the consistency of ZFC with $m$ inaccessible cardinals, for each standard $m$, as a lower bound (Proposition 2).

## 1. The statement W

A **weakly upward map** is a finite, possibly empty, strictly increasing partial map $f$ on a finite chain with $x\le f(x)$ for all its inputs $x$.

**W** is the statement I of IM, section 1, with these changes.

* Each letter $a$ names a *weakly* upward map $f_a$. Its inputs and outputs are still letters earlier than $a$.
* The **family** of a letter $a$ is $\operatorname{Fam}(a)=\{q:f_a(q)>q\}$. In rule 2 it replaces $\operatorname{dom}f_a$ everywhere. (In I the two sets are equal.)
* In rule 2 we add: for $q\in\operatorname{Fam}(a)\cap X_{n-1}$, if $b_i\in\operatorname{dom}f_q$ then $f_q(b_i)>b_i$.

Everything else is as in I: the greedy rule, preservation of $K$ by $f_q^+$, one request, and the size rule. $W^-$ is W without the size rule.

Every witness for I is a witness for W. So I implies W, and W implies $W^-$.

**Fixed letters are invisible.** In the definition of neighbors a triple in $F$ finds "two equal letters, or letters $x,y,z$ with $f_x(y)=z$". If $f_x(y)=y$, then $z=y$ and two letters are equal anyway. So the pairs $y\mapsto y$ of a map never influence $K$. This is why the family has to be given by the moved inputs of $a$, and it is the one point where section 4 needs a new forcing.

**Why identity-like maps do not help.** If $b_i$ may also be fixed, the rest is elementary:

**Proposition 1.** W without the demand $f_q(b_i)>b_i$ holds for all $n,d,F$ by an elementary argument.

*Proof.* Use the ordinals below $\omega^2$ with $b_i=\omega(i+1)$. For $i\le n-3$ let the letter $b_{i+1}+1$ carry the identity on the whole block $[b_i,b_{i+1})$ (infinite for now). Let $b_{i+1}+3$ carry the single pair $b_{i+1}+1\mapsto b_{i+1}+2$. All other maps are empty. Let $K$ be the greedy set of all words. Put $X_0=\{b_0\}$. Form $X_{l+1}$ from $X_l$ by adding the letters of one earlier kept neighbor for each rejected word over $X_l$, the record $b_{l+1}$, and, if $1\le l\le n-2$, the three letters $b_l+1,b_l+2,b_l+3$. All added letters are at most $b_{l+1}$. At most $d\,q_l^d+4$ letters are added, so rule 3 holds. Restrict all maps and $K$ to $A=X_n$. The name for block $i$ is $b_{i+1}+3\in X_{i+2}$. Its one member $b_{i+1}+1$ covers the whole block, so it answers every request about itself. It preserves $K$ because $f_q^+$ is an identity map. $\square$

With $f_q(b_i)>b_i$ the identity is gone at $b_i$. Since $f_q$ is increasing, the letter $c=f_q(b_i)$ must move too as soon as it is covered: $f_q(c)>f_q(b_i)=c$. So the whole orbit of $b_i$ moves, and only letters above the orbit may be fixed. The rest of this note shows that this is enough for the full strength.

## 2. Weak chains

Let $\Lambda_w(\kappa,\lambda)$ say: $\kappa<\lambda$, $\lambda$ is a cardinal of $L$, and $\operatorname{Col}(\omega,\lambda)$ forces over $L$ that there is an elementary $j:L_\lambda\to L_\lambda$ with $j(\xi)=\xi$ for $\xi<\kappa$ and $j(\kappa)>\kappa$. Elementary maps satisfy $j(\xi)\ge\xi$ for all ordinals $\xi$. The relation $\Lambda(\kappa,\lambda)$ of IM asks in addition that $j(\xi)>\xi$ for all $\xi\in[\kappa,\lambda)$.

Let $T^w_m$ be ZFC with "there are $\kappa_0<\dots<\kappa_m$ with $\Lambda_w(\kappa_i,\kappa_{i+1})$ for all $i<m$". Clearly $T_m$ proves $T^w_m$. As $\Lambda_w$ speaks about $L$ only, $T^w_m$ proves that $L$ satisfies $T^w_m$.

**Lemma 1.** IM, Lemma 1, holds for $\Lambda_w$ in place of $\Lambda$, with "elementary $j$ that fixes all ordinals below $\kappa$ and moves $\kappa$". It also holds if the outer universe satisfies only ZF without Power Set, with Collection.

*Proof.* The same proof. The tree $T$ of finite attempts now demands $y_i=x_i$ if $x_i<\kappa$, and $y_i>x_i$ if $x_i=\kappa$. Such a tree has an infinite branch or a rank function, by a proof that does not use Power Set. A branch in an outer model excludes a rank function. $\square$

## 3. From $W^-$ to models of set theory

**Theorem 1.** ZFC proves: $W^-$ implies $\operatorname{Con}(T^w_m)$ for every $m\ge1$.

The proof takes sections 3 and 4.

### 3.1 The structure

As in IM, 5.1, fix $d,F$, take witnesses of $W^-$ for $n=3,4,\dots$, a nonprincipal ultraproduct, and let $O$ be the union of its stages of standard index. The records $b_0<b_1<\cdots$ are cofinal in $O$. $O$ is closed under the maps, and $K$ satisfies the full greedy equation over $O$. For each standard $i$ there is $a\in O$, $a\le b_{i+2}$, with $\operatorname{Fam}(a)\cap O\ne\varnothing$, such that each member $q$ gives a map $f_q^+$ that

* is strictly increasing, is the identity below $b_i$, satisfies $x\le f_q^+(x)<b_{i+1}$ for its inputs $x\in[b_i,b_{i+1})$, and $f_q^+(b_i)>b_i$ if $b_i$ is covered;
* preserves membership in $K$ in both directions;
* for every $x\in[b_i,b_{i+1})\cap O$ has an extension $f_r^+$, $r\in\operatorname{Fam}(a)\cap O$, with $x\in\operatorname{dom}f_r$.

These are the **$i$-maps**. Let $D(x,y,z)$ say "two of the letters agree, or $f_x(y)=z$". If $x,y,z$ are distinct and $D(x,y,z)$ holds, then $y<z<x$. IM, 5.2, lists what the coding uses about $D$: that $D(x,y,z)\wedge D(y,x,z)$ holds iff two of the letters agree, that $D(x,y,y)$ is true, and locality. All three hold here. So for each finite list of formulas in $<$, $D$ and relations defined by local recursion we can choose $F$ such that for every $i$-map $f=f_q^+$ (finitely many records discarded)
$$\varphi^{\le u}(\vec x)\iff\varphi^{\le f(u)}(f(\vec x))\qquad(\vec x\le u,\ \ u,\vec x\in\operatorname{dom}f).\tag{1}$$

Define $Q$, the codes $p(x,y)$, $o(r)=p(r,0)$, the active letters $U_0$ and the membership $E$ as in OR, 6.3. Facts 1, 3, 4 and 5 there are proved without maps, except through fact 2. *Fact 2* (pairs below $b_i$ have codes below $b_i$) is proved in IM, 5.3, with one $i$-map that covers $b_i$. It uses only $f(b_i)>b_i$ and that letters below $b_i$ are fixed. So it holds here. **Fact 6** (if all members of an active $y$ are below some $v<b_i$, then $y<b_i$) is *not* available, and we do not use it.

*One structure.* As in IM, 5.3, compactness gives one structure, again called $O$, with constants $\beta_0<\beta_1<\cdots$ cofinal in it, which satisfies the axioms listed there except fact 6: linear order, the facts on $D$, least letters for bounded formulas, the clause for $Q$, facts 1 to 5 for the $\beta_i$, extensionality for active letters, and the rows of reserved letters. To state the family axioms we add a relation symbol for the full graph $f_x(y)=z$, fixed points included. The axioms say that it agrees with $D$ on distinct letters, and that for each finite list $\Phi$ of bounded formulas in $<,D,Q,U_0,E$ and each $i$ there is a letter $a<\beta_{i+3}$ with a nonempty family whose maps have the first and third property above, with $\beta$ for $b$, and satisfy (1) for $\Phi$. The new symbol occurs only in these axioms. It is not allowed in $\Phi$, in instructions, or in "least letters". By Löwenheim and Skolem we may take $O$ countable.

In the following "an $i$-map for $\Phi$" is a map $f_q^+$ with $q$ in the family of such a letter $a$.

### 3.2 Reflection

For a letter $u$ and a formula $\psi$ let $\psi^{<u}$ be $\psi$ with quantifiers restricted to letters below $u$.

**Lemma 2.** Let $\Psi$ be a finite list of formulas in $<,D,Q,U_0,E$, and let $v<\beta_i$. There is $v'$ with $v<v'<\beta_i$ such that $\psi^{<v'}(\vec x)\iff\psi^{<\beta_i}(\vec x)$ for all $\psi\in\Psi$ and $\vec x<v'$.

*Proof.* Let $\theta(v,u)$ be the bounded formula "there is $v'<u$ with $v<v'$ such that $\psi^{<v'}(\vec x)\iff\psi^{<u}(\vec x)$ for all $\psi\in\Psi$ and $\vec x<v'$". Let $\Phi$ contain $\theta(v,u)$ and all $\psi^{<u}(\vec x)$. Take an $i$-map $f$ for $\Phi$ that covers $\beta_i$, and put $c=f(\beta_i)>\beta_i$. Letters below $\beta_i$ are fixed, so by (1) $\psi^{<\beta_i}(\vec x)\iff\psi^{<c}(\vec x)$ for all $\vec x<\beta_i$. Hence $\theta(v,c)$ is true, with $v'=\beta_i$. By (1), $\theta(v,\beta_i)$ is true. $\square$

*No predecessor.* $\beta_i$ is not the least letter and is not of the form $s+1$. Otherwise (1) for a map that covers $\beta_i$ would give $f(\beta_i)=\beta_i$.

### 3.3 Models of ZF without Power Set

Let $N_i$ be the set of active letters below $\beta_i$ with the relation $E$. Write $\mathrm{ZF}^-$ for ZF without Power Set, with the schemes of Separation and Collection.

**Lemma 3.** For $i\ge1$, $N_i$ satisfies $\mathrm{ZF}^-$, with Separation and Collection also for formulas that use $<,D,Q$. Its ordinals are the letters $o(s)$ with $s<\beta_i$. For $i<k$, $N_i$ is a transitive part of $N_k$ and is the member set of an element of $N_k$.

*Proof.* Extensionality is an axiom of the structure. Foundation follows from least letters, since members are earlier letters. Recall fact 5: if $u<\beta_i$ and $\vec q<u$, then $\{x<u\text{ active}:\varphi^{<u}(x,\vec q)\}$ is the member set of an active letter below $\beta_i$.

* *Pairing and Union.* Use fact 5 with $u=s+1$, where $s$ is the largest parameter. Then $u<\beta_i$, as $\beta_i$ has no predecessor.
* *Separation.* Let $x,\vec p\in N_i$ and let $\psi$ be a formula, with quantifiers over active letters. By Lemma 2 choose $v'<\beta_i$ above $x,\vec p$ with $\psi^{<v'}\iff\psi^{<\beta_i}$ below $v'$. The set $\{z\mathrel Ex:\psi^{<\beta_i}(z,\vec p)\}$ equals $\{z<v'\text{ active}:z\mathrel Ex\wedge\psi^{<v'}(z,\vec p)\}$. By fact 5 it has a code below $\beta_i$. This is where IM used fact 6.
* *Collection.* Suppose that each $w\mathrel Ex$ has an active $z<\beta_i$ with $\psi^{<\beta_i}(w,z,\vec p)$. Apply Lemma 2 to $\psi$ and to "there is an active $z$ with $\psi$". Then each $w\mathrel Ex$ has such a $z<v'$. By fact 5 the set of all active letters below $v'$ has a code below $\beta_i$.
* *Infinity.* $o(\beta_0)<\beta_1$ by fact 2. Its members are the $o(s)$ with $s<\beta_0$. They include $o(0)=\varnothing$, and are closed under $o(s)\mapsto o(s+1)=o(s)\cup\{o(s)\}$, since $\beta_0$ has no predecessor.

The statement about ordinals is proved as in OR, 6.4: the least active letter that is an ordinal and not reserved would have an initial segment of reserved letters as members, and so would be reserved. The last statement is fact 5 with $u=\beta_i$. $\square$

Fix $m\ge1$. Put $t=m+2$, $k=t+3$ and $N=N_k$. For $1\le i<k$ let $\kappa_i=o(\beta_i)$. Write $L_\eta$ for the constructible sets in the sense of $N$. By absoluteness $L_{\kappa_i}$ is the constructible universe of $N_i$, so $L_{\kappa_i}$ satisfies each axiom of $\mathrm{ZF}^-+V=L$. The canonical enumeration $e$ of $L$ maps $\kappa_i$ onto $L_{\kappa_i}$.

### 3.4 What the maps preserve

Let $\chi$ be a finite part of $\mathrm{ZF}^-$ that suffices to define $e$, $L_\eta$ and satisfaction in sets, and to prove that they are absolute for transitive sets that satisfy $\chi$. Let $G(u)$ say: $o(s)<u$ for all $s<u$, and the set $N_{<u}$ of active letters below $u$ satisfies $\chi$. By Lemma 2, applied to $\beta_{i+1}$, there are letters $u<\beta_{i+1}$ with $G(u)$ above any given letter below $\beta_{i+1}$.

Let $\Phi$ contain $G(u)$ and "$G(u)$ and $N_{<u}\models R$" for each of these relations $R$ between ordinals, where an ordinal $o(s)$ is entered as the letter $s$:

* $x\in y$; $e(x)=e(y)$; $e(x)=\xi$; $e(x)=L_\eta$;
* $e(s)$ is a finite sequence of length $l$ of elements of $L_\eta$, and its $l'$-th entry is $e(x)$;
* $L_\eta$ satisfies the formula with code $\psi$ at the sequence $e(s)$.

**Lemma 4.** Every $i$-map for $\Phi$ preserves these relations, in their true meaning in $N$, in both directions ($0\le i<k-1$).

*Proof.* Let $q$ be a member with the arguments in $\operatorname{dom}f_q^+$. If they are all below $\beta_i$, they are fixed. Otherwise extend $f_q$ by one request to $f_r$ that covers a letter $u$ of the block with $G(u)$, above all arguments. By (1), $G(f_r(u))$ holds. So $N_{<u}$ and $N_{<f_r(u)}$ are transitive sets that satisfy $\chi$, and $R$ has its true meaning in both. (It does not matter whether $f_r(u)=u$.) By (1), $R$ holds at the arguments iff it holds at their images. $\square$

From now on "$i$-map" means $i$-map for a list $\Phi$ that contains all these formulas. Write $f(\xi)$ also for the action on ordinals, $o(x)\mapsto o(f(x))$.

### 3.5 The $\kappa_i$ are inaccessible in $L$

**Lemma 5.** Let $1\le i\le t$. Then $\kappa_i$ is inaccessible in the sense of $M:=L_{\kappa_{t+1}}$.

*Proof.* *(a) $\kappa_i$ is regular in $L_{\kappa_{i+1}}$.* First, $\kappa_i>\omega$: the letter $\beta_0$ has no predecessor, so $\omega\le o(\beta_0)<\kappa_1$. Suppose that $g\in L_{\kappa_{i+1}}$ maps some $\mu<\kappa_i$ cofinally into $\kappa_i$ (for a successor ordinal take $\mu=1$). Let $g=e(x)$, $g\in L_\eta$ and $\kappa_i<\eta<\kappa_{i+1}$. Take an $i$-map $f$ that covers the letters of $\kappa_i$, $x$, $\eta$ and the finitely many indices of sequences that the next sentences need. By Lemma 4, $g'=e(f(x))$ is a function on $\mu$ that is cofinal in $f(\kappa_i)>\kappa_i$. Choose $\xi<\mu$ with $g'(\xi)\ge\kappa_i$. Let $\zeta=g(\xi)<\kappa_i$. Extend $f$ so that it covers an index of the sequence $(g,\xi,\zeta)$. Since $\xi$ and $\zeta$ are fixed, $g(\xi)=\zeta$ gives $g'(\xi)=\zeta$. This is a contradiction.

*(b) $\kappa_i$ is a limit cardinal in $L_{\kappa_{i+1}}$.* Otherwise there is $\mu<\kappa_i$ such that every nonzero $\xi<\kappa_i$ is the image of $\mu$ under a map in $L_{\kappa_{i+1}}$. By Collection one $L_\eta$ with $\kappa_i<\eta<\kappa_{i+1}$ contains such maps for all $\xi$. Take an $i$-map $f$ that covers $\eta$, $\kappa_i$ and an index of the sequence $(\mu,\kappa_i)$. Then $L_{f(\eta)}$ satisfies that every nonzero $\xi<f(\kappa_i)$ is an image of $\mu$. This applies to $\xi=\kappa_i$. As $f(\eta)<\kappa_{i+1}$, this contradicts (a).

*(c) The same in $M$.* We go down from $i=t$, where (a) and (b) are about $M$ itself. Suppose that $\kappa_{i+1}$ is a cardinal of $M$, where $i+1\le t$. Let $y\in M$ be a subset of $L_{\kappa_i}$. $M$ satisfies $\mathrm{ZF}^-+V=L$. In $M$ take a limit $\tau>\kappa_i$ with $y\in L_\tau$, and collapse the elementary hull of $L_{\kappa_i}\cup\{y\}$ in $L_\tau$. By condensation the result is $L_{\tau'}$, with $y\in L_{\tau'}$. Since $\tau'$ has the size of $\kappa_i$ in $M$, $\tau'<\kappa_{i+1}$. So $y\in L_{\kappa_{i+1}}$. Maps between ordinals $\le\kappa_i$ are such sets. So (a) and (b) for $\kappa_i$ hold in $M$.

Finally, in $M$ the GCH holds below $\kappa_i$, by the same condensation argument. A regular uncountable limit cardinal is then inaccessible. $\square$

So condensation replaces fact 6: constructible subsets of old sets do not appear late.

## 4. From the family to a generic embedding

Let $1\le i\le m$, $\kappa=\kappa_i$ and $\lambda=\kappa_{i+1}$. Let $a<\beta_{i+3}\le\beta_k$ be the letter for $i$ and $\Phi$.

**The forcing.** For a member $b$ let $s_b=\{(x,z):x<z,\ f_b(x)=z\}$ be its moved part. The family $\operatorname{Fam}(a)$ and all $s_b$ are defined by bounded formulas in $D$ and $<$. By Separation in $N$, $\mathcal P=\{o(b):b\in\operatorname{Fam}(a)\}\subseteq o(a)$ is a set of $N$, and so is the relation "$(x,z)\in s_b$", entered through $o$. Write $c\le b$ if $s_b\subseteq s_c$. This is a preorder in $N$. The domains of the maps $f_b$ may not be definable in $N$, since fixed letters are invisible. They are not used in the definition of $\mathcal P$.

Let $H$ be a filter on $\mathcal P$, generic over $N$. Two members of $H$ have a common extension in $\mathcal P$. So $s_H=\bigcup_{b\in H}s_b$ is a function. For $x<\beta_{i+1}$ put $g(o(x))=o(z)$ if $(x,z)\in s_H$, and $g(o(x))=o(x)$ otherwise. So $g$ extends the moved parts $s_b$ with $b\in H$, but it need not extend the whole maps $f_b$: a member of $H$ may fix a letter that another member moves. This is why the next claim speaks of some $r$, and not of all members of $H$.

**Claim.** Given $x_1,\dots,x_l<\beta_{i+1}$ ($l$ standard), some $r\in\operatorname{Fam}(a)$ covers all $x_j\ge\beta_i$, and $f_r^+$ agrees with $g$ at all $x_j$.

*Proof.* For $x<\beta_{i+1}$ the set $\Delta_x$ of those $b$ such that $x\in\operatorname{dom}s_b$, or no $c\le b$ has $x\in\operatorname{dom}s_c$, is a dense set in $N$. As $H$ is a filter, there is one $b\in H$ that lies below an element of $H\cap\Delta_{x_j}$ for each $j$. By requests there is $r\in\operatorname{Fam}(a)$ with $f_b\subseteq f_r$ that covers all $x_j\ge\beta_i$. Then $s_b\subseteq s_r$, so $r\le b$. If $x_j\in\operatorname{dom}s_b$, then $f_r(x_j)=s_b(x_j)=g(x_j)$. Otherwise no $c\le b$ moves $x_j$. So no member of $H$ moves it (a member of $H$ has a common extension with $b$), and $g(x_j)=x_j$. Also $r$ does not move it, so $f_r^+(x_j)=x_j$. Letters below $\beta_i$ are fixed by $f_r^+$ and by $g$. $\square$

By the Claim and Lemma 4, $g:\lambda\to\lambda$ is strictly increasing, is the identity below $\kappa$, satisfies $g(\xi)\ge\xi$, and preserves all the relations of 3.4. Since a member that covers $\beta_i$ moves it, $g(\kappa)>\kappa$.

**The embedding.** Put $h(e(\xi))=e(g(\xi))$ for $\xi<\lambda$. This is a well-defined map $L_\lambda\to L_\lambda$ that agrees with $g$ on ordinals. Lengths, places and codes of formulas are natural numbers of $N$, so they are fixed. Hence for every $\eta<\lambda$, $h\restriction L_\eta$ is elementary from $L_\eta$ to $L_{g(\eta)}$, and $h(L_\eta)=L_{g(\eta)}$.

*$h$ is elementary from $L_\lambda$ to $L_\lambda$.* By Lemma 5, $\lambda=\kappa_{i+1}$ with $i+1\le t$ is inaccessible in $M$. So $M$ knows that $L_\lambda$ satisfies every instance of Collection, for all formulas in its own sense. This is absolute. Work in $N[H]$, which satisfies $\mathrm{ZF}^-$, and show by induction on the natural number $n$ that $h$ preserves $\Sigma_n$ formulas in both directions. For $n=0$ use some $L_\eta$ that contains the parameters. Suppose it holds for $n$, and let $\psi$ be $\Pi_n$. If $L_\lambda\models\exists x\,\psi(x,c)$, then $L_\lambda\models\exists x\,\psi(x,h(c))$. Conversely let $L_\lambda\models\psi(x,h(c))$. Choose $\eta<\lambda$ with $x\in L_\eta$ and put $v=L_\eta$. As $g(\eta)\ge\eta$, we get $x\in L_{g(\eta)}=h(v)$. Here $\ge$ is enough. By Collection, "$\forall x\in v\ \neg\psi(x,c)$" is equivalent in $L_\lambda$ to a $\Sigma_n$ formula $\sigma(v,c)$. If $\sigma(v,c)$ were true, $\sigma(h(v),h(c))$ would be true, against $\psi(x,h(c))$. So some $x'\in v$ has $\psi(x',c)$.

**End of the proof of Theorem 1.** Let $\rho=\kappa_t=\kappa_{m+2}$. By Lemma 5, $L_\rho$ satisfies ZFC, and the $\kappa_i$ with $1\le i\le m+1$ are cardinals in it. For $1\le i\le m$ the outer model $N[H]$ contains an elementary $h:L_{\kappa_{i+1}}\to L_{\kappa_{i+1}}$ that fixes all ordinals below $\kappa_i$ and moves $\kappa_i$. By Lemma 1, $L_\rho$ satisfies $\Lambda_w(\kappa_i,\kappa_{i+1})$. So $\kappa_1<\dots<\kappa_{m+1}$ is a weak chain of length $m$ in a model of ZFC. The argument is uniform in $m$. $\square$

## 5. Fixed ordinals make the theory stronger

**Theorem 2.** Assume $\Lambda_w(\kappa,\delta)$. Then $\Lambda(\kappa,\delta)$ holds, or there is $\nu$ with $\kappa<\nu<\delta$ such that $\nu$ is inaccessible in $L$, $\Lambda(\kappa,\nu)$ holds, and $L_\nu$ satisfies ZFC and contains chains for $\Lambda$ of every finite length. In the second case $T_{\rm ch}$ has a model in $L$.

*Proof.* Work in $L$. Let $j:L_\delta\to L_\delta$ be generic elementary, with $j(\xi)=\xi$ for $\xi<\kappa$ and $j(\kappa)>\kappa$. As in the proof of IM, Lemma 2, $\delta$ and $\kappa$ are uncountable and $\kappa$ is a cardinal. (That part uses only $j(\kappa)>\kappa$.) Since $\delta$ is an uncountable cardinal, $L_\delta=H_\delta$.

If $j$ has no fixed ordinal in $[\kappa,\delta)$, then $j$ is $\kappa$-upward and $\Lambda(\kappa,\delta)$ holds by IM, Lemma 1. Otherwise let $\nu$ be the least ordinal in $[\kappa,\delta)$ with $j(\nu)=\nu$. Then $\nu>\kappa$, and **$j$ moves every ordinal in $[\kappa,\nu)$.** An ordinal below $\nu$ that is definable in $L_\delta$ from fixed parameters is fixed, so it is below $\kappa$. This is used in most of the steps below.

1. *$\nu$ is a cardinal.* $|\nu|$ is fixed, and $|\nu|\ge\kappa$. So $|\nu|$ is not below $\nu$.
2. *$\nu$ is a limit cardinal.* If $\nu=\mu^+$, then $\mu\ge\kappa$ would be fixed.
3. *$\nu$ is regular.* Let $\mu=\operatorname{cf}(\nu)<\nu$. It is fixed, so $\mu<\kappa$. Let $c:\mu\to\nu$ be the least cofinal map in the order of $L$. It is an element of $L_\delta$ and definable there from $\nu$. So $j(c)=c$, and $j(c(\xi))=j(c)(j(\xi))=c(\xi)$ for $\xi<\mu$. Each value is fixed, so it is below $\kappa$. Then $c$ is not cofinal in $\nu$.

So $\nu$ is inaccessible, by GCH. The map $j\restriction L_\nu$ is elementary from $L_\nu$ to $L_{j(\nu)}=L_\nu$, and $\kappa$-upward. By IM, Lemma 1, $\Lambda(\kappa,\nu)$ holds.

4. *A fixed club.* By the remark after IM, Lemma 1, $L_\nu$ recognizes $\Lambda(\alpha,\beta)$ for $\alpha<\beta<\nu$. So the relation $\Lambda$ below $\nu$ is definable in $L_\delta$ from $\nu$. For $\alpha<\nu$ let $E_\alpha$ be the least closed unbounded subset of $\nu$, in the order of $L$, that is contained in $\{\beta<\nu:\Lambda(\alpha,\beta)\}$, if there is one. Otherwise let $E_\alpha=\nu$. Let
$$C=\{\beta<\nu:\beta\in E_\alpha\text{ for all }\alpha<\beta\}.$$
This is a diagonal intersection, so it is closed and unbounded in $\nu$. Since $\delta\ge\nu^+$, all subsets of $\nu$ and of $\nu\times\nu$ are in $L_\delta$. So $C$ is definable in $L_\delta$ from $\nu$, and $j(C)=C$.

5. *$\kappa\in C$.* Suppose not. As $C$ is closed, $C\cap\kappa$ is bounded in $\kappa$. Let $\gamma<\kappa$ be its supremum ($0$ if it is empty), and let $c$ be the least element of $C$ above $\gamma$. Then $c\ge\kappa$. It is definable from $C$ and $\gamma$, which are fixed. So $c$ is a fixed ordinal in $[\kappa,\nu)$, a contradiction.

Put $\kappa_0=\kappa$ and $\kappa_{l+1}=j(\kappa_l)$. Then $\kappa_0<\kappa_1<\cdots<\nu$, as $j(\nu)=\nu$, and $\kappa_1=j(\kappa)\in j(C)=C$. By IM, Proposition 2, applied to $\Lambda(\kappa,\nu)$ with $\nu$ inaccessible, $\{\beta<\nu:\Lambda(\kappa,\beta)\}$ contains a closed unbounded set. So $\kappa_1\in C$ and $\kappa<\kappa_1$ give $\kappa_1\in E_\kappa$, that is, $\Lambda(\kappa_0,\kappa_1)$. $L_\nu$ recognizes this, and $j\restriction L_\nu$ is elementary. So $\Lambda(\kappa_l,\kappa_{l+1})$ holds for all $l$. For each natural number $l$ the finite sequence $(\kappa_0,\dots,\kappa_l)$ is an element of $L_\nu$, which recognizes it as a chain. And $L_\nu$ satisfies ZFC. $\square$

**Corollary.** ZFC proves: for each $m\ge1$, $T^w_m$ is consistent if and only if $T_m$ is.

*Proof.* $T_m$ proves $T^w_m$. Let $\mathcal M$ be a model of $T^w_m$. If in $\mathcal M$ every link of the weak chain satisfies $\Lambda$, then $\mathcal M$ satisfies $T_m$. Otherwise some $L_\nu$ in $\mathcal M$ satisfies ZFC and has a chain of length $m$, so it gives a model of $T_m$. $\square$

## 6. The result

**Theorem 3.** ZFC proves that I, $I^-$, W, $W^-$, $\operatorname{Con}(T_{\rm ch})$ and "$\operatorname{Con}(T^w_m)$ for all $m$" are equivalent.

*Proof.* I implies W and W implies $W^-$, by section 1. $W^-$ implies $\operatorname{Con}(T^w_m)$ for all $m$, by Theorem 1. This gives $\operatorname{Con}(T_m)$ for all $m$, by the corollary. A proof from $T_{\rm ch}$ uses only one $T_m$, so $T_{\rm ch}$ is consistent. By IM, Theorem 3, this implies I, and it is equivalent to $I^-$. $\square$

So everything that IM proves about the strength of I holds for W. In particular, by IM, Theorem 4, W implies the consistency of ZFC with one virtually rank-into-rank cardinal, and that theory, if consistent, does not prove W. And by IM, Theorem 5, ZFC with one ω-Erdős cardinal proves W.

**What this says about the search.** Allowing fixed letters above $b_i$ is not a way down to one virtually rank-into-rank cardinal. The chains do not come from the rule "every covered letter goes up", as IM, section 8, suggested. They come from the blocks touching each other: the record $b_{i+1}$ ends one block and is the critical point of the next. The other variant in IM, section 8, blocks with gaps, is not touched by this argument.

**If names may fix their members.** Let $W^\circ$ be W with $\operatorname{dom}f_a$ in place of $\operatorname{Fam}(a)$ in rule 2, while $f_a$ is only weakly upward. Now a letter that carries an identity map can name any finite set of letters, and this has no influence on $K$.

**Proposition 2.** ZFC proves: W implies $W^\circ$, and $W^\circ$, even without the size rule, implies $\operatorname{Con}(\mathrm{ZFC}+\text{there are at least }m\text{ inaccessible cardinals})$ for every $m$.

*Proof.* By Theorem 3, W implies I, and a witness for I is a witness for $W^\circ$. For the second part, read section 3 again with "family of $a$" meaning $\operatorname{dom}f_a$, given by the extra relation symbol. Lemmas 2 to 5 use single $i$-maps and requests. They never use that the family is definable. By Lemma 5, $L_{\kappa_t}$ satisfies ZFC and "$\kappa_1,\dots,\kappa_{t-1}$ are inaccessible". $\square$

Section 4 does not apply to $W^\circ$: $\mathcal P$ need not be a set of $N$. The argument with a rank function needs a least rank among the members of the family, and "least letters" is not available for a set that is not definable from $D$.

## 7. What is not shown

1. **No reader from another vendor.** Both readers are the same model as the writer. The steps most worth another look are: that no later step of section 3 uses fact 6 in secret; that fixed letters do no harm in Lemma 4 and in the Claim of section 4; the use of $\mathrm{ZF}^-$ in place of ZFC for $N$ and for the forcing; and step 5 of Theorem 2.
2. **It rests on other notes.** The coding of section 5.2 of IM, IM's Proposition 2 and its Theorem 3 are used as they stand. They too were read only by the same model. If one of them fails, the equivalence has to be looked at again.
3. **The strength of $W^\circ$.** It lies between "ZFC with $m$ inaccessible cardinals is consistent, for each standard $m$" and I. I do not know where. The smallest open question: does $W^\circ$ imply the consistency of ZFC with one virtually rank-into-rank cardinal?
4. **One virtually rank-into-rank cardinal.** No principle here matches its consistency exactly. The variant with gaps between the blocks is still open.
5. **Fixed $n$.** Nothing is claimed for W at a single $n$, and no finite construction that turns witnesses for W into witnesses for I is given. The equivalence goes through consistency statements.
6. **Base theory.** Everything is over ZFC.
7. **No computation** was made for this note.

## 8. Changes after review

Two reports, [a](../../../reviews/inner-moves-weak-form/review-a.md) and [b](../../../reviews/inner-moves-weak-form/review-b.md), read the first text. Both say "holds as written" and name no gap in the mathematics. No statement, proof step or definition was changed.

* **The status of IM** (a1, b1). "Depends on" and section 7, item 2, called IM a draft. They now give its present status and its assumptions.
* **The list of dependencies** (a2). Section 6.4 of OR and Theorems 4 and 5 of IM are added.
* **"Strictly stronger than the consistency of ..."** (a3). Right: section 6 does not show this. It shows that the *theory* ZFC with one virtually rank-into-rank cardinal, if consistent, does not prove W. It says nothing about ZFC with the *statement* that this theory is consistent. The stronger sentence is withdrawn, and the summary now says what section 6 shows. Nothing depended on it. Report a gives a short argument for the stronger sentence, under a consistency hypothesis. It is not claimed here.
* **The case of a successor ordinal in Lemma 5(a)** (a4). It cannot occur, as the reader says, because $\beta_i$ has no predecessor. The words are harmless and are left.
* **The map $g$ need not extend every $f_b$** (b2). Two sentences after the definition of $g$ now say so. The proof of the Claim is unchanged.
* **A pointer from IM** (b3). Added at the top of IM. Its section 8 ("Fixed letters allowed") and section 9, item 2, were written before this note.
