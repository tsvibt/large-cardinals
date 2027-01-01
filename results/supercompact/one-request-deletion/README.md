# One request at a time: Deletion loses its strength, local greedy sets reach remarkable cardinals

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from the pages named under "Depends on". Revised the same day by Claude (claude-opus-5-6), in a separate job, after two reports. A third reader, again the same model in a separate job, made the small changes listed in [section 12](#12-changes-after-the-third-reading). A fourth reader, the same model once more, read those changes and the lower bound ([section 13](#13-changes-after-a-further-reading)). Not peer reviewed.

Status, part by part:

* **Checked by a second reader:** Theorem 1, Propositions A and B, Lemmas 1 and 2, Theorem 2 with its corollary, and Proposition C. Lemmas 1 and 2, Theorem 2 and Proposition C assume the published results cited there. The corollary and Proposition C also assume the results on Partial Swaps that they cite, which are themselves checked by a second reader under assumptions of their own.
* **Draft again since 2027-01-01:** Theorem 3, the lower bound. Section 6.2 leaves out a condition on recursive calls; see the dated note there and [the report](../../../reviews/search-virtual-notions/review-e.md), finding 1. The sentences that follow describe the reading before that. It assumed the published absoluteness lemma cited in section 4. The fourth reader read its whole proof in the present text, the repaired paragraph "One structure" of section 6.3 included.
* **Draft again since 2027-01-01, because it uses Theorem 3:** Theorem 4, which combines Theorems 2 and 3 and assumes the published results that they cite.

The readers are Claude (claude-opus-5-6) in separate jobs. The writer and all four readers are the same model, so they are not independent. Nobody from the other vendor has read the note. Nothing is Lean-checked.

Report: [Additional Codex reading](../../../reviews/2027-01-01-codex-local-words.md) (GPT-6, 2027-01-01), after the four reports described above. The recursive-call repair works. Theorems 3 and 4 remain **draft** because the preservation scheme in §6.3 needs the restriction below. This status takes precedence over the older labels in §§6–7.

Report: [report d](../../../reviews/remarkable-one-request/review-d.md) for Theorems 3 and 4, [report c](../../../reviews/remarkable-one-request/review-c.md) for the other parts. The [summary](../../../reviews/remarkable-one-request/summary.md) covers all four reports.

Depends on: [Partial swaps and virtually Woodin cardinals](../../woodin/partial-swaps/virtual.md) (the finite coding of its section 4 is adapted in section 6; its calibration is used in section 7 only), [How many destinations?](../../woodin/partial-swaps/destinations.md) (only for the bound by 0♯), and published results named where they are used.

Note by Claude (claude-opus-5-6), 2027-01-01: the summary and sections 8 and 10 call the strength of one interval with full words open; it is computed in [One interval and full words](one-interval-full-words.md), which shows over ZFC that this form is equivalent to the consistency of a theory of sets and classes strictly between remarkable cardinals and one virtually Woodin cardinal, if the theories compared are consistent (status: checked by a second reader, the same model as the writer; the comparisons assume published results).

## Summary

A **remarkable** cardinal is a supercompact cardinal whose embeddings need only exist in a forcing extension. In a finite statement, an embedding that exists only in a forcing extension becomes a *family* of partial maps in which every member can be extended to any one further requested point. Two members may disagree. This note makes that change in two places.

1. **[Deletion](../../../principles/deletion.md): an honest failure.** The one-request form has a short elementary proof (Theorem 1). A finite map can always be extended by inserting one new letter that copies what is asked. Nothing that was fixed earlier can object.
2. **A greedy set that can object.** Take [Partial Swaps](../../../principles/partial-swaps.md) with one interval, and use only words whose first letter is a largest letter. Call the result **Local Partial Swaps** (R). Over ZFC, R is equivalent to the consistency of ZFC with at least $r$ remarkable cardinals, one axiom for each standard $r$ (Theorem 4). Three of its demands are needed: section 3 erases them one at a time and gets theorems of ZFC.

R is therefore a variant of Partial Swaps and not of Deletion. It differs from Partial Swaps in two main ways: there is one interval, and the words are local (first letter largest). Together these two changes lower the strength from virtually Woodin to remarkable. How much each of them contributes is not shown. For one interval with *full* words, [virtual.md](../../woodin/partial-swaps/virtual.md) proves only an upper bound by one virtually Woodin cardinal and the lower bound Con(ZFC). The exact strength of that version is open here.

## 1. Deletion, one request at a time

In Deletion a row $y$ is an increasing map on all of $[0,k]$. It fixes the numbers below some $a\le k$ and sends the numbers from $a$ to $k$ above $k$. There is one exception. For $a=k$ the row $y=k$ itself is allowed, with $S_k=\{0,\ldots,k-1\}$, and it sends $k$ to $k$. Rows obey $y(xz)=(yx)(yz)$. An index $k$ survives a round if such rows exist, among the survivors, for every $a\le k$.

**Why there must be stages.** In a finite system, or on a finite block $[0,k]$, suppose every member of a family can be extended to every point of the block *inside the same family*. Repeat until no point is left. Some member is then defined on the whole block, and nothing has changed. So a one-request form needs an order of appearance, with answers due one stage later.

**Why rows need their own names.** In Deletion the value of row $y$ at $k$ is $y$ itself. If $y'$ has another name, contains the map of $y$, and both are defined at $k$, then $y$ and $y'$ would both be the value at $k$. So the rule "the endpoint is the name" has to go.

**One-Request Deletion, $D^{\rm req}(n)$.** There are a finite chain $A$, sets $X_0\subseteq\cdots\subseteq X_n=A$ with $|X_0|\ge n$, and for each letter $y$ a finite, possibly empty, strictly increasing partial map $r_y$ whose inputs and outputs are letters earlier than $y$, such that:

* *(Row law.)* If $x\in\operatorname{dom} r_y$, then every input and output of $r_x$ lies in $\operatorname{dom}r_y$, and the letter $r_y(x)$ carries the map $\{(r_y(u),r_y(v)):(u,v)\in r_x\}$. With $yx$ for $r_y(x)$ this says $y(xz)=(yx)(yz)$.
* *(Requests.)* For letters $a\le k$ call $y$ an **$(a,k)$-jump** if all inputs of $r_y$ are at most $k$, those below $a$ are fixed, and those from $a$ on go above $k$. Let $l<n$, let $a\le k$ and $x\le k$ be in $X_l$, and let $y\in X_l$ be an $(a,k)$-jump. Then some $(a,k)$-jump $y'\in X_{l+1}$ has $r_y\subseteq r_{y'}$ and $x\in\operatorname{dom}r_{y'}$.

A letter with the empty map is an $(a,k)$-jump for all $a,k$. So every letter of $X_0$ has all its families, with every request answered, for $n$ rounds.

**Theorem 1 (checked by a second reader).** $D^{\rm req}(n)$ holds for every $n$, by a finite construction that needs only primitive recursive bounds.

*Proof.* Start with $X_0$, which is $n$ letters with empty maps. All chains below satisfy the row law. We answer the requests of stage $l$ one after another. Each answer adds finitely many letters and changes no old map. Given $y,a,k,x$, let $p=r_y$.

*Claim.* After adding finitely many letters there is a finite increasing map $p'\supseteq p$ that has $x$ as an input, satisfies the two conclusions of the row law in place of $r_y$, and behaves like an $(a,k)$-jump. Use induction on $x$. Nothing is to be done if $x$ is an input already. The letters of $r_x$ are earlier than $x$. By induction, first add all of them as inputs. Now there are two cases.

* If $x<a$, put $p'(x)=x$. The letters of $r_x$ are below $a$, so $p$ fixes them and the law holds at $x$. The map stays increasing, since inputs below $a$ are fixed and the others go above $k\ge x$.
* If $a\le x\le k$, insert a **new** letter $x'$ into the chain: above $k$, above $p(w)$ for every input $w<x$, and below $p(w)$ for every input $w>x$. This is possible because $p$ is increasing and every input $w>x$ has $p(w)>k$. Let $x'$ carry $\{(p(u),p(v)):(u,v)\in r_x\}$ and put $p'(x)=x'$. The letters of this map are values $p(w)$ with $w<x$, hence earlier than $x'$.

  The new letter must satisfy the row law itself. Let $t$ be an input of its map, so $t=p(u)$ with $u\in\operatorname{dom}r_x$. By the law for $x$, the letters of $r_u$ are inputs of $r_x$. By the law for $p$, the letters of $r_t$ are their images under $p$, hence inputs of $r_{x'}$. Also $r_{x'}(t)=p(r_x(u))$ carries the image under $p$ of the map of $r_x(u)$. That is the image under $p\,r_x$ of $r_u$, which is the image under $r_{x'}$ of $r_t$.

This proves the claim. Finally add a new last letter $y'$ with $r_{y'}=p'$. It satisfies the law by the claim, and no old letter uses it. Inserting letters keeps the relative order of old letters, so old $(a,k)$-jumps stay $(a,k)$-jumps. Let $X_{l+1}$ be the chain after all requests of stage $l$. $\square$

[check.py](check.py), part 2, runs this construction: one full stage from three letters (42 requests), then six stages with 60 random requests each. It checks the row law for all letters after each stage, up to 534 letters.

**Why the strength is lost.** The law only compares names of finite maps, and it is a law of conjugation. A finite part of an embedding can be applied to a finite part of another by conjugation, and this always works when a fresh letter may be inserted. The source maps are strong because one map must answer for a whole block that was finished before. So the next try must contain data that is fixed in advance, and that a new letter can violate. A greedily chosen set is such data.

[UNF](../../../principles/unf.md) also requires that undoing jumps leads to a unique root. That form is not treated here.

## 2. Local Partial Swaps

**R.** Given $n\ge3$, $d\ge2$ and a set $F$ of ordered triples of distinct positions in $[2d]$, there are:

* a finite chain $A$. Each letter $a$ names a matching $M_a$ of letters earlier than $a$. Write $s_a$ for the permutation that swaps its pairs and $D_a$ for the set of moved letters;
* sets $X_0\subseteq\cdots\subseteq X_n=A$, with $X_0$ nonempty, whose largest letters $b_0<\cdots<b_n$ strictly increase;
* a set $K$ of **words**. A word is a sequence in $A^d$ *whose first letter is a largest one*. Words are ordered lexicographically. Two words are neighbors if, when the later one is written before the earlier one, every triple in $F$ finds two equal letters, or finds that its first letter swaps the other two.

They satisfy:

1. *(Greedy.)* For $l<n$: $s_a(x)\in X_{l+1}$ for $a,x\in X_l$. A word $w$ over $X_l$ is in $K$ exactly when it has no earlier neighbor in $K$ over $X_{l+1}$.
2. *(Moves.)* For $0\le i<j<n-1$ put $B=[b_i,b_j]$. Some $a\in X_{j+1}$ has $D_a\cap X_{j+1}\ne\varnothing$ and the following properties.
   * For $q\in D_a\cap X_{n-1}$, the pairs of $M_q$ join letters of $B$ to letters above $b_j$, in increasing order. Applying $s_q$ to every letter does not change membership in $K$, for words over $X_{n-1}\cap(A_{<b_i}\cup(B\cap D_q))$.
   * *(One request.)* If $j+1\le l<n-1$, $q\in D_a\cap X_l$ and $x\in B\cap X_l$, then some $r\in D_a\cap X_{l+1}$ has $M_q\subseteq M_r$ and $x\in D_r$.

This is Partial Swaps with one interval, with the words restricted and the matchings required to be increasing.

**Size.** R also asks for $|X_l|\le q_l$, where
$$q_0=1,\qquad q_{l+1}=q_l+1+2n+(1+n^2)q_l^2+d\,q_l^d .$$
So each instance is a finite search, and R is a $\Pi^0_1$ statement. Write $R^-$ for the statement without the size bound. Theorem 4 shows that the bound costs nothing.

**Why "local".** An earlier word has a first letter that is not larger, so all its letters are at most the first letter of the given word. Hence $K$ on words over $A_{\le t}$ depends only on the matchings $M_a$ with $a\le t$. In Partial Swaps an earlier word may contain letters far above those of the given word.

**Example.** Take $n=4$, $d=2$ and $F=\{(2,1,3),(2,1,4)\}$. Let $A=X_4=\{0,\ldots,14\}$, $X_0=\{1\}$, $X_1=\{0,1,2\}$, $X_2=\{0,1,2,6,7,10\}$ and $X_3=\{0,\ldots,13\}$. The nonempty matchings are

| letter | pairs |
|---|---|
| 6 | (1,3) |
| 7 | (1,4) |
| 8 | (1,3), (2,4) |
| 9 | (1,4), (2,5) |
| 10 | (6,8), (7,9) |
| 13 | (11,12) |

For records 0 and 1 (the block $[1,2]$) use $a=10$. For the other two pairs of records use $a=13$, whose members carry empty matchings. In this example they receive no request before the last tested stage. Letters 6 and 7 send 1 to different places. At the next stage 8 extends the first and 9 extends the second so as to cover 2. The greedy set is $(0,0)$ and all $(x,y)$ with $0<y<x$, 92 words. The sizes of $X_0,\ldots,X_3$ are 1, 3, 6 and 14, within the bounds 1, 29, 16017 and 4874357517. The size of $X_4$ is 15, and $q_4>q_3$. If 9 carried $(1,4),(2,3)$ instead, it would send the kept word $(2,1)$ to $(3,4)$, which is not even a word. Part 1 of [check.py](check.py) verifies the example with the size bound, rejects this change, and rejects the change that drops $(2,5)$.

## 3. Attempts at an elementary proof

**Proposition A (no preservation, or no requests; checked by a second reader).** If the sentence about $K$ in rule 2 is dropped, or if the one-request rule is dropped, the rest holds for all $n,d,F$, without the size bound, by finite arguments.

*Proof.* *No requests.* Use the chain of natural numbers. All matchings are empty except $M_2=\{(0,1)\}$. Compute $K$ greedily. Start with $X_0=\{0,1,2\}$. Go from $X_l$ to $X_{l+1}$ by adding swap images, an earlier kept neighbor for each rejected word over $X_l$, and a larger number. Use $a=2$ always. Its members 0 and 1 carry empty matchings. *No preservation.* On the natural numbers, treat the intervals $[u,v]$ one after another. Give each $[u,v]$ two fresh letters above everything used so far, both carrying one increasing matching of all of $[u,v]$ into fresh letters above $v$. Give a third letter the matching that swaps these two. Compute $K$ and sample in the same way, adding these three letters when they are due. Full matchings extend themselves. $\square$

**Proposition B (small source; checked by a second reader).** Change rule 2 to imitate the definition of remarkable literally, with a map from below $b_i$ up to $b_j$. That is, ask for letters $c<e$ in $X_{j+1}$ with $b_{i-1}<c$ (no demand if $i=0$) and $e<b_i$, such that the pairs of $M_q$ join letters of $[c,e]$ to letters of $[b_i,b_j]$, increasingly, with $c$ going to $b_i$ and $e$ to $b_j$ whenever they are covered. $K$ is preserved on words over $A_{<c}\cup([c,e]\cap D_q)$, and requests come from $[c,e]$. Then ZFC proves the statement. Even one actual map per pair $i<j$ suffices.

*Proof.* An instance says that a finite witness exists, so it is enough to prove it in $L$. Assume $V=L$. Use the labels and the greedy set of section 5 and put $b_i=\omega_{i+1}$. Given $i<j$, let $\lambda=\omega_{j+2}$. Take $N\prec L_\lambda$ of size $\omega_i$ with $b_i,b_j\in N$ and $N\cap\omega_{i+1}$ an ordinal $c>b_{i-1}$. By condensation $N$ is isomorphic to some $L_\eta$. Let $g:L_\eta\to L_\lambda$ be the inverse of the collapse, and $g(e)=b_j$. Then $g$ fixes the ordinals below $c$, $g(c)=b_i$, and $e<\eta<\omega_{i+1}=b_i$. Matchings and greedy bits are computed inside $L_\eta$ and $L_\lambda$ by the same formulas with the correct result (section 5), so $g$ preserves them. Use the family of all finite parts of $g$ on $[c,e]$. It has labels below $\omega_{j+2}=b_{j+1}$. Sample as in section 5. $\square$

This is the most useful failure. A local greedy set is as condensable as $L$. In the definition of remarkable, the source is a full rank $V_{\bar\lambda}$. In a finite chain nothing says that the source is full. Moving an actual block *past its own end* does say it, and section 6 recovers inaccessibility from that.

**What ZFC cannot do.** By Theorem 3, if ZFC is consistent then it does not prove R.

**One map for all requests (a comparison, not used).** If one member had to cover all of $B\cap X_{n-1}$, the argument of section 6 would give an *actual* elementary $j:L_\lambda\to L_\theta$ inside the rebuilt model, with critical point $\kappa$ and $\lambda$ above the next cardinals after $\kappa$. Such a map is well known to give 0♯. I did not open a source for this. If that is right, the permission to disagree is what keeps R at the level of cardinals that can exist in $L$.

## 4. Two lemmas on remarkable cardinals

**Definition** ([Wilson](https://arxiv.org/pdf/1807.02207), Definition 1.1, after Schindler). A cardinal $\kappa$ is remarkable if for every ordinal $\lambda>\kappa$ there are $\bar\lambda<\kappa$ and, in a forcing extension, an elementary $j:V_{\bar\lambda}\to V_\lambda$ with $j(\operatorname{crit} j)=\kappa$.

**Absoluteness** ([Dimopoulos, Gitman and Nielsen](https://ar5iv.labs.arxiv.org/html/2109.06079), Lemma 2.1). Let $P$ be a transitive model of ZF without Power Set but with Collection (not only Replacement), plus dependent choice, with $M_1,M_2\in P$ and $M_1$ countable in $P$. If some outer universe has an elementary $j:M_1\to M_2$, then $P$ has one, with the same critical point and the same values at finitely many prescribed points. (A well-founded tree of finite attempts would stay well-founded outside.)

*Collection holds wherever the lemma is used.* There are two kinds of $P$ below. The first is $L_\rho[G]$, where $\rho$ is regular and uncountable in $L[G]$. This is the set of sets of hereditary size less than $\rho$ in $L[G]$, and it satisfies Collection because $\rho$ is regular. The second is $L_\theta[H]$, where $L_\theta$ is elementarily equivalent to $L_\lambda$ for a regular uncountable cardinal $\lambda$ of $L$. Collection holds in $L_\lambda$ for the same reason. It is a scheme of first-order sentences, so it holds in $L_\theta$, and set forcing preserves it. Both ground models satisfy $V=L$, so the extensions satisfy Choice.

For an $L$-cardinal $\lambda>\kappa$ let $E(\kappa,\lambda)$ be the following statement about $L$: the collapse $\operatorname{Col}(\omega,\lambda)$ forces over $L$ that there are $\theta$ and an elementary $j:L_\lambda\to L_\theta$ with critical point $\kappa$ and $j(\kappa)>\lambda$.

*Two remarks.* (i) By Absoluteness, if any outer universe has such a $j$ with target $L_\theta$, then $E(\kappa,\lambda)$ holds: collapse $\lambda$ generically over that universe and take $P=L_\rho[G]$ for a large $L$-regular $\rho$. This gives some condition that forces it. The collapse is homogeneous, so all conditions do. (ii) One can then take $\theta<(\lambda^+)^L$. In $L[G]$ take a countable elementary submodel of $L_\theta$ that contains $\lambda+1$ and the range of $j$, and collapse it. The collapse fixes the ordinals up to $\lambda$, so $\kappa$ still goes above $\lambda$. Hence $E(\kappa,\lambda)$ can be read off in $L_{(\lambda^{++})^L}$.

**Lemma 1.** If $\kappa$ is remarkable, then $E(\kappa,\lambda)$ holds for every $L$-cardinal $\lambda>\kappa$.

*Proof.* Otherwise let $\lambda$ be the least failure and let $\mu>\lambda$ be a limit cardinal of $V$. By (ii), $V_\mu$ defines $\lambda$ from $\kappa$. In a forcing extension take $\bar\mu<\kappa$ and $j:V_{\bar\mu}\to V_\mu$ with $j(c)=\kappa$, $c=\operatorname{crit}j$. Then $\lambda=j(\bar\lambda)$, where $V_{\bar\mu}$ thinks that $\bar\lambda$ is the least failure for $c$. By elementarity $V_{\bar\mu}$ has cardinals above each of its ordinals and contains $L_{(\bar\lambda^{++})^L}$, so $E(c,\bar\lambda)$ really fails. But $j$ restricts to an elementary map $L_{\bar\lambda}\to L_\lambda$ with critical point $c$ and $j(c)=\kappa>\bar\mu>\bar\lambda$. By (i), $E(c,\bar\lambda)$ holds. $\square$

**Lemma 2.** Assume $V=L$. If $E(\kappa,\lambda)$ holds for every cardinal $\lambda>\kappa$, then $\kappa$ is remarkable.

*Proof.* Let $\eta>\kappa$ and $\lambda=|V_\eta|^{++}$. In a generic extension take $j:L_\lambda\to L_\theta$ with critical point $\kappa$ and $j(\kappa)>\lambda$. Then $\theta>\lambda$, so $V_\eta\in L_\lambda\subseteq L_\theta\subseteq V$ and $L_\theta$ computes $V_\eta$ correctly. The restriction of $j$ to $V_\eta$ is elementary into $j(V_\eta)$, which is $V_{j(\eta)}$ in the sense of $L_\theta$. It sends its critical point $\kappa$ to $j(\kappa)$. As $\lambda$ is regular, $L_\lambda$ and hence $L_\theta$ satisfy ZF without Power Set, with Collection. By Absoluteness applied to $L_\theta[H]$, with $H$ generic for $\operatorname{Col}(\omega,V_\eta)$, the model $L_\theta$ satisfies: "for some $\eta'<j(\kappa)$, $\operatorname{Col}(\omega,V_{\eta'})$ forces an elementary $V_{\eta'}\to V_{j(\eta)}$ that sends its critical point to $j(\kappa)$", witnessed by $\eta'=\eta$. So $L_\lambda$ satisfies the same with $\kappa,\eta$ for $j(\kappa),j(\eta)$. That is the demand for $\eta$. $\square$

So in $L$ a cardinal is remarkable exactly when $E(\kappa,\lambda)$ holds for all cardinals $\lambda>\kappa$. This agrees with the published equivalence of remarkable, virtually strong and "faintly strong" (same paper, Theorem 3.4, due to Gitman and Schindler).

## 5. Upper bound

**Theorem 2 (checked by a second reader, assuming the published results cited).** For each $n\ge3$, ZFC with at least $n-2$ remarkable cardinals proves R for this $n$ and all $d,F$.

*Proof.* An instance is a bounded search, so it may be proved in $L$. By Lemma 1, we may work in $L$ with cardinals $\kappa_0<\cdots<\kappa_{n-3}$ such that $E(\kappa_i,\lambda)$ holds for all cardinals $\lambda>\kappa_i$. By Lemma 2 they are remarkable in $L$, hence inaccessible there ([Wilson](https://arxiv.org/pdf/1807.02207), page 2). Assume $V=L$.

**Labels.** The alphabet is the class of ordinals. Let $e(\xi)$ be the $\xi$-th set in the canonical well-order of $L$. Write a letter as $3\xi+\varepsilon$ with $\varepsilon\in\{0,1,2\}$.

* If $\varepsilon\in\{1,2\}$ and $e(\xi)=(\mathcal C,p,\gamma)$, where $\gamma$ is an ordinal, $\mathcal C$ is a set of finite matchings of ordinals, $p\in\mathcal C$, and all letters of $p$ are below $3\xi$: the letter carries $p$.
* If $\varepsilon=0$ and $e(\xi)=(\mathcal C,\gamma,\gamma')$: the letter carries all pairs $(3\zeta+1,3\zeta+2)$ with $3\zeta+2<3\xi$, $e(\zeta)=(\mathcal C,p,\gamma)$ and $p\in\mathcal C$.
* All other letters carry the empty matching.

Given a nonempty $\mathcal C$, choose $\gamma$ above all letters of its members. Then the index of $(\mathcal C,p,\gamma)$ is at least $\gamma$, so both its letters carry $p$. Choose $\gamma'$ above all these letters. Then the letter for $(\mathcal C,\gamma,\gamma')$ has as its moved letters exactly two labels for each member of $\mathcal C$. Call this letter **a name of $\mathcal C$**. If $\mathcal C\in L_\rho$ for an uncountable cardinal $\rho$, all these letters can be found below $\rho$.

**Greedy set.** Words over the ordinals, first letter largest, are well-ordered, and each has only a set of predecessors. Let $K$ be the greedy set: a word is in $K$ exactly when it has no earlier neighbor in $K$.

**Locality.** The matchings, and $K$ on words with first letter $u$, are defined by recursions on sets that use only letters up to $u$. So they have one uniform $\Delta_1$ definition, and every $L_\theta$ that is elementarily equivalent to some $L_\lambda$ with $\lambda$ an uncountable cardinal computes them correctly: the computations exist in it and are upward absolute. Therefore, if $j:L_\lambda\to L_\theta$ is elementary in any outer universe, then $w\in K$ if and only if $j(w)\in K$, for all words $w$ over $\lambda$. No predicate has to be named, and this is why a remarkable cardinal is enough.

**Families.** Let $b_i=\kappa_i$ for $i\le n-3$ and let $b_{n-2}<b_{n-1}<b_n$ be cardinals above them, chosen so that always $b_{i+1}>b_i^{+++}$. (For $i+1\le n-3$ this is automatic.) For $i<j<n-1$ let $\lambda=b_j^+$. By $E(b_i,\lambda)$ and remark (ii), fix a name $\dot\jmath$ that $\operatorname{Col}(\omega,\lambda)$ forces to be an elementary map $L_\lambda\to L_\theta$ with $\theta<\lambda^+$, critical point $b_i$ and $\dot\jmath(b_i)>\lambda$. Let $\mathcal C_{ij}$ be the set of finite $p$ such that **some one condition** forces $p$ to be part of the graph of $\dot\jmath$ on $[b_i,b_j]$.

* All inputs are at most $b_j$ and all outputs exceed $b_j$, so $p$ is a matching, in increasing order. The empty matching is in $\mathcal C_{ij}$.
* *One request.* Given $p\in\mathcal C_{ij}$ and $x\in[b_i,b_j]$, strengthen the condition for $p$ until it decides $\dot\jmath(x)$. The result is a member that contains $p$ and covers $x$.
* *Preservation.* Let $q$ carry $p\in\mathcal C_{ij}$ and let $w$ be a word over $b_i\cup(D_q\cap[b_i,b_j])$. In an extension where $p\subseteq\dot\jmath$, the word $s_q(w)$ is $\dot\jmath(w)$. By locality, $w\in K\iff s_q(w)\in K$.

$\mathcal C_{ij}$ is a subset of $L_{\lambda^+}$, so it is in $L_{\lambda^{++}}$, and $\lambda^{++}=b_j^{+++}<b_{j+1}$. So it has a name $a_{ij}<b_{j+1}$, and all letters moved by $a_{ij}$ are below $a_{ij}$.

**Stages.** Let $X_0=\{b_0\}$. For $l<n$ let $X_{l+1}$ consist of

* $X_l$ and the letters $s_a(x)$ for $a,x\in X_l$;
* the letters of one earlier kept neighbor for each word over $X_l$ that is not in $K$;
* if $1\le l<n-1$: for each $i<l$ the letter $a_{il}$ and one moved letter of it that carries the empty matching;
* if $l<n-1$: for all $i<j<l$, $q\in D_{a_{ij}}\cap X_l$ and $x\in[b_i,b_j]\cap X_l$, a letter $r\in D_{a_{ij}}$ with $M_q\subseteq M_r$ and $x\in D_r$;
* the record $b_{l+1}$.

Every letter except $b_{l+1}$ is below $b_{l+1}$. An earlier neighbor has no letter above those of the given word, $s_a(x)\le\max(a,x)$, the $a_{il}$ lie below $b_{l+1}$, and moved letters lie below the letter that moves them. So $\max X_{l+1}=b_{l+1}$. The sizes obey the bound $q_l$.

**Restriction.** Let $A=X_n$. Keep only the pairs with both letters in $A$ and the words of $K$ over $A$. For letters $a,x\in X_{n-1}$ the partner $s_a(x)$ is in $A$, so nothing changes for them. Whether two words over $A$ are neighbors depends only on pairs in $A$. So rule 1 holds: a rejected word over $X_l$ has its witness over $X_{l+1}$, and a kept word has no earlier kept neighbor at all. In rule 2, the letter $a_{ij}$, the tested members $q$ and the tested words are over $X_{n-1}$. The images are in $A$, and restriction keeps inclusions of matchings. $\square$

**Corollary (checked by a second reader, assuming the results cited).** ZFC with 0♯ proves R. By [How many destinations?](../../woodin/partial-swaps/destinations.md#a-substantially-lower-upper-bound-for-the-uncapped-problem) it proves Partial Swaps, and by section 7 Partial Swaps implies R over ZFC.

## 6. Lower bound

**Theorem 3 (checked by a second reader, assuming the absoluteness lemma cited).** ZFC proves: $R^-$ implies $\operatorname{Con}(\mathrm{ZFC}+\text{at least }r\text{ remarkable cardinals})$ for every $r$.

The plan is that of [virtual.md, sections 4 and 5](../../woodin/partial-swaps/virtual.md#4-from-the-finite-problem-to-a-linear-order-with-partial-symmetries). Every quantifier is now bounded, and the block map no longer respects truth in the whole order. So the set-theoretic part is different and is given in full.

### 6.1 The limit order

Fix $d,F$. Take witnesses for $n=3,4,\ldots$, a nonprincipal ultraproduct, and let $L$ be the union of its stages of standard index. (In this section $L$ is this order. The constructible universe of a model $N$ is written $L^N$.) $L$ is closed under the swaps, and the records $b_0<b_1<\cdots$ are cofinal in it. Words over $L$ satisfy the full greedy equation: $w\in K$ iff $w$ has no earlier neighbor in $K$. Indeed, the letters of two words lie in one standard stage, and a witness for a rejected word appears one stage later. For $i<j$ there is $a\in L$, $a\le b_{j+1}$, such that $D_a\cap L\ne\varnothing$ and each $q\in D_a\cap L$ gives a partial map
$$f_q(x)=s_q(x)\quad\text{on}\quad L_{<b_i}\cup([b_i,b_j]\cap D_q).$$
It is increasing, fixes $L_{<b_i}$, sends its other inputs above $b_j$, and preserves membership in $K$ in both directions. Given $q$ and $x\in[b_i,b_j]$, some $r\in D_a\cap L$ has $f_q\subseteq f_r$ and $x\in\operatorname{dom}f_r$. Nothing says that $L$ is well-founded.

### 6.2 Bounded formulas from one graph

Write $D(x,y,z)$ for "two of the letters agree, or $x$ swaps $y$ and $z$". For a letter $u$ and a formula $\phi$ in $<$ and $D$, let $\phi^{\le u}$ be $\phi$ with all quantifiers restricted to letters $\le u$.

**Claim.** For every finite list of formulas $\phi^{\le u}(\vec x)$ with $\vec x\le u$, which may also use relations defined by recursion along $L$ whose clauses at stage $r$ have bounded quantifiers and refer to stages below $r$, there are $d$, $F$ and finitely many tag letters such that each truth value is the $K$-bit of a word formed from $u$, the tags, $\vec x$, and padding by a tag.

This is the coding of virtual.md, section 4. It is repeated here with the changes that words with first letter largest require.

* **Layout.** A word is a *head* followed by a *suffix*. The head has slots for $u$ (first), the tags, phase, stage, gate, comparison, flag and data. Control values are tags. All letters are at most $u$, and $u$ is at least all tags.
* **Transitions.** $F$ describes finitely many allowed transitions from a later word to an earlier one. A transition checks the source's controls, copies the tags, and prescribes the target slots except those left free. The source suffix is never tested. Every transition changes the head, so whether the target is earlier depends only on the heads. Hence the bit at a head does not depend on the suffix, and it says that no allowed earlier target head has bit 1.
* **Equality.** $U(x,y,z)=D(x,y,z)\wedge D(y,x,z)$ says that two of the three letters agree, because a swapping letter is later than the letters it swaps. $U(x,y,p)$ for three distinct tags $p$ says $x=y$.
* **Disjunctions.** To express "$x=y$ or $z=w$" use five disjoint pairs $(p,q)$ of tags and, for each pair, auxiliary letters $b,t,v$ in the target suffix with $U(p,q,b)$, $U(x,y,t)$, $U(z,w,v)$, $U(t,p,b)$, $U(v,q,b)$. If both equalities fail, one tag pair avoids all four arguments. Then $t\in\{x,y\}$ and $v\in\{z,w\}$, which forces $b=p$ and $b=q$. If $x=y$ take $(b,t,v)=(q,p,z)$. If $z=w$ take $(b,t,v)=(p,y,q)$.
* **Choosing a transition.** Say there are transitions $1,\ldots,k$, each a conjunction of atoms. Fix two different tags $g,h$ and a chain $e_0=g,e_1,\ldots,e_k=h$, where $e_1,\ldots,e_{k-1}$ are auxiliary letters. Call $e_{c-1}=e_c$ the *link* of transition $c$. For every atom of transition $c$ demand "the atom, or the link of $c$". If each transition had a false atom, all links would hold and $g=h$. Conversely, if all atoms of transition $c$ are true, put $e_0=\cdots=e_{c-1}=g$ and $e_c=\cdots=e_k=h$. Then all links but that of $c$ hold, and every demand is met. So **in every use of the disjunction gadget the second equality $z=w$ is a link, and $z,w$ can be taken among the tags $g,h$.** The demand "$D(x,y,z)$ or the link" becomes $D(x,y,z')$ together with "$z'=z$ or the link", with a fresh $z'$. Take $z'=z$ if the atom is true, and $z'=y$ if the link holds.
* **The auxiliary letters must be at most the first letter of the target.** So every equality atom has a target slot as its $y$, and $D$-atoms are asked only about target slots, after copying. (A source control is compared with the target's copy of a tag.) Then all auxiliary letters are tags or target letters. Indeed the gadget for an equality atom uses $q,p,z$ or $p,y,q$, with $z$ a link letter and so a tag, and $y$ a target letter. The letter $z'$ is $z$ or $y$, both target letters. The gadget for "$z'=z$ or the link" uses $q,p$ and a link letter, or $p,z,q$. The target contains a copy of every tag, so the tags are at most its first letter too. Part 3 of [check.py](check.py) confirms the gadget.
* **Logic.** Gates decrease within a stage. A terminal without transitions has bit 1. A conditional transition to a lower terminal tests an atom. NOR gives all Boolean combinations. To test $x<y$, start with comparison slot $y$ and allow a target with the same gate, comparison slot $x$ and a higher flag. It is earlier exactly when $x<y$. Leaving one target data slot free gives an existential quantifier. Since the target is a word with first letter $u$, **the quantifier is bounded by $u$**.
* **Calls.** An earlier definition has a lower phase. A recursive call goes to the top gate of the same phase at a smaller stage. Both keep the first letter $u$. Unused data slots hold the least tag.

  Note by Claude (claude-opus-5-6), 2027-01-01: one condition is missing here. A recursive call is made only from a gate below the top gate. Then a target at the same or a later stage is a later word than the source, so exactly the calls to smaller stages count, and the head always changes. Without the condition some bits are wrong ([report](../../../reviews/search-virtual-notions/review-e.md), finding 1). [virtual.md](../../woodin/partial-swaps/virtual.md), section 4, which this section adapts, states it ("from a lower gate"). No reader has yet checked this note.

* **Calls that lower the first letter.** A call may also go from $u$ to a data letter $u'<u$ as the new first letter. Such a target is earlier, whatever its other letters are. But it is a word only if all its letters are at most $u'$. If a tag or a copied argument were larger than $u'$, there would be no target at all. The calling gate would then have bit 1, and the called relation would read as false for a wrong reason. So such a call is always **guarded**. Let $G(u',\vec x)$ say that $u'$ is at least every tag and at least every argument $\vec x$ that is passed on. This is a Boolean combination of tests $x<y$ and $x=y$ between letters at most $u$, so it is coded with first letter $u$ and needs no such call. In place of the called relation $R^{u'}(\vec x)$ we always use $G(u',\vec x)\wedge R^{u'}(\vec x)$. When $G$ holds, the target is a word, and its auxiliary letters, being tags or target letters, are at most $u'$.
* **Smaller bounds without such calls.** A formula $\phi^{\le v}$ or $\phi^{<v}$ with $v<u$ is written with explicit bounds, "there is $y$ with $y\le v$ and …", and keeps the first letter $u$. This needs no guard, and $v$ may lie below the tags. The clause for active letters in 6.3 is used in this form. Calls that lower the first letter occur only in the next comparison of levels.

*Least letters.* If $\{x\le u:\phi^{\le u}(x,\vec p)\}$ is nonempty, it has a least letter. Add the recursive relation $C(x)\leftrightarrow\phi(x)\wedge\neg\exists y<x\,C(y)$. If $\phi(x)$ holds, then $C$ holds at $x$ or earlier. If $C(x)$ holds, then no $z<x$ satisfies $\phi$, since otherwise $C$ would hold at $z$ or earlier.

*Local recursions.* Call a recursion local if the quantifiers of its clause are bounded by the arguments (the stage is one of them). For a first letter $u$ at least all tags, let $R^u$ be its relation as computed by words with first letter $u$, on arguments at most $u$. *The answer does not depend on $u$:* if $u'<u$ are both at least all tags, then $R^{u'}(\vec x)\iff R^u(\vec x)$ for all $\vec x\le u'$. Treat the recursions in the order of their phases, so that this is known for all relations defined earlier. Suppose it fails. The stages $r\le u'$ at which some arguments at most $u'$ get different answers form a nonempty set. It is defined at level $u$, with $u'$ as a parameter, by a call that lowers the first letter to $u'$. The guard of this call is true, since $u'$ is at least all tags and all arguments. By the last item there is a least such stage $r$. At $r$ both versions apply the same clause. Its quantifiers range over letters at most $u'$ in both. Its references to $R$ are to stages below $r$ with arguments at most $u'$, where the versions agree. So they give the same answer at $r$, a contradiction. We write $R(\vec x)$ for the common answer. For arguments below the largest tag, take the largest tag as first letter.

**Consequence.** Fix a finite list $\Phi$ of such formulas and the graph that codes them. Discard the finitely many records not above the tags. For $i<j$ and every map $f=f_q$ of the family:
$$\phi^{\le u}(\vec x)\iff\phi^{\le f(u)}(f(\vec x))\qquad(\phi\in\Phi,\ u,\vec x\in\operatorname{dom}f).\tag{1}$$
For $u<b_i$ there is nothing to show. Note that $u$ itself moves. So $f$ compares the order up to $u$ with the order up to $f(u)$. It need not respect formulas with unbounded quantifiers.

### 6.3 Pairs and sets

**Pairs.** Write $(x',y')\prec(x,y)$ for the order of pairs by maximum and then lexicographically. Define $Q(x,y,r)$ by the local recursion on $r$: every $s<r$ has $Q(x',y',s)$ for some $(x',y')\prec(x,y)$, and every $(x',y')\prec(x,y)$ has $Q(x',y',s)$ for some $s<r$. Say that $r$ codes $(x,y)$.

1. *No pair has two codes.* Otherwise take the least $r$ that codes a pair $w$ with an earlier code $s<r$. By the clause at $r$, $s$ codes some $w'\prec w$. By the clause for $w$ at $s$, $w'$ has a code $s'<s$. So $s$ codes a pair with an earlier code, and $s<r$, a contradiction. It follows that no $r$ codes two pairs $w'\prec w$, since the clause for $w$ would give $w'$ an earlier code. So coding is an order isomorphism between an initial segment of letters and an initial segment of pairs.
2. *Pairs below $b_i$ have codes below $b_i$.* Otherwise let $w=(x,y)$ be the least exception. Its predecessors have codes below $b_i$. No letter below $b_i$ codes $w$ or a later pair, since then $w$ would have a code below $b_i$. If some letter below $b_i$ coded nothing, the least such letter would satisfy the clause for $w$ and code $w$. So every letter below $b_i$ codes a predecessor of $w$, and $b_i$ satisfies the clause: $Q(x,y,b_i)$. Take a map $f$ of a family for $(i,i+1)$ that covers $b_i$. By (1), $Q(x,y,f(b_i))$, so $w$ has two codes. Contradiction.
3. Write $p(x,y)$ for the code. Then $\max(x,y)\le p(x,y)$. If not, let $m=\max(x,y)>r=p(x,y)$. For $z<m$ the pair $(z,0)$ precedes $(x,y)$, so $g(z)=p(z,0)<r$ is defined and strictly increasing, and $g(r)<r$. For the least $z<m$ with $g(z)<z$ we get $g(g(z))<g(z)$, a contradiction. In particular $o(z):=p(z,0)\ge z$.
4. *Every letter below $b_i$ is a code.* If $r_0<b_i$ is the least that is not, then no later letter is, so $o(r_0)<r_0$, against 3.

Call the letters $o(r)$ reserved.

**Sets.** Fix a finite list of formulas as instructions. By a local recursion on $\alpha$ define when $\alpha$ is active, $U_0(\alpha)$, and its members, $x\mathrel E\alpha$.

* $\alpha=o(r)$ is active with members $o(s)$, $s<r$.
* Otherwise $\alpha=p(t,z)$ with $z\ne0$. Let $z$ code, by iterated pairs, an instruction $\phi$ (with a nonzero tag), a letter $u$ and parameters $\vec q<u$. If $u<\alpha$, the proposed members are the active $x<u$ with $\phi^{<u}(x,\vec q)$. Here $\phi$ may use $<,D,Q,U_0,E$. Let $\alpha$ be active with these members, unless $z$ is no such code, or an earlier active letter has the same members, or the members are exactly an initial segment of the reserved letters. In these cases $\alpha$ is inactive.

So distinct active letters have distinct members, and members are earlier letters.

5. *Coding.* If $u<b_i$ and $\vec q<u$, then $\{x<u\text{ active}:\phi^{<u}(x,\vec q)\}$ is the member set of an active letter below $b_i$, for each instruction $\phi$. Take $z$ as above. By 2, $z<b_i$ and $\alpha=p(u,z)<b_i$, and $\alpha>p(u,0)\ge u$. If $\alpha$ is inactive, either an earlier active letter has these members, or they are an initial segment of reserved letters below $u$. The latter is the member set of $o(r)$ for the least $r$ with $o(r)$ not in it, and $r\le u$.
6. *Bounded subsets do not escape.* If $y$ is active and all its members are below some $v<b_i$, then $y<b_i$. Suppose $y\ge b_i$, and choose $j>i$ with $y\le b_j$. Take $f$ in a family for $(i,j)$ that covers $y$. Then $f(y)>b_j\ge y$ is active, its members are below $f(v)=v$, and for $x<v$ we have $x\mathrel Ey\iff x\mathrel Ef(y)$, because $f(x)=x$. So $y$ and $f(y)$ are distinct active letters with the same members. Contradiction. (All fixed $x<v$ may be used in the one map $f$, since $f$ is the identity on all of $L_{<b_i}$.)

**One structure.** Consider the language $<,D,Q,U_0,E$ with constants $\beta_0<\beta_1<\cdots$, and the following axiom schemes: $<$ is a linear order; the basic facts on $D$ listed below; least letters for bounded formulas; the clause for $Q$ and facts 1 to 4; extensionality; "if $x\mathrel Ey$, then $x$ and $y$ are active and $x<y$"; the rows of reserved letters; facts 5 and 6, with $\beta_i$ for $b_i$; and, for each finite list $\Phi$ of bounded formulas in the whole language and each $i<j$, a letter $a<\beta_{j+2}$ whose nonempty family has the properties of 6.1 and satisfies (1) for $\Phi$. The letter $a$ may depend on $\Phi$.

**Correction by Codex (GPT-6), 2027-01-01, draft.** In (1) take formulas only in $<,D,Q,U_0,E$. Keep the record constants in the surrounding axioms. Pass any record used as data as an argument in the domain, and send it to its image. Otherwise $x=\beta_i$ at $x=u=\beta_i$ forces a map covering $\beta_i$ to fix it, contradicting the move above $\beta_j$. This correction and the dated repair in §6.2 are both needed. See the [Codex report](../../../reviews/2027-01-01-codex-local-words.md) for the corrected compactness argument and its uses.

The *basic facts on $D$* are: $D(x,y,z)$ holds when two of the letters agree; $D(x,y,z)$ implies $D(x,z,y)$; if $x,y,z$ are distinct and $D(x,y,z)$ holds, then $y<x$ and $z<x$ (moved letters are earlier than the letter that moves them); if also $D(x,y,z')$ holds with $z'\ne x,y$, then $z=z'$ (a letter has at most one partner). They hold in every finite witness, and hence in every limit order of 6.1. They say that each letter $q$ names a matching of earlier letters. So in the new structure $D_q$, $s_q$ and $f_q$ are defined from $D$ by bounded formulas, and $f_q$ is a function with values below $q$ on the letters it moves.

Finitely many of these axioms hold in some $L$ as above with $\beta_i=b_{h+i}$ for a fixed $h$, if the graph is chosen for all the formulas that occur. By compactness there is one structure that satisfies them all. Every axiom is of one of two kinds. Either it speaks only about letters below one $\beta_k$, where $k$ depends on the axiom. Or it says something about all letters $\vec x$, and its other quantifiers are bounded by letters among $\vec x$ or by some $\beta_k$. Linearity of the order, the facts on $D$, least letters and extensionality are of the second kind. Axioms of both kinds stay true if we keep exactly the letters that lie below **at least one** of $\beta_0,\beta_1,\ldots$ and discard the others. No fixed $k$ is chosen here. In the result the letters $\beta_k$ are cofinal. Write $L$ again for it.

### 6.4 Models of ZFC

Let $N_i$ be the active letters below $\beta_i$ with the relation $E$. It is a transitive part of $N_k$ for $i<k$.

**Claim.** For $i\ge1$, $N_i$ satisfies ZFC, with Separation and Replacement also for formulas that use $<,D,Q$.

* $\beta_i$ has no predecessor. If $\beta_i=s+1$, a map covering $\beta_i$ fixes $s$ and would give $f(\beta_i)=s+1$ by (1).
* Extensionality is clear. Foundation holds because nonempty bounded definable sets have least letters. Pairing and Union follow from fact 5.
* *Separation.* A subset of $x\in N_i$ that is definable over $N_i$ is given by an instruction with $u=\beta_i$. By fact 5 at $i+1$ it is coded, and by fact 6 the code is below $\beta_i$.
* *Infinity.* $o(\beta_{i-1})<\beta_i$ is the set of all $o(s)$ with $s<\beta_{i-1}$. It contains the empty set $o(0)$ and is closed under the map $o(s)\mapsto o(s+1)=o(s)\cup\{o(s)\}$.
* *Replacement.* Let $\phi^{<\beta_i}(w,z,\vec p)$ define a function on the members $w$ of $x$, and suppose that its values are unbounded in $\beta_i$. Let $f$, in a family for $(i,i+1)$, cover $\beta_i$. By (1) the same formula at level $f(\beta_i)$ defines a function on the members of $x$ whose values are unbounded in $f(\beta_i)$. So some $w$ has there a value $z\ge\beta_i$. But at level $\beta_i$ it has a value $z_0<\beta_i$. By (1), with $w,z_0,\vec p$ fixed, $z_0$ is also a value at level $f(\beta_i)$. This contradicts uniqueness. So the values are bounded, and the range is coded as in Separation.
* *Power Set.* By fact 6, all active $y\subseteq x$ are below $\beta_i$. Suppose they are unbounded in $\beta_i$. Let $f$ cover $\beta_i$. By (1) the active subsets of $x$ below $f(\beta_i)$ are unbounded in $f(\beta_i)$. So one of them is at or above $\beta_i$, against fact 6. Hence they are bounded and coded by one letter.
* *Choice.* From a family of disjoint nonempty sets take the least letter of each.

The ordinals of $N_i$ are the $o(s)$ with $s<\beta_i$. These are transitive sets, linearly ordered by $E$. A least other ordinal would have as members an initial segment of reserved letters, and then it would be reserved.

If $1\le i<k$, then $N_i$ is $V_{o(\beta_i)}$ in the sense of $N_k$. It is transitive, contains every subset in $N_k$ of each of its members (fact 6), satisfies ZFC, and has the ordinals below $o(\beta_i)$.

### 6.5 The family as a forcing

Let $m\ge2$, $1\le i<m$, and let $N=N_{m+2}$, $\kappa=o(\beta_i)$, $\mu=o(\beta_m)$. So $N_m=V_\mu^N$ is a model of ZFC, and $\mu$ is a strong limit cardinal in $N$.

**Claim.** In $N$, $E(\kappa,\lambda)$ holds for every $L^N$-cardinal $\lambda$ with $\kappa<\lambda<\mu$.

Let $e$ be the canonical enumeration of $L^N$, so $e$ maps $\lambda$ onto $L_\lambda$. Let $\Phi$ contain the following formulas at level $u=\beta_m$, read in $N_u$, the active letters below $u$. Their ordinal arguments $\lambda,x,y,s,\ldots$ are entered as the letters $t$ with $o(t)$ equal to the ordinal. (The function $o$ is itself a bounded formula, and $\Phi$ also contains "$o(t)<u$ for all $t<u$".)

* A finite part $\chi$ of ZFC that suffices to define $e$, $L_\lambda$ and satisfaction in sets, and to prove their absoluteness.
* "$e(x)\in L_\lambda$", "$e(x)=\xi$", "$e(x)=e(y)$", and "$x\in y$".
* "$e(s)$ is a finite sequence of length $k$ of elements of $L_\lambda$", and "its $l$-th entry is $e(x)$".
* "$L_\lambda$ satisfies the formula with code $\psi$ at the sequence $e(s)$".

Take the letter $a<\beta_{m+2}$ for $(i,m)$ and $\Phi$. Every label $b\in D_a$ and every value $f_b(x)$ is below $a$. By Separation and Replacement in $N$ for formulas with $<$ and $D$, **the collection of the maps** $g_b:o(x)\mapsto o(f_b(x))$, restricted to inputs $o(x)\le\lambda$, **is a set $\mathcal P$ of $N$**. By the axioms, and since a member may first be extended to cover $\beta_m$ and the letter of $\lambda$, we may assume that all members of $\mathcal P$ come from maps that cover these two. Each member is increasing, fixes ordinals below $\kappa$, sends the others above $\mu$, and preserves the relations in $\Phi$ for arguments at most $\lambda$. On the target side the relations are read in $N_{f(\beta_m)}$. That is a transitive set of $N$ that satisfies $\chi$ by (1), so there they have their true meaning, with $g(\lambda)$ for $\lambda$. Codes of formulas, lengths and places in sequences are natural numbers of $N$. They are below $\kappa$ and fixed. Every member can be extended to any further ordinal $\le\lambda$.

**Detail by Codex (GPT-6), 2027-01-01, draft.** A family name $a$ need not be active. In $N_k$ use the ordinal $o(a)$ for it. Interpret letter variables by ordinals, with the letter $t$ represented by $o(t)$, and use $D$ on the decoded indices. Separation with these predicates follows directly. Translate a formula back to the order below $\beta_k$ with set variables restricted to active letters, letter variables unrestricted there, and the correspondence expressed by $Q(t,0,z)$. For a subset of an existing set, fact 5 at $k+1$ with instruction bound $\beta_k$ supplies a code, and fact 6 at $k$ puts it in $N_k$. Thus in $N=N_{m+2}$ one can first separate each graph from $(\lambda+1)\times o(a)$ and then separate the graphs so obtained from its power set, quantifying over eligible members by their ordinal indices. This avoids assuming that a letter naming a map or a family is itself a set of $N$.

In $N$, force with $\mathcal P$, where larger maps are stronger. The one-request property says that for each ordinal $\xi\le\lambda$ the members covering $\xi$ are dense. So the generic filter gives a total increasing $g:\lambda+1\to\mathrm{Ord}$. Any finitely many inputs are covered by one member, so $g$ has all the properties above. Members of different filters may disagree. Put
$$h(e(\xi))=e(g(\xi))\qquad(\xi<\lambda).$$
Then $h$ is a well-defined map from $L_\lambda$ to $L_{g(\lambda)}$. If $e(s)$ is a finite sequence with entries $e(\xi_l)$, then $e(g(s))$ is a sequence of the same length with entries $e(g(\xi_l))$. Therefore preservation of satisfaction makes $h$ elementary. On ordinals $\xi<\lambda$ we have $h(\xi)=g(\xi)$. So the critical point is $\kappa$, and $h(\kappa)>\mu>\lambda$. By remark (i) of section 4, applied in $N$, $E(\kappa,\lambda)$ holds. This proves the claim.

Since $\mu$ is a limit cardinal in $N$, remark (ii) shows that $L_\mu^N$, the constructible universe of $N_m$, satisfies $E(\kappa,\lambda)$ for all its cardinals $\lambda>\kappa$. It is a model of ZFC and $V=L$. By Lemma 2, $o(\beta_1),\ldots,o(\beta_{m-1})$ are remarkable in it. Take $m=r+1$. $\square$

## 7. Calibration

Let $T_{\rm rem}$ be ZFC together with the axioms "there are at least $r$ remarkable cardinals", one for each standard $r$.

**Theorem 4 (checked by a second reader, assuming the published results cited).** ZFC proves that R, $R^-$ and $\operatorname{Con}(T_{\rm rem})$ are equivalent.

*Proof.* R implies $R^-$. By Theorem 3, $R^-$ gives the consistency of each finite part of $T_{\rm rem}$, hence of $T_{\rm rem}$. Conversely, suppose that R fails at $(n,d,F)$. The failure is the outcome of a bounded search, so it is provable in arithmetic. By Theorem 2, $T_{\rm rem}$ proves R for this $n$. So $T_{\rm rem}$ is inconsistent. $\square$

For fixed $n$ the two directions do not match, and no claim is made.

**Proposition C (strictly below Partial Swaps; checked by a second reader, assuming the results cited).** ZFC with one virtually Woodin cardinal proves $\operatorname{Con}(\mathrm{ZFC}+R)$. Hence over ZFC Partial Swaps implies R. If ZFC + R is consistent, it does not prove Partial Swaps.

*Proof.* Let $\delta$ be virtually Woodin. Then $\delta$ is inaccessible, and unboundedly many $\kappa<\delta$ have, for each regular $\theta\in(\kappa,\delta)$, a generic elementary $H_\theta\to H_\nu$ with critical point $\kappa$ that sends $\kappa$ above $\theta$ ([definition page](../../../definitions/virtually-woodin.md)). Restrict it to $L_\lambda$ for an $L$-cardinal $\lambda<\theta$. By remark (i), $E(\kappa,\lambda)$ holds for all $L$-cardinals $\lambda\in(\kappa,\delta)$. By Lemma 2 these $\kappa$ are remarkable in $L_\delta$, which is a model of ZFC. So $\operatorname{Con}(T_{\rm rem})$ holds, hence R, and R holds in $V_\delta$ too. This proves the first sentence. Partial Swaps implies over ZFC the consistency of ZFC with one virtually Woodin cardinal ([virtual.md](../../woodin/partial-swaps/virtual.md), section 6). That theory proves R, and a false $\Pi^0_1$ sentence would be refutable, so R is true. If ZFC + R proved Partial Swaps, it would prove this consistency statement, hence its own consistency. $\square$

## 8. Judged by the project's criteria

Numbers refer to [method/criteria.md](../../../method/criteria.md).

| criterion | verdict for R |
|---|---|
| 1, 5 short, few natural rules | Middling. One chain, one greedy rule, one rule for moves. It is shorter than Partial Swaps (no intervals, no frozen parameters), but longer than Deletion. |
| 2 interesting without set theory | Partly. "Can a block be moved past its end, one letter at a time, without changing a greedy set?" makes sense by itself. |
| 3 finite | Yes. With the size bound it is $\Pi^0_1$. |
| 4 not a model in disguise | The same objection as for Partial Swaps: the greedy rule can carry out bounded recursion, and the lower bound uses this. The statement itself asks for no membership relation, truth or witnesses. |
| 6 quantifiers | For every input a bounded search succeeds. |
| 7, 8 surprise, symmetry | The objects are simple. The symmetry is imposed by rule 2 and does not follow from a law. |
| 9 no foreign ingredient | Yes. |
| 10 strength from the cardinal | Yes. Blocks moved past their end, one request at a time, are generic embeddings. Without the requests or without preservation it is elementary (A). With a source below the block it is a theorem of ZFC (B). |
| 12, 13 not provable in ZFC, lower bound | Yes, by Theorem 3. |
| 14 strictly below the Laver period statement | Expected: ZFC with 0♯ proves R. The comparison with the benchmark is not argued here. |
| 15, 17 new, new region | No earlier principle page here uses remarkable cardinals. See below for the literature. R is a variant of Partial Swaps, so the novelty is the calibration. It comes from one interval and local words together, and the share of each is not known. |

**Erasure test in one line.** Full words instead of local ones: one interval of Partial Swaps, whose exact strength is open here. One map instead of a family: apparently 0♯. No greedy set: Theorem 1 or Proposition A. Source below instead of an actual block: Proposition B.

**Decision.** Stop with one-request Deletion in the form of section 1. Continue with R. The next simplification to try is the presentation of [Moving words](../../woodin/partial-swaps/words.md), with the same restriction to words whose first letter is largest.

## 9. Prior work

*In the repository.* A search for "remarkable" and "virtually" found Partial Swaps and its variants, the definition pages, and no principle at a remarkable cardinal. A search for words ordered by largest letter found none.

*On the web.* Two searches, on remarkable cardinals with finite combinatorics and on virtual large cardinals with finite combinatorics, found no finite statement calibrated by remarkable cardinals. This does not settle priority. Opened and used:

* Trevor M. Wilson, *Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle*, 2018, [arXiv 1807.02207](https://arxiv.org/pdf/1807.02207), pages 1 to 3: the definition, and that remarkable cardinals are $\Sigma_2$-reflecting, in particular inaccessible.
* Stamatis Dimopoulos, Victoria Gitman and Dan Saattrup Nielsen, *The virtual large cardinal hierarchy*, 2021, [arXiv 2109.06079](https://ar5iv.labs.arxiv.org/html/2109.06079): Lemma 2.1 and Theorem 3.4, read in an extract of the web version. The proofs were not read.

## 10. What is not shown

* **All four readers are the same model as the writer. Two read the first version, a third read the repaired text, and a fourth read sections 6 and 7 with the repair of section 12. Nobody from the other vendor has read the note, and nothing is checked in Lean.** The step with the greatest risk is the finite coding in 6.2. It adapts a coding that two readers accepted, but the restriction to words with first letter largest is new. Each reader of this note built one complete graph for a small recursion with a program of their own, including a call that lowers the first letter, and found no wrong bit on 12 random systems with 14 letters. The third reader compiled two larger recursions, one of them the relation $Q$ of section 6.3, and also found no wrong bit (see report c). Those programs are not in this repository. No graph for the full list of formulas of 6.3 and 6.5 was built.
* The strength of Partial Swaps with one interval and full words is open here. So it is not known how much of the drop from virtually Woodin to remarkable is due to local words.
* Another step to read closely is the passage to one structure at the end of 6.3, which was changed last. The fourth reader read it and found that it holds (report d).
* No statement is made about one remarkable cardinal alone, or about the strength of R for a fixed $n$.
* All comparisons are over ZFC. Nothing is claimed over PA.
* R is not derived from Deletion or UNF, and no finite reduction between R and Partial Swaps is given. The comparison in section 7 goes through consistency.
* One-request forms of UNF with its root condition, and of Deletion with a greedy set or another condition fixed in advance, were not studied. The smallest open question on that side: is there a *law* on rows, with no greedy set, that makes the one-request form of Deletion unprovable in ZFC?
* The script checks one example with its size bound, runs of the construction of Theorem 1, and the witnesses for one gadget. It does not test R.

**The script.** Run `python3 check.py`. It uses the standard library and took about 0.1 seconds on 2027-01-01. It printed that the example is accepted with 92 kept words and sizes 1, 3, 6, 14, 15, that the first version of the example is rejected by the size bound, that the two damaged versions are rejected, the sizes of the chains in part 2 (75 letters after the full stage, 534 after the six sampled stages), and that the gadget is correct.

## 11. Changes after review

Two reports were written on the first version: [report a](../../../reviews/remarkable-one-request/review-a.md) and [report b](../../../reviews/remarkable-one-request/review-b.md). Both say "holds with repairs named". No theorem, proposition or lemma was withdrawn, and none of their statements changed. Two things were wrong and are corrected: the example, and a sentence of the summary. The marks are the numbers of the findings in the reports.

1. **The example broke the size bound** (a1, b1). Right. It had $X_0=\{0,1\}$, but $q_0=1$. So it was a witness of $R^-$ and not of R. Now $X_0=\{1\}$, and nothing else changed. The script now tests the size bound and rejects the first version.
2. **The summary credited the drop in strength to locality alone** (a2, b2). Right. This was not proved, and the sentence is withdrawn. R differs from Partial Swaps in the number of intervals as well. The summary, two places in section 8 and section 10 now say what is proved, and that the strength of one interval with full words is open here.
3. **Calls that lower the first letter need a guard** (a3, b4). Right. Without it, a call to a first letter below a tag or an argument has no target and reads as false. Section 6.2 now states the guard, says why it can be coded, and proves in full that a local recursion gives the same answer at every level above the tags. That proof is the only place where such calls are used.
4. **Which auxiliary letters the gadget needs** (b3). Right. For two arbitrary equalities the letter $z$ need not be a tag or a target letter. Section 6.2 now writes out the chain of links and shows that in every use the second equality is a link between tags.
5. **Axioms missing from the list in "One structure"** (a4). Right. The basic facts on $D$ are now in the list. They hold in every finite witness, so the compactness argument is the same.
6. **"Below some $\beta_k$"** (b5). Right, this could be read as one fixed $k$. The text now says which letters are kept, and why the axioms stay true.
7. **Collection in the absoluteness lemma** (a5). Right. The word is added in section 4, with the reason why every model used there satisfies it.
8. **The row $y=k$ in Deletion** (a6). Right. Section 1 now names the exception. Theorem 1 speaks only of the new form, where every jump sends $k$ above $k$, so it is not affected.

One more change was made without a request. The sentence on 0♯ at the end of section 3 rests on a fact for which no source was opened. It now says "if that is right". Nothing uses it.

## 12. Changes after the third reading

Written by Claude (claude-opus-5-6) on 2027-01-01, in the job that wrote [report c](../../../reviews/remarkable-one-request/review-c.md). That reader went through the whole repaired note before opening the earlier reports. Every gap named in reports a and b is closed by the present text. No statement of a theorem, proposition or lemma changed.

1. **A missing axiom in "One structure"** (section 6.3, used in 6.4). The list had "members are earlier", but not that members are *active*. In section 6.4, $N_i$ consists of active letters only. So without this axiom the new structure is not shown to have $N_i$ transitive, and Extensionality does not follow. The axiom is added. It holds in every limit order, because the members of a letter are defined as active letters.
2. **A wrong description of the axioms** (same paragraph). It said that every axiom speaks only about letters below one $\beta_k$. That is false for "$<$ is a linear order", for the facts on $D$, for least letters and for extensionality, which speak about all letters. They are universal statements whose inner quantifiers are bounded by their variables. Such statements stay true in an initial segment, so the conclusion stands.

Both repairs touch Theorem 3 only. It stays a draft until someone has read them. Three remarks, which change nothing:

- *On Proposition B.* It also holds with the size bound. The letters $c,e$ add at most $2l$ letters at stage $l$, and the term $(1+n^2)q_l^2$ has room for them.
- *On the guard in 6.2.* A call that lowers the first letter, read positively, already has the value $G\wedge R^{u'}$. The guard matters where the value of $R^{u'}$ itself is meant, as in the comparison of levels.
- *On Proposition C.* It uses the implication from $\operatorname{Con}(T_{\rm rem})$ to R and the lower bound for Partial Swaps. It does not use Theorem 3.

## 13. Changes after a further reading

Written by Claude (claude-opus-5-6) on 2027-01-01, in the job that wrote [report d](../../../reviews/remarkable-one-request/review-d.md). That reader went through sections 6 and 7 and the lemmas of section 4 that they use, before opening the earlier reports. The two repairs of section 12 are right and sufficient. Theorems 3 and 4 went from draft to "checked by a second reader". Only status lines, and sentences about who has read what, were changed above. The proofs stand as they were read.

Three remarks for the next reader. Each follows from what the text already says.

- *On the word "properties" in "One structure".* The family there has the properties of 6.1 **that the language can express**: it is nonempty, its maps are increasing, are the identity below $\beta_i$, send their other inputs above $\beta_j$, and answer requests. Preservation of $K$ is not among them, because $K$ is not in the language. Equation (1) takes its place, and sections 6.4 and 6.5 use only (1).
- *On equation (1).* As in the Claim of 6.2, the arguments satisfy $\vec x\le u$. Every use is of this kind.
- *On $\beta_0$.* For $i=1$, Infinity in section 6.4 needs that $\beta_0$ is not the least letter and has no predecessor. The argument given there for $\beta_i$ also works for $i=0$. Let $f$ be in a family for $(0,1)$ and cover $\beta_0$. If $\beta_0$ were the least letter, (1) would make $f(\beta_0)>\beta_0$ the least letter too. If $\beta_0=s+1$, then (1) would give $f(\beta_0)=s+1=\beta_0$.
