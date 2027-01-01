# Short domains in the infinite jump system JI: a proof of the second closure fact

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01. Made from [Jumps.md](Jumps.md), the section "The short-domain cutoff" of [upper.md](../../unf/increasing-lists/upper.md#the-short-domain-cutoff), both by OpenAI Codex, and the two earlier reviews named below. Revised the same day by Claude (claude-opus-5-6) after two reports on this note. Nothing here is peer reviewed.

Status: checked by a second reader. This covers Theorem 1 and Lemma 5 with no outside assumption, and Theorem 2 assuming the published Theorem 8 of Hamkins. There are two readings, both with the verdict "holds as written". Both readers are Claude (claude-opus-5-6), the same model as the writer, so they are not independent of the writer or of each other. After the readings only wording changed; see [the last section](#changes-after-review).

Report: [summary of the two reports](../../../reviews/ji-short-domains/summary.md).

Depends on: Theorem 8 of Hamkins, for sections 5 to 7 only. The note repairs the upper argument of [Jumps.md](Jumps.md) (draft), but takes no step from it unproved.

**What is settled.** The closure fact in the paragraph "Short domains" of Jumps.md is true as stated there. No extra hypothesis is needed. Its printed proof is wrong. Section 2 proves the fact from the laws of JI alone. Sections 5 to 7 fill in the small omissions that the [two reviews](../../../reviews/2026-12-31-claude-deletion-ji-upper-vopenka-summary.md) list, and write out the upper argument with the new proof in place. The idea of the proof is that of upper.md. What is new is the check that it never uses that a label is determined by its end, and the reason for each product.

## 1. Setting

### The laws

Fix a linear order of **points**. In JI it is $\mathbb N$. In the upper argument it is the class of ordinals. A **jump system** on these points is a set $L$ of **labels**. Each label $f$ has three points $c_f<A_f<B_f$ and a strictly increasing map, also written $f$, from the points $\le A_f$ to the points, with $f(A_f)=B_f$. The laws are as follows. They are the laws of [JI](../../../principles/ji.md), without the demands on pairs and on components.

* **(First move)** $f(x)=x$ for $x<c_f$, and $f(c_f)>A_f$.
* **(Product)** $f*g$ is defined exactly when $B_g<A_f$. It is a label $h$ in $L$ with $c_h=f(c_g)$, $A_h=f(A_g)$, $B_h=f(B_g)$.
* **(Square)** $h(f(i))=f(g(i))$ for $i\le A_g$, where $h=f*g$.
* **(Injectivity)** $f*g=f*g'$ implies $g=g'$.
* **(Low fixation)** If $B_g<c_f$ and $f*g$ is defined, then $f*g=g$. Here $=$ is equality of labels.
* **(Distributivity)** If $B_r<A_g$ and $B_g<A_f$, then $f*(g*r)=(f*g)*(f*r)$.

Two different labels may have the same three points, or even the same map. The square law says what $h$ does at the points $f(i)$ and nothing about other points.

Three consequences of the first law are used all the time.

1. A moved point goes above the domain. If $c_f\le x\le A_f$ then $f(x)\ge f(c_f)>A_f\ge x$. So $f(x)\ge x$ always, and $f(x)=x$ holds exactly when $x<c_f$.
2. If $f(x)=x$, then $f$ fixes every point below $x$ too.
3. The products in the distributive law exist. We have $B_{g*r}=g(B_r)<g(A_g)=B_g<A_f$, and $B_r<A_g<B_g<A_f$, and $B_{f*r}=f(B_r)<f(A_g)=A_{f*g}$.

### The closure fact

Let $M$ be a point. An **old system** consists of a set $S_0$ of points $\le M$ and a set $L_0$ of labels with these properties. If $f\in L_0$ then $c_f,A_f,B_f\in S_0$. If $f\in L_0$, $x\in S_0$ and $x\le A_f$, then $f(x)\in S_0$. If $f,g\in L_0$ and $B_g<A_f$, then $f*g\in L_0$.

Call a label $p$ **high** if every point that it moves goes above $M$. By the first law this says just $p(c_p)>M$. The domain end $A_p$ of a high label may be far below $M$.

Let $G$ be a set of high labels with $c_q,A_q\in S_0$ for each $q\in G$. Let $L^*$ be the closure of $L_0\cup G$ under all defined products. Let $S^*$ be the closure of $S_0$ under $x\mapsto f(x)$ for $f\in L^*$ and $x\le A_f$.

> **Theorem 1 (short domains).** In this situation:
>
> (a) $S^*\cap[0,M]=S_0$. No new point at or below $M$ appears.
>
> (b) Every $f\in L^*$ with $B_f\le M$ belongs to $L_0$.
>
> (c) $c_f,A_f,B_f\in S^*$ for every $f\in L^*$.
>
> The proof does not use injectivity. It works also if $c_f=A_f$ is allowed. It needs no finiteness.

### The false sentence

The paragraph in Jumps.md takes $h=f*g$ with $A_h\le M$ and says: then $f(A_g)=A_g$, since a moved image exceeds $A_f>B_g$. A moved image does exceed $A_f$. But $A_f$ may be far below $M$, so this is no contradiction. Here are two counterexamples to the sentence. A map is given by its list of values at $0,1,2,\dots$; the last value is $B$.

**(i) Both maps old.** In the 19-index table of [check_lists.py](../../unf/increasing-lists/check_lists.py) let $f$ be row 13, which is $(6,7,8,9,13)$, and let $g$ be row 3, which is $(2,3)$. Then $A_g=1$, $B_g=3$, $A_f=4$ and $f(A_g)=7$. With $M=18$ everything is old.

**(ii) $f$ new.** Let the old points be $0,\dots,14$, so $M=14$. Let the old labels be $g=(2,3)$, $f_0=(6,7,8,9,13)$ and $f_0*g=(0,1,2,3,4,5,8,9)$. The point 14 is the end of no old map.

* Let $p$ be the identity on $0,\dots,12$ with $p(13)=15$, $p(14)=16$. It is high, and its critical point 13 is $B_{f_0}$. Then $f=p*f_0=(6,7,8,9,15)$ is new, and $f(A_g)=7\ne 1=A_g$. Here $f*g=f_0*g$ is old.
* Let $p$ be the identity on $0,\dots,8$ with $p(9),\dots,p(14)=15,\dots,20$. Then $f=p*f_0=(6,7,8,15,19)$ is new and again $f(A_g)=7$. Now $f*g=(0,1,2,3,4,5,8,15)$ is new as well, although its domain end 7 is old.

I recomputed both with the script of section 4, which also checks all the laws for the systems they generate.

What is true instead is this. If $A_h\le M$, then either $f$ is high and $f(A_g)=A_g$, or $f$ comes from an old label $f_0$ and $f(A_g)=f_0(A_g)$.

## 2. Proof of Theorem 1

### Tame labels

Call a label $f\in L^*$ **tame** if there are an old label $f_0\in L_0$, a number $k\ge0$ and high labels $p_1,\dots,p_k\in L^*$ with
$$
f=p_1*(p_2*(\cdots(p_k*f_0)\cdots)),
$$
all these products being defined, such that **each $p_j$ fixes the point $A_{f_0}$**. This is an equation between labels, not between maps. We allow $k=0$, so old labels are tame. Put $f_{k+1}$ for $f_0$ and $f_{j}=p_j*f_{j+1}$ for $j=k,\dots,1$, so that $f=f_1$. Mind the index: $f_0$ is the old label and stands at the end of this sequence, as $f_{k+1}$. It is not a term before $f_1$.

**Lemma 1.** Let $f$ be tame, written as above. Then for each $j=1,\dots,k+1$:

1. $A_{f_j}=A_{f_0}$. In particular $A_f=A_{f_0}\le M$.
2. $A_{f_0}<c_{p_j}$ for $j\le k$.
3. $f(x)=p_1(p_2(\cdots p_k(f_0(x))\cdots))$ for **every** point $x\le A_{f_0}$.

*Proof.* (2) is consequence 1 of the first law. (1) By downward induction, $A_{f_j}=p_j(A_{f_{j+1}})=p_j(A_{f_0})=A_{f_0}$. (3) Let $x\le A_{f_0}$. Then $p_j(x)=x$ by consequence 2. The square law at $i=x$ gives $f_j(x)=f_j(p_j(x))=p_j(f_{j+1}(x))$. The right side makes sense since $f_{j+1}(x)\le B_{f_{j+1}}<A_{p_j}$. Combine these equations. ∎

In general the square law does not determine a product on its whole domain. Here it does, because $p_j$ is the identity on that domain. So nothing is assumed about values that the laws leave open.

**Lemma 2.** If $f$ is tame, $x\le A_f$ and $f(x)\le M$, then $f(x)=f_0(x)$.

*Proof.* In the formula of Lemma 1(3) put $y_{k+1}=f_0(x)$ and $y_j=p_j(y_{j+1})$. No map lowers a point, so $y_{k+1}\le y_k\le\cdots\le y_1=f(x)\le M$. If $p_j$ moved $y_{j+1}$, then $y_j>M$ since $p_j$ is high. So every $y_j$ equals $f_0(x)$. ∎

**Lemma 3.** If $f\in L^*$ is high or tame and $B_f\le M$, then $f\in L_0$.

*Proof.* A high label moves its last input, so $B_f>M$. Hence $f$ is tame. Apply the computation in Lemma 2 at $x=A_{f_0}$. Each $p_j$ fixes $y_{j+1}=B_{f_0}$, so $B_{f_0}<c_{p_j}$. Low fixation gives $p_k*f_0=f_0$, then $p_{k-1}*f_0=f_0$, and so on. So $f=f_0$ as labels. ∎

### The main step

**Lemma 4.** Every label in $L^*$ is high or tame.

*Proof.* Labels in $L_0$ are tame and labels in $G$ are high. Let $f,g\in L^*$ be high or tame with $B_g<A_f$, and let $h=f*g$. We show that $h$ is high or tame. This suffices, by induction on the construction of $L^*$.

**Case 1: $A_h>M$.** By the first law for $h$, every point moved by $h$ goes above $A_h>M$. So $h$ is high.

**Case 2: $A_h\le M$ and $f$ is high.** Since $f(A_g)=A_h\le M$, the high label $f$ fixes $A_g$, and then every $x\le A_g$. So $A_h=A_g$, and the square law gives $h(x)=f(g(x))$ for all $x\le A_h$.

* If $g$ is high, then $c_h=f(c_g)=c_g$ and $h(c_h)=f(g(c_g))\ge g(c_g)>M$. So $h$ is high.
* If $g$ is tame, take its expression with old label $g_0$. Then $A_{g_0}=A_g$ is fixed by $f$. Put $f$ in front of the expression. So $h$ is tame.

**Case 3: $A_h\le M$ and $f$ is not high.** Then $f$ is tame. Write it as above with $f_0,p_1,\dots,p_k$.

*Step 3.1: $g$ is old.* We have $B_g<A_f=A_{f_0}\le M$. By Lemma 3, $g\in L_0$.

*Step 3.2: each $p_j$ fixes $g$.* We have $B_g<A_{f_0}<c_{p_j}\le A_{p_j}$. So $p_j*g$ is defined, and $p_j*g=g$ by low fixation.

*Step 3.3: move the multipliers outside.* We claim $f_j*g=p_j*(f_{j+1}*g)$ for $j=1,\dots,k$. Use the distributive law with outer label $p_j$, middle label $f_{j+1}$ and inner label $g$. It has two hypotheses:

* $B_g<A_{f_{j+1}}$. True, since $A_{f_{j+1}}=A_{f_0}$ by Lemma 1, and $B_g<A_{f_0}$.
* $B_{f_{j+1}}<A_{p_j}$. True, since the product $f_j=p_j*f_{j+1}$ is defined.

The law gives $p_j*(f_{j+1}*g)=(p_j*f_{j+1})*(p_j*g)=f_j*g$. Applying this for $j=1,\dots,k$ in turn we get
$$
h=f*g=p_1*(p_2*(\cdots(p_k*e)\cdots)),\qquad e=f_0*g .
$$
The label $e$ is defined since $B_g<A_{f_0}$. It is old since $f_0$ and $g$ are old and $L_0$ is closed.

*Step 3.4: each $p_j$ fixes $A_e$.* This does not follow from the fact that $p_j$ fixes $A_{f_0}$, because $A_e=f_0(A_g)$ may be larger than $A_{f_0}$. It follows from $A_h\le M$. By the product law, $A_h=p_1(p_2(\cdots p_k(A_e)\cdots))$. As in Lemma 2, the intermediate values increase weakly up to $A_h\le M$, and a high label that moved one of them would send it above $M$. So each $p_j$ fixes $A_e$. Hence $h$ is tame, with old label $e$. ∎

### End of the proof

**(b)** is Lemma 3 with Lemma 4.

**(a)** First let $x\in S_0$, $f\in L^*$, $x\le A_f$ and $f(x)\le M$. Then $f(x)\in S_0$. Indeed if $f$ is high, then $f(x)=x$. If $f$ is tame, then $f(x)=f_0(x)$ by Lemma 2, and $x\le A_f=A_{f_0}$, so $f_0(x)\in S_0$ since the old system is closed.

Now build $S^*$ in steps from $S_0$, adding one value $y=f(x)$ at a time, with $x$ already present. If $y\le M$, then $x\le y\le M$. By induction $x\in S_0$, and so $y\in S_0$.

**(c)** For $f\in L_0$ this is given. For $q\in G$ we have $c_q,A_q\in S_0$ and $B_q=q(A_q)\in S^*$. For $h=f*g$ the three points are values of $f$ at $c_g,A_g,B_g$, which are in $S^*$ by induction. They are $\le B_g<A_f$, so $f$ is defined there. ∎

### Both counterexamples, followed through the proof

* (i) Both labels are old, so $h$ is old. The proof does not claim $f(A_g)=A_g$.
* (ii) Here $f=p*f_0$ is tame with $k=1$, since $p$ fixes $A_{f_0}=4$. Case 3 gives $f*g=p*(f_0*g)$, and $p$ fixes $A_{f_0*g}=7$. Note $7>4$, which is the situation of step 3.4. In the first version $p$ also fixes $B_{f_0*g}=9$, so low fixation gives $f*g=f_0*g$. In the second version $p$ moves 9 to 15, and $f*g$ is a new tame label on the old domain $[0,7]$. Its values at most 14 are old.

### Which data the list argument uses

In upper.md a label is determined by its end, because each ordinal carries at most one graph. The argument above never uses this. Each equality of labels comes from low fixation, from distributivity, or from the definition of tame. Each statement about values is made only on a set where the multipliers $p_j$ are the identity. So there is no place where the list argument needs data that JI lacks.

## 3. Finiteness, for completeness

Jumps.md proves that the closure of finitely many labels is finite. I went through that proof. It uses only the product law, low fixation and distributivity, over a well-ordered set of points. Here it is with its indices.

**Lemma 5.** If the points are well ordered and $G_0$ is a finite set of labels, then its closure $L$ under products is finite. So is the closure of a finite set of points under the maps in $L$.

*Proof.* Call $h=f*g$ a **genuine child** of $f$ if $h\ne g$. Then $B_g\ge c_f$ by low fixation, so $A_f<f(B_g)=B_h<B_f$.

*A forest.* Give each label of $L$ outside $G_0$ a left parent: some $f$ with $h=f*g$, where $f$ and $g$ appear at an earlier stage than $h$. Then $h\ne g$, so $h$ is a genuine child of $f$, and $B$ drops strictly from parent to child. There is no infinite branch. So if $L$ is infinite, some label has infinitely many genuine children with right factor in $L$. Among all such labels choose $f$ with $t=A_f$ least.

*Claim.* Let $K$ be the least set that contains $G_0$ and contains $x*y$ whenever $x,y\in K$, $A_x<t$ and $B_y<A_x$. Then every $l\in L$ with $B_l<t$ is in $K$.

Use induction on the least size of a product term for $l$ over $G_0$. Terms of size one are clear. Otherwise a shortest term has the form $x_s$, where $x_0\in G_0$, $x_{i+1}=x_i*r_{i+1}$, and $s\ge1$.

Suppose first that $A_{x_i}<t$ for all $i<s$. Then $B_{r_{i+1}}<A_{x_i}<t$, so each $r_{i+1}$ is in $K$ by induction. Hence $x_1,\dots,x_s$ are in $K$.

Suppose now that $A_{x_i}\ge t$ for some $i<s$. Take the largest such $i$ and put $p=x_i$, $y_{i+1}=r_{i+1}$. We show by induction on $m=i+1,\dots,s$ that $x_m=p*y_m$, where $y_m=(\cdots(r_{i+1}*r_{i+2})\cdots)*r_m$ is defined. This is clear for $m=i+1$. Let $m<s$. By the choice of $i$ we have $p(A_{y_m})=A_{x_m}<t\le A_p$. So $p$ fixes $A_{y_m}$, that is $A_{x_m}=A_{y_m}<c_p$. Put $r=r_{m+1}$. Then $B_r<A_{x_m}=A_{y_m}<c_p$. So $y_m*r$ is defined and $p*r=r$. Distributivity gives $p*(y_m*r)=(p*y_m)*(p*r)=x_m*r=x_{m+1}$. Its hypotheses are $B_r<A_{y_m}$, just shown, and $B_{y_m}<A_p$, which holds since $p*y_m$ is defined.

At $m=s$ we get $l=p*y_s$ and $p(B_{y_s})=B_l<t\le A_p$. So $p$ fixes $B_{y_s}$, and low fixation gives $l=y_s$. The term for $y_s$ is shorter, a contradiction. This proves the claim.

*End.* Inside $K$ give each label outside $G_0$ a left parent $x\in K$ with $A_x<t$. By the choice of $t$ such an $x$ has only finitely many genuine children. The forest has finitely many roots, finite branching and no infinite branch, so $K$ is finite. Each right factor $g$ for $f$ has $B_g<A_f=t$, so it lies in $K$. So $f$ has only finitely many children, a contradiction.

*Points.* On a path $x<f_1(x)<f_2(f_1(x))<\cdots$ of strict moves each map is used at most once, because its first move leads above its domain. So paths have length at most $|L|$, and the set of points reached is finite. ∎

## 4. Computer test

The script [check_short_domains.py](check_short_domains.py) is plain Python. It ran 9 seconds. It tests Theorem 1(a), (b) and Lemma 4 in finite systems, where it first checks every law. A test picks a cut $M$, a closed old system through $M$ and some high labels with old data, and computes the closure. Except for the seven-index tables, each system is replaced by one in which every label occurs twice, with $(f,i)*(g,j)=(f*g,j)$. So different labels with equal maps are present.

It printed:

* the values of counterexample (i), as above, and both versions of (ii);
* 33,194 tables on the indices 0 to 6 that obey the row law. This agrees with review b;
* 1,856 random lawful label systems, of which 132 have two different maps with the same $(c,A,B)$;
* 27,208 further random systems made from old maps and high maps with old data;
* 177,028 tests in all, with no failure. In them, products with $f$ new, $A_{f*g}\le M$ and $f(A_g)\ne A_g$ occurred 706 times, and in 413 of these $f*g$ was new too.

The script does not test part (c) of Theorem 1, labels with $c_f=A_f$, or Lemma 5. [Reader b](../../../reviews/ji-short-domains/review-b.md) tested these with a separate program, on systems made from Laver tables, and found no failure. That program is not in the repository.

These are small samples. They test the statement and do not prove it.

## 5. The cardinal and its filter

From here on $\delta$ is the least Vopěnka cardinal. See [the definition](../../../definitions/vopenka.md). For $A\subseteq V_\delta$ let $E(A)$ be the set of $\kappa<\delta$ that are **$(<\delta,A)$-extendible**: for every $\lambda$ with $\kappa<\lambda<\delta$ there are $\theta<\delta$ and an elementary $j:(V_\lambda,\in,A\cap V_\lambda)\to(V_\theta,\in,A\cap V_\theta)$ with critical point $\kappa$ and $j(\kappa)>\lambda$.

**The published input.** J. D. Hamkins, *The Vopěnka principle is inequivalent to but conservative over the Vopěnka scheme*, [arXiv:1606.03778](https://arxiv.org/abs/1606.03778), 2016, Theorem 8: an inaccessible $\delta$ is a Vopěnka cardinal if and only if for every $A\subseteq V_\delta$ the $(<\delta,A)$-extendible cardinals are stationary in $\delta$. I saw the statement and an outline of the proof through an automated reading of an HTML copy. Both readers of this note then read the statement on page 7 of the paper and confirm it. Nobody here checked the proof.

*The bound $\theta<\delta$.* The paper does not write this bound in its clause on extendible cardinals, as both readers confirm. So it needs an argument. Given $A$, let $A'$ code $A$ and $\{(1,\alpha):\alpha<\delta\}$, with tags. Let $\kappa\in E(A')$ without the bound. Given $\lambda$, apply extendibility at the height $\lambda+\omega+1$. In the source the largest ordinal is $\lambda+\omega$ and each smaller ordinal $\alpha$ has $(1,\alpha)\in A'$. So every ordinal below $j(\lambda+\omega)$ is below $\delta$, and $j(\lambda+\omega)\le\delta$. Equality fails because $j(\lambda+\omega)=j(\lambda)+\omega$ has cofinality $\omega$. Now restrict $j$ to $V_\lambda$.

*Restriction.* If $j$ is as in the definition for $\lambda'$ and $\kappa<\lambda<\lambda'$, then $j$ restricted to $V_\lambda$ is as required for $\lambda$, with $\theta=j(\lambda)$. So it suffices to have embeddings for arbitrarily large limit $\lambda'<\delta$.

Let $F$ be the family of all $X\subseteq\delta$ that contain some $E(A)$.

**Lemma 6.**

1. $F$ is a proper $\delta$-complete filter on $\delta$ that contains each tail $(\gamma,\delta)$.
2. $F$ contains every closed unbounded subset $D$ of $\delta$. In fact $E(D)\subseteq D$.
3. Every $\kappa\in E(\emptyset)$ is inaccessible. So $F$ contains the set of inaccessibles below $\delta$.

*Proof.* (1) Each $E(A)$ is stationary, so it is not empty. Hence $F$ is proper.

*Tails.* Let $\kappa\in E(\{\gamma\})$ and suppose $\kappa\le\gamma$. Take $\lambda>\gamma$. Then $j(\gamma)\ge j(\kappa)>\lambda>\gamma$. But $j(\gamma)$ must be in $\{\gamma\}$, a contradiction. So $E(\{\gamma\})\subseteq(\gamma,\delta)$.

*Two sets.* Let $A=\{(0,x):x\in A_0\}\cup\{(1,x):x\in A_1\}$. For a limit $\lambda$ an embedding for $A$ fixes the tags 0 and 1. Each $A_i\cap V_\lambda$ is defined from $i$ in $(V_\lambda,\in,A\cap V_\lambda)$, so the embedding is elementary for $A_i$. So $E(A)\subseteq E(A_0)\cap E(A_1)$.

*Fewer than $\delta$ sets.* Let $\gamma<\delta$ and $A_i\subseteq V_\delta$ for $i<\gamma$. Let $A=\{(i,x):i<\gamma,\ x\in A_i\}$. If $\kappa\in E(A)$ and $\kappa>\gamma$, then the embeddings fix every $i<\gamma$, so $\kappa\in E(A_i)$ for all $i<\gamma$ as before. So $E(A)\cap(\gamma,\delta)\subseteq\bigcap_{i<\gamma}E(A_i)$, and the left side is in $F$ by the two previous steps.

(2) Let $\kappa\in E(D)$. Choose $\mu\in D$ with $\mu>\kappa$, a limit $\lambda$ with $\mu<\lambda<\delta$, and $j:(V_\lambda,\in,D\cap V_\lambda)\to(V_\theta,\in,D\cap V_\theta)$ with critical point $\kappa$ and $j(\kappa)>\lambda$. Let $\alpha<\kappa$. The target satisfies "some member of $D$ lies strictly between $\alpha$ and $j(\kappa)$", because $\mu$ does. Since $j(\alpha)=\alpha$, the source satisfies "some member of $D$ lies strictly between $\alpha$ and $\kappa$". So $D$ is unbounded in $\kappa$, and $\kappa\in D$ since $D$ is closed.

(3) Take a limit $\lambda>\kappa+2$ and $j$ as above. Then $\{X\subseteq\kappa:\kappa\in j(X)\}$ is a nonprincipal $\kappa$-complete ultrafilter on $\kappa$. Also $\kappa>\omega$, since $j$ fixes each definable ordinal. So $\kappa$ is measurable, hence inaccessible. ∎

Jumps.md says that the filter contains the clubs and gives no reason. Part (2) is the reason, as found in review b. The argument for JI uses only the tails: a **positive** set, one that meets every member of $F$, is then unbounded.

**Lemma 7.** There is $C:\delta\to\omega$ such that each $C^{-1}(n)$ is positive.

*Proof.* First, $\delta$ is not measurable. Otherwise let $j:V\to N$ be the ultrapower by a normal measure on $\delta$. Then $V_{\delta+1}\subseteq N$. Being a Vopěnka cardinal is a statement about $V_{\delta+1}$, so $\delta$ is one in $N$. As $\delta<j(\delta)$, elementarity gives a Vopěnka cardinal below $\delta$, against the choice of $\delta$.

Second, each positive $X$ is a disjoint union of two positive sets. Otherwise, for each $Y\subseteq\delta$, exactly one of $X\cap Y$, $X\setminus Y$ is positive. Then $\{Y: X\setminus Y\text{ is not positive}\}$ is a $\delta$-complete ultrafilter. It contains the tails, so it is nonprincipal and $\delta$ is measurable.

Now put $X_0=\delta$ and split $X_n$ into positive sets $Y_n$ and $X_{n+1}$, for each $n$. Let $C=n$ on $Y_n$ for $n\ge1$, and $C=0$ everywhere else. Then $C^{-1}(0)\supseteq Y_0$. ∎

**The sets $E_\beta$.** Let $E_0$ be the set of inaccessibles below $\delta$. For $\beta<\omega_1$ let
$$
P_\beta=\{(0,(\xi,n)):C(\xi)=n\}\cup\{(1,(\eta,\xi)):\eta\le\beta,\ \xi\in E_\eta\},\qquad
E_{\beta+1}=E_\beta\cap E(P_\beta)\cap(\omega_1,\delta).
$$
At countable limits take intersections.

**Lemma 8.** $E_\beta\in F$ for each $\beta<\omega_1$, and the sets decrease. So for all $n$ and $\beta$ the set $C^{-1}(n)\cap E_\beta$ is unbounded in $\delta$.

*Proof.* Induction on $\beta$: Lemma 6(3) at 0, Lemma 6(1) at successors, and completeness at countable limits. A positive set meets a member of $F$ in a positive set, and positive sets are unbounded. ∎

## 6. The remaining small points

The reviews name these also. The first belongs to the step from JI to UNF, and the last two belong to upper.md, not to the argument for JI.

**A new mark.** Jumps.md needs a point above a bound $b$ in a component that is not yet used. Take $b$ above all old marks and all ends of the chosen jumps. Each component that meets $[0,b]$ contains one of its $b+1$ points, so there are at most $b+1$ of them. There are infinitely many components. So some component does not meet $[0,b]$. Each of its points is above $b$, and it contains no old mark.

**The source height.** Let $a<b$ be old points and $M$ the old maximum. Take the embedding $j$ with source height $\lambda=M+\omega\cdot2$. This is a limit, above $M$, and above $b+\omega$ since $b\le M$. Extendibility gives $j(a)>\lambda>M$. So each value moved by $j$ is above $M$, as Theorem 1 asks. Since $V_{b+\omega}\in V_\lambda$, the restriction of $j$ to $V_{b+\omega}$ is elementary into $V_{j(b)+\omega}$. The height $b+\omega$ alone would not do: if $b+\omega\le M$, nothing would put $j(a)$ above $M$.

**$T\cap V_B$ and $T|B$.** In upper.md $T$ is a partial function with $T(y)\in V_{y+\omega+1}$ for inaccessible $y$, and $T|B$ is its restriction to $y<B$. If $B$ is inaccessible then $T|B=T\cap V_B$. Indeed for $y<B$ the pair $(y,T(y))$ has rank below $y+\omega+\omega\le B$, so it is in $V_B$. Conversely $(y,t)\in V_B$ implies $y<B$. At other limits this can fail. Let $B=Y+\omega$ and let $T(Y)=g:V_{b+\omega}\to V_{Y+\omega}$ with $g(b)=Y$. Then $g(b+n)=Y+n$ for all $n$, so $g$ has rank at least $Y+\omega$. So $(Y,g)$ is in $T|B$ and not in $T\cap V_B$. In upper.md, membership in $D_i$ is used only at inaccessible points, where the two agree. The set $D_i$ is also one of the tagged predicates for $E_{i+1}$. There it enters as a fixed set. The argument does not use that $T\cap V_B$ and $T|B$ agree at its other members. In the argument for JI there is no $T$. The predicates are $C$ and the sets $E_\xi$, and for each limit $B>\omega_1$ the part of $P_\beta$ in $V_B$ is its part with $\xi<B$.

**Stationarity of the sets $E_i$ in upper.md.** There $E_{i+1}$ consists of the members of $E_i\cap D_i\cap Q_i$ that are extendible for $T$ and the tagged $E_j,D_j,Q_j$ with $j\le i$. Here $i<\rho$, $\rho$ is countable, and $D_i$, $Q_i$ contain or are clubs. It would not be enough to intersect one stationary set after another. Instead let $P$ code $T$ and all $E_j,D_j,Q_j$ for $j<\rho$, with countable ordinals as tags. Let
$$
X=E(P)\cap(\omega_1,\delta)\cap\bigcap_{i<\rho}(D_i\cap Q_i).
$$
By Hamkins's theorem $E(P)$ is stationary. Countably many clubs have a club intersection, so $X$ is stationary. Then $X\subseteq E_i$ for all $i\le\rho$, by induction on $i$. For $i=0$ use Lemma 6(3). If $X\subseteq E_i$ and $\kappa\in X$, then $\kappa\in E_i\cap D_i\cap Q_i$. An embedding for $P$ with critical point $\kappa>\omega_1$ and limit source height fixes all tags. So it is elementary for the part of $P$ with tags through $i$. Hence $\kappa\in E_{i+1}$. At limits $E_i$ is the intersection of earlier sets. So every $E_i$ with $i\le\rho$, including $E_\rho$, contains the stationary set $X$. For JI, Lemma 8 replaces this induction.

## 7. The upper argument with Theorem 1 in place

**Theorem 2.** ZFC proves: if there is a Vopěnka cardinal, then there is a jump system as JI asks.

*Proof.* Keep $\delta,C,E_\beta$ from section 5.

**The labels upstairs.** Let $\mathcal J$ be the set of elementary maps $f:V_{A+\omega}\to V_{B+\omega}$ with $A<B<\delta$ inaccessible, $f(A)=B$, critical point $c<A$ inaccessible, and $f(c)>A$. Write $c_f,A_f,B_f$ for these ordinals. $f$ acts on the ordinals $\le A_f$. For $B_g<A_f$ put $f*g=f(g)$. This makes sense, since $g\subseteq V_{B_g+\omega}$ is an element of $V_{A_f}$. Then $\mathcal J$ is a jump system:

* The map $f$ restricts to an elementary map $V_{A_f}\to V_{B_f}$, and both heights are inaccessible. "$g$ is an elementary map from $V_{A_g+\omega}$ to $V_{B_g+\omega}$, its critical point is $c_g$, the ordinals $c_g,A_g,B_g$ are inaccessible, $g(A_g)=B_g$ and $g(c_g)>A_g$" is a statement that $V_{A_f}$ expresses correctly. So the same holds of $f(g)$ with the ordinals $f(c_g),f(A_g),f(B_g)$. This is the product law.
* $f(g)(f(x))=f(g(x))$ and $f(g(r))=f(g)(f(r))$ since $f$ preserves evaluation. Here $r\in V_{A_g}$ when $B_r<A_g$. These are the square law and distributivity.
* $f$ is injective. It is the identity on $V_{c_f}$, and $g\in V_{c_f}$ when $B_g<c_f$. So injectivity and low fixation hold.

**Respect.** Say that $f\in\mathcal J$ respects $C$ if $f(C{\restriction}(A_f+1))=C{\restriction}(B_f+1)$. Say that $f$ respects $E\subseteq\delta$ if $f(E\cap(A_f+1))=E\cap(B_f+1)$. The ends are included. Two facts follow.

* If $f$ respects $C$, then $C(f(x))=C(x)$ for all $x\le A_f$. If $f$ respects $E$, then $x\in E$ exactly when $f(x)\in E$.
* If $f$ and $g$ respect $C$ and $B_g<A_f$, then $f*g$ respects $C$. The same holds for $E$. Indeed $f(C{\restriction}(y+1))=C{\restriction}(f(y)+1)$ for $y\le A_f$, by elementarity of $f$. Apply $f$ to the equation $g(C{\restriction}(A_g+1))=C{\restriction}(B_g+1)$.

**The tree.** A node is a finite sequence, possibly empty, of finite jump systems $\mathfrak S_1,\dots,\mathfrak S_k$. The points of $\mathfrak S_i$ are $0,\dots,n_i$ and its labels are natural numbers. $n_i<n_{i+1}$. The labels of $\mathfrak S_i$ are labels of $\mathfrak S_{i+1}$ with the same maps and the same products. For all $a<b\le n_i$ there is a label $f$ of $\mathfrak S_{i+1}$ with $c_f=a$ and $A_f=b$. The points $n_1,\dots,n_i$ lie in different components of the graph of $\mathfrak S_i$, for each $i$. Nodes are ordered by extension. There are countably many nodes.

*A branch gives JI.* Take the union of the systems. Each law involves finitely many labels and points, so it holds. Every pair $a<b$ is served. A path between $n_i$ and $n_{i'}$ would use finitely many points and labels, so it would lie in some $\mathfrak S_m$. So the $n_i$ lie in different components, and there are infinitely many.

**Realizations.** Let $\alpha<\omega_1$. A nonempty node is realized at depth $\alpha$ if there are a finite set $S\subseteq E_\alpha$ and a finite set $L\subseteq\mathcal J$ such that:

* $c_f,A_f,B_f\in S$ for $f\in L$; $S$ is closed under the maps in $L$; $L$ is closed under products;
* each $f\in L$ respects $C$ and respects $E_\xi$ for each $\xi<\alpha$;
* the last system $\mathfrak S_k$ is isomorphic to $(S,L)$, by the increasing bijection on points and some bijection on labels;
* $C$ takes different values at the points of $S$ that correspond to $n_1,\dots,n_k$.

The empty node is realized at every depth, with $S=L=\emptyset$.

**Extension.** *If a node is realized at depth $\alpha$ and $\beta<\alpha$, then some node one step longer is realized at depth $\beta$.*

Let $(S,L)$ realize the node at depth $\alpha$. If $S$ is not empty let $M=\max S$. For each $a<b$ in $S$ we have $a\in E_\alpha\subseteq E_{\beta+1}$. So $a$ is $(<\delta,P_\beta)$-extendible. Take $j$ for $P_\beta$ with critical point $a$ and source height $\lambda=M+\omega\cdot2$, and let $f_{ab}$ be its restriction to $V_{b+\omega}$. By section 6, $f_{ab}:V_{b+\omega}\to V_{B+\omega}$ is elementary with $B=j(b)<\delta$, and $f_{ab}(a)>M\ge b$. All tags $\eta\le\beta$ and all colors are below $a$, so $j$ fixes them. The sets $C{\restriction}(b+1)$ and $E_\xi\cap(b+1)$ for $\xi\le\beta$ are defined in $(V_\lambda,\in,P_\beta\cap V_\lambda)$ from $b$ and the tag. So $f_{ab}$ respects $C$ and $E_\xi$ for all $\xi\le\beta$. In particular $B\in E_0$ is inaccessible. So $f_{ab}\in\mathcal J$.

Let $L^*$ be the closure of $L\cup\{f_{ab}\}$ under products and $S^*$ the closure of $S$ under the maps in $L^*$. By Lemma 5 both are finite. By Theorem 1, with $S_0=S$, $L_0=L$ and $G=\{f_{ab}\}$, **no new point at or below $M$ appears**, and $c_f,A_f,B_f\in S^*$ for $f\in L^*$. The old labels respect $E_\xi$ for $\xi<\alpha$, so for $\xi\le\beta$. Hence all labels in $L^*$ respect $C$ and $E_\xi$ for $\xi\le\beta$. Since $S\subseteq E_\alpha\subseteq E_\beta$ and every label respects $E_\beta$, we get $S^*\subseteq E_\beta$.

By Lemma 8 there is a point $e\in E_\beta$ above $S^*$ whose color differs from the colors of the earlier distinguished points. Put $S'=S^*\cup\{e\}$. No label of $L^*$ has $e$ in its domain, so $(S',L^*)$ is closed. If $S=\emptyset$, put $S'=\{e\}$ and $L^*=\emptyset$.

Number $S'$ in increasing order. By Theorem 1(a) the points of $S$ keep their numbers. So each old label keeps its map as a finite table. Keep the old names of labels and give new names to the new ones. Old products are unchanged. The new system serves all pairs of old points, and its largest point is $e$. Each edge of its graph joins two points of the same color, since each label respects $C$ up to and including the end of its domain. So the distinguished points lie in different components. This is a node one step longer, and $(S',L^*)$ realizes it at depth $\beta$.

**Conclusion.** Suppose the tree has no infinite branch. Then it has a rank function, where the rank of a node is the supremum of (rank of $s$) + 1 over its proper extensions $s$. The tree is countable, so all ranks are countable. By induction on $\alpha$ the extension step shows that a node realized at depth $\alpha$ has rank at least $\alpha$. The empty node is realized at every depth $\alpha<\omega_1$. So its rank is at least $\omega_1$, a contradiction. So there is an infinite branch. ∎

## 8. What is now supported

1. **The closure fact (Theorem 1)** has a proof from the laws of JI. It assumes nothing about large cardinals. Status: checked by a second reader.
2. **"ZFC with one Vopěnka cardinal proves JI" (Theorem 2)** has a written argument without the false sentence. Here JI is the statement on [its page](../../../principles/ji.md): one countable system, every pair $a<b$ served, infinitely many components. Status: checked by a second reader, under these assumptions:
   * Hamkins's Theorem 8, in the direction from a Vopěnka cardinal to a stationary set of extendible cardinals for each predicate. It is published. Its proof was not checked here.
   * standard facts about elementary maps between ranks, normal ultrapowers and ranks of countable trees.

   It no longer rests on section 4 of [Normal-forms.md](../../unf/copying-jumps/Normal-forms.md), since section 5 proves the filter facts again.

## What is not shown

* No reader from another vendor has gone through this note. Steps to read first: step 3.3 and step 3.4 in Lemma 4, and the claim in Lemma 5.
* The text of Jumps.md is unchanged. Its false sentence still stands there, and its status is draft.
* Nothing here is checked in Lean. Theorem 1 uses only a few laws and a linear order, so it would be a small formal project.
* Nothing is said about a lower bound for JI beyond what follows from UNF. It stays open whether finite UNF implies JI.
* The argument for JI to UNF in Jumps.md was not read again here, apart from the choice of a new mark.
* The parts of upper.md outside the two points in section 6 were not read again for this note.

## Changes after review

Two reports were written on the first version of this note: [report a](../../../reviews/ji-short-domains/review-a.md) and [report b](../../../reviews/ji-short-domains/review-b.md). Both say "holds as written" and name no error and no gap. So no step was added or withdrawn, and no statement changed. Each remark is answered here.

1. *The source for Hamkins's theorem* (a, finding 1; b, finding 1). Section 5 now says that both readers confirmed the statement from the page, and that the paper prints no bound on $\theta$.
2. *Where $D_i$ is used* (a, finding 2). Accepted. The old sentence in section 6 was too strong, because $D_i$ is also a predicate for $E_{i+1}$. It now speaks of membership in $D_i$. The argument needs no more than that.
3. *"Inner multipliers"* (a, finding 3). Accepted. The maps that are the identity on the domain are the $p_j$, which stand on the left. Section 2 now says so.
4. *The letter $f_0$* (b, finding 2). Section 2 now warns that $f_0$ is the end of the sequence $f_1,\dots,f_{k+1}$ and not its start. The letter itself was kept, so that the reports still match the text.
5. *What the script leaves out* (b, "A test of my own"). Section 4 now names the parts that it does not test.
6. *No pointer in Jumps.md* (b, last section). True. That file is a text of the Codex side, so the change is asked for in the [ledger](../../../ledger/2027-01-01-claude-research-ji-short-domains.md) and not made here.

The status lines in the header and in section 8, and the first two items under "What is not shown", were brought up to date.
