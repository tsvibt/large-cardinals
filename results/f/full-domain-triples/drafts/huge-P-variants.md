> **Provenance.** Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/drafts/huge-P-variants.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader, reported by the source (the reader was an AI agent). Confirmed here for the following claims only. First, that ZFC with one 2-huge cardinal proves Q and hence F (§6 with §§3 and 4, as written out in the [upper referee report](../reports/F-upper-bound-audit.md)): checked by a second reader (two reports, both by Claude, claude-opus-5-6). Second, for the unbounded statements Q ⇒ C ⇒ F ⇒ G ⇒ P, the growth bound for Q, C, F and G (§5), and the 28-element table with F but not C (§2): checked by a second reader (two reports, both by Claude, claude-opus-5-6). Third, that LT implies Q and F over PA, and that PA proves neither converse if ZFC with one 2-huge cardinal is consistent (end of §6): checked by a second reader (two reports, both by Claude, claude-opus-5-6), assuming Theorem A of Hu's preprint, which is not checked here. Changes at import: 7 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-f-tree-algebra-summary.md](../../../../reviews/2026-12-31-claude-f-tree-algebra-summary.md), for the first claim only.
>
> Report: [reviews/2026-12-31-claude-f-variants-and-growth-summary.md](../../../../reviews/2026-12-31-claude-f-variants-and-growth-summary.md), for the second and third claims only.

# Four ways to strengthen the huge-cardinal triple principle

Research note · 26 December 2026 · [Original question][P] · [Solution of the triple case][sol] · [Project criteria][criteria]

**Recommendation.** Try the full-domain version first. It keeps exactly the old algebra and adds one interval condition. The original proof used rows that could stop after reading just the middle mark. The new question makes the same row operate on every intervening level. A second version asks whether the entire row can be continued, including its behavior on labels that look identical on levels.

**Status.** I obtain a draft upper bound from one 2-huge cardinal for all four questions. The upper argument uses the project's earlier generated-filter lemma. I also obtain a finite lower bound growing faster than every primitive recursive function, by adapting Dougherty's argument and the earlier project notes. These are research arguments. I have no independence result for PA or ZFC, no large-cardinal lower bound, and no proof separating these four principles from one another.

## 1. The questions

A table of order $r$ here means a finite set with $e$ and a binary operation satisfying

$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z),
$$

such that, writing $L_x(y)=x*y$, the relation
$$
 x\le y\quad\Longleftrightarrow\quad L_x^r(y)=e
$$
is a total preorder. The equivalence classes are levels, with $\infty$ for the class of $e$. Write $\delta(x)$ for the level of $x$ and $x(i)$ for the level obtained by multiplying a label of level $i$ on the left by $x$. Write $x:a\to b\to c$ for $\delta(x)=a,x(a)=b,x(b)=c$. An additional arrow has the analogous meaning.

The original $P$ asks for an order-3 table with $k$ marked levels below infinity such that every increasing triple of marks has a witness $x:a\to b\to c$, for every $k$. Each variant below also quantifies over every $k$. All witnesses have primitive recursive finite checks.

### F. Full domain

Keep $P$. For each four marks $a<b<c<d$, require a witness $x:a\to b\to c$ with

$$
                 x(i)<d\qquad\text{for every level }i<c.
$$

The cutoff already forces $x(c)=\infty$. Thus the row has the longest possible domain for this trajectory, even when viewed only below $d$. The whole added test is $x(c-1)<d$ when levels are numbered consecutively. For a given triple it suffices to take $d$ to be the next mark.

### C. Continue a row

Keep $P$. For each marked triple choose **one** $x:a\to b\to c$. For every later mark $d$, require an endomorphism $T$ of the table preserving $e$ and a label $v$ at $d$ such that

$$
 T(a)=b,\quad T(b)=c,\quad T(c)=d,\qquad L_v^3\,T=L_x .
$$

Composition acts right to left. The first three equations are on levels. The last holds on **every label**. It says that when we cut the continued action back at $d$ we recover the original multiplication row exactly. The endomorphism need not be a row. In an order-3 table no row could have those three successive moves starting at its own level.

### G. One extra input

Keep $P$. For each four marks $a<b<c<d$, require a row $u$ with

$$
                \delta(u)=a,\qquad u(a)=b,\qquad u(c)\le d.
$$

This row necessarily has $c<u(b)<u(c)$. Otherwise $u^3(a)$ would still be visible. The witness for $a\to b\to c$ and this second row agree on the first step. One dies at $c$ and the other is still moving there. This test sharpens the positive case of the first Ramsey coloring in the [earlier growth reduction, §§1 and 4][growth] by specifying the critical level. It is useful as the weakest target in the argument below.

### Q. Four-point trajectories

Use order 4 instead of order 3. Ask that every four marks $a<b<c<d$ have a witness

$$
                       x:a\to b\to c\to d .
$$

Equivalently the four labels are $x,x*x,x*(x*x),x*(x*(x*x))$. The next iterate must be $e$. The number of marks grows while the allowed number of moves stays fixed. This is the most direct analogue of the critical sequence of a 2-huge embedding.

For all sizes the implications obtained here are

$$
             Q\ \Longrightarrow\ C\ \Longrightarrow\ F\
                  \Longrightarrow\ G\ \Longrightarrow\ P .
$$

The first argument permits two spare marks, and the third uses $2k-1$ marks to obtain $k$. This is an implication chain for the unbounded statements. In fact the first four-mark example in §2 satisfies C and F but fails G on those same marks.

## 2. Examples and attempts to break the proposals

Use the classical Laver table $A_n$ with residues $0,\ldots,2^n-1$, identity $0$, and levels given by the 2-adic valuation, with 0 itself at infinity. The companion Python file constructs the examples by the cyclic successor recursion. When a subalgebra omits levels, use the remaining valuations in their inherited order.

* In $A_5$ mark $0,1,2,4$. Row 1 witnesses Q. Delete label 1. The remaining 31 labels are closed and satisfy the order-3 comparison. The four triples in lexicographic order are witnessed by $17,13,3,2$. For C use the restriction of $L_1$ as $T$, and take $v=16$. Then $L_{16}^3 T=L_{17}$. There is no G witness on these marks.
* To see an actual intervening input, generate a subalgebra of $A_{17}$ from $15,130944$ and $e$. It has 46 elements. Mark $0,4,8,16$. Row 15 witnesses Q. Deleting label 15 leaves a 45-element example of C and F. Take $v=65536$ and $x=65551$. The first four ordinary inputs give the following calculation.

| Input level | 0 | 4 | 7 | 8 |
|---|---:|---:|---:|---:|
| Row $x$ | 4 | 8 | 11 | $\infty$ |
| Continued action $T=L_{15}$ | 4 | 8 | 11 | 16 |

* For G, the subalgebra of $A_{17}$ generated by $131065,65522,13$ and $e$ has 1,090 elements. On marks $0,1,2,16$, the four triples in lexicographic order have witnesses $131065,65533,65523,65522$. The extra row 13 sends inputs $0,1,2$ to $1,4,16$.
* I tested all choices of marks in the [old five-mark constructions][sol] on 2,226 and 6,859 labels. Both fail G on every four-mark choice and F on every five-mark choice. The growth argument below rules out every primitive recursive construction at arbitrary sizes.

Run `python3 check-huge-variants.py`. The optional argument `--jobs PATH` points at the jobs directory of a repository checkout at `9f28ae89` and adds the last test. The small examples check every distributivity equation directly. For the 1,090-element example the program uses inheritance of distributivity from $A_{17}$ and checks closure, the comparison, the action on levels and the required trajectories.

### A 28-element counterexample to upgrading F to C in place

The [old 28-element subalgebra][twenty] of $A_5$ is generated by $25,2,e$. It is obtained by deleting $1,5,9,17$. On marks $0,1,2,4$ it satisfies F. It even has a multiplication-preserving endomorphism taking levels $0\to1\to2\to4$ whose clip at 4 acts on levels exactly as row 25 does.

**Nevertheless C fails.** Row 25 is the unique witness for $0\to1\to2$. Row 2 is the unique witness for $1\to2\to4$. Any endomorphism shifting the three levels must therefore send 25 to 2. Label 16 is the only choice at level 4. Consequently the proposed equation $L_{16}^3T=L_{25}$ already fails on input 25. The two values are

$$
              L_{16}^3(2)=18\qquad\text{whereas}\qquad 25*25=26 .
$$

Labels 18 and 26 act identically on levels. Here is the exhaustive calculation. Specify the images of $25,2$ at levels 1 and 2, close under multiplication, and reject conflicts. Generation makes each surviving map unique. Every map in the table kills levels 3 and 4.

| $T(25), T(2)$ | $T$ on levels $0,1,2$ | Rows equal to $L_{16}^3T$ |
|---|---|---|
| $2,12$ | $1,2,4$ | none |
| $10,28$ | $1,2,\infty$ | 25 |
| $18,28$ | $1,2,\infty$ | none |
| $26,28$ | $1,2,\infty$ | 25 |

Thus only the first map makes the desired third move. The next two maps show separately how equal level actions can give different answers to the row question. This is a separation on one table. It leaves open an implication between the unbounded principles by a change of tables.

There is a shorter intermediate test suggested by this calculation. In F ask that a full-domain witness $x:a\to b\to c$ can be paired with $y:b\to c\to d$ satisfying $x*x=L_v^3(y)$ for some $v$ at level $d$. This tests just **one input** of the continuation equation. C supplies it by taking $y=T(x)$. It already excludes the 28-element example. The common upper and lower bounds apply to this intermediate question too.

## 3. Basic action facts

The [project proof for triples][P] works for either order. Here are the details needed for the reductions. Write $U_y=L_y^r$. Every $e$-preserving endomorphism $T$ satisfies $T L_y=L_{T(y)}T$, hence preserves comparison. The top level is a singleton because $L_e$ is the identity. Reflexivity gives $U_y(y)=e$, so $U_yL_y=U_y$ and $U_y$ is idempotent. Also $a\le b$ iff $U_a U_b=U_a$, using transport in one direction and evaluating at $b$ in the other.

If $a<b$, then $w=U_b(a)\ne e$ and $U_b(w)=w$, so $w<b$. Thus $U_w=U_wU_b=U_bU_a$, and $U_aU_b=U_a$ gives $U_a(w)=e$ as well. Therefore $w$ ties with $a$. If $T(a)\ne e$, $U_{T(b)}T(a)=T(w)\ne e$. This proves strict increase until saturation. On a finite chain this implies extensivity. The map $U_y$ fixes levels below $\delta(y)$ and kills levels at or above it. Consequently $L_y$ also fixes levels below its own and strictly raises every ordinary level from there on.

A translation transports a trajectory by taking the image of every displayed point, provided its last point remains ordinary. For Q, consecutive windows suffice. Given rows $p\to a\to b\to c$ and $y:a\to b\to c\to d$, applying the translations by $y,y*y,y*(y*y)$ to the first row supplies the three other quadruples from these five points. Induct on span, adding a spare interior mark to the desired quadruple whenever the span is greater than three.

## 4. From four-point trajectories to three-step tables

### Q implies C

First we can make cuts canonical. In the order-4 table identify two labels if all one-variable terms with parameters give outputs at the same level on them. This is a congruence, preserves comparison, and keeps every level. The following is the order-4 version of the [earlier cut argument][cuts].

If $v,v'$ have level $d$, the labels $U_v(y),U_{v'}(y)$ always agree in level. A left translation takes this pair to another such pair. If the pair is nonidentity, each member $p$ kills level $d$. Indeed, below $d$ its action is that of $y$ clipped at $d$ by transport. Since $y$ moves a level below $d$, there must already be saturation among those inputs. Thus $L_p L_v=L_p$ for $p=U_v(y)$, so
$$
                   U_v(y)*z=U_v(y*z)
$$
when $U_v(y)\ne e$. There is a corresponding identity for $v'$. When the two members are both $e$, multiplying on the right gives identical results. This proves agreement through all contexts by changing one occurrence at a time. In the quotient write $U_d$ for the common map. In particular $L_yU_d=U_d$ whenever $\delta(y)=d$, by choosing $U_d=L_y^4$.

In this quotient $A$, take
$$
                   B=\{t:L_t^3(t)=e\}.
$$
It is closed under every left translation of $A$, by transport. It contains a label at every level. Clip a label at the next higher level, using the identity at infinity. Its level stays the same and its action now kills that level. On $B$ the comparison by third powers gives the same order as fourth powers. For $v\in B$ at $d$, $L_v^3=L_v^4=U_d$.

Retain the first $k$ of $k+2$ marks. Fix $a<b<c$ among them, take the next original mark $d_0$ above $c$, and choose $z:a\to b\to c\to d_0$. Put $x=U_{d_0}z$. Then $x\in B$ witnesses the triple and
$$
                    L_x=U_{d_0} L_z .
$$
The identity follows as in the cut calculation above. For $d=d_0$ take $T=L_z|_B$. For any later retained $d$ choose a row $y$ starting at $d_0$ and taking it to $d$. The spare marks guarantee such a quadruple. Then $T=L_y L_z|_B$ takes $a,b,c$ to $b,c,d$. On labels we have
$$
 U_d T=L_y U_{d_0} L_z|_B=U_{d_0} L_z|_B=L_x|_B .
$$
This supplies the same row for every continuation.

### C implies F

If $i<c$ then $T(i)<T(c)=d$ by §3. The cut $L_v^3$ fixes that level, so $x(i)=T(i)<d$.

### F implies G

Retain every other mark. For any retained $a<b<c<d$, take discarded marks $b<p<c<q<d$. Choose $x:a\to b\to c$ with $x(p)<q$, using F at $a,b,c,q$. Choose $t:p\to q\to d$ by $P$. Then $u=t*x$ starts at $a$ and sends $a$ to $b$, since $t$ fixes both. And
$$
              u(c)<u(q)=t(x(p))<t(q)=d.
$$
This is the reason a condition on the **original** row, at inputs below its own second image, produces a different row which survives that image. The same argument would work if F only tested marked intermediate inputs.

## 5. A common lower bound beyond primitive recursion

This proof uses the doubling and nested induction of [Dougherty, §2, Lemmas 2–6 and Proposition 7][D] and the [project's version with endpoint bounds][growth]. Dougherty already uses four-point trajectories. The part needed here is that the same growth mechanism works in the original order-3 language with G, even though no row can make the third critical move.

Call $a<b<c<d$ a crossing if some row $u$ starts at $a$, sends $a$ to $b$ and sends $c$ to at most $d$. Crossings are preserved by translations when the last point stays visible, and by enlarging $d$. In an order-3 table $u(b)>c$ because otherwise $u^3(a)\le u(c)<\infty$.

A step from $s$ to $t$ based at $p<s$ means there is a row $p\to s\to t'$ with $t'\le t$. A chain is a sequence of such steps at one base. The last target of a step can be enlarged. A length-$l$ chain forces a distance at least $2^l$ from base to final point. Each step at least doubles distance by strict increase on $[p,s]$.

Two ways to copy a chain will be used.

1. Given $a\to b\to c$ and a length-$l$ chain at $b$ from $c$ to $d$, get a chain of length $2^l$ at $a$ from $b$ to $d$. Start with $b,c$. For each old step append the image of the list built so far under its witnessing row. It fixes $a$, takes $b$ to the current end, and takes that end at most to the next bound. Enlarge the new endpoint to the bound.
2. Given a crossing $(a,b,c,d)$ and a chain at $c$ from $d$ to $t$ of length $l$, get a list from $c$ to $t$ of $2^l$ consecutive crossings over $a,b$. Start with $c,d$ and append the same way. This time the multipliers fix both $a,b$.

Put $D_0(m)=m$. For $j\ge1$ define
$$
 D_j(1)=1,\qquad D_j(m+1)=L+D_{j-1}(2^L),\qquad L=D_j(m).
$$

**Nested induction.** Suppose $z_0<\cdots<z_j<\eta_0<\cdots<\eta_m$, $j,m\ge1$. Require the following.

* All consecutive quadruples through $\eta_0$ are crossings.
* Each $(z_{j-1},z_j,\eta_i,\eta_{i+1})$ is a crossing.
* All consecutive triples through $\eta_1$ have ordinary triple witnesses.

There is a chain at $z_j$ from $\eta_0$ to $\eta_m$ of length $D_j(m)$. Induct on $j$, then $m$. The first step comes from the triple witness. Given a chain of length $L$ through $\eta_m$, construct a chain based at $z_{j-1}$ from $z_j$ to $\eta_m$.

* For $j=1$ use copying rule 1 to get $2^L$ steps.
* For $j>1$ use rule 2 on $(z_{j-2},z_{j-1},z_j,\eta_0)$ to get $2^L$ crossings. Their first two endpoints are still $z_j,\eta_0$, so the triple seeds required by the smaller induction are present. Apply that induction to get $D_{j-1}(2^L)$ steps.

Now apply the crossing row for $(z_{j-1},z_j,\eta_m,\eta_{m+1})$ to the entire chain just constructed. Its base becomes $z_j$, its start lies strictly beyond $\eta_m$, and its end is at most $\eta_{m+1}$. Enlarge the previous chain's last target to this new start and append, taking the last bound to $\eta_{m+1}$. This proves the recurrence. In particular it matters that the previous chain already has a step.

For $k\ge4$ marks satisfying G, start with $m=1$ and perform
$$
          m\gets 2^{D_j(m)}\qquad (j=k-3,k-4,\ldots,1).
$$
There are at least $1+2^m$ ordinary levels. Indeed, start the nested induction with the last two marks as the $\eta$ list. Each descent uses rule 2 to give the list for the next stage. At $j=1$ use rule 1, then the distance bound. For five marks this gives at least 257 levels. The bound need not be sharp.

**Why this dominates every primitive recursive function.** Set $H_0(t)=t+1$ and $H_{i+1}(t)=H_i^{\,t}(t)$, where the superscript means iteration. Every primitive recursive function is eventually bounded by some fixed $H_i$ on the maximum argument. In the induction on its definition, use a fixed floor on the argument for small values. Composition uses boundedly many iterations of a common majorant. Primitive recursion on an argument at most $t$ uses at most $t+1$ iterations after including the initial value. Raising the index twice suffices for those iterations.

The $D_j$ for $j\ge1$ are increasing and at least $2^{t-1}$ at $t$, since each update at least doubles a positive value. Also $D_{j+1}(t+1)\ge D_j(D_{j+1}(t))$. Thus $D_j(2t)\ge 2H_{j-1}(t)$ for $t\ge4$. The base is immediate. For the induction step $D_{j+1}(t)\ge 2t$, and its next $t$ updates each dominate an application of $D_j$. In the descending calculation, any fixed index $j$ is eventually reached with input greater than $2k$, since each earlier update at least doubles its argument. This proves eventual domination. Passing from $k$ to $\lfloor(k+1)/2\rfloor$ in the F-to-G thinning still beats every primitive recursive function, by using the maximum of that function through $2k+2$ as a new majorant.

Consequently none of these four $\forall k\,\exists w$ statements has a primitive recursive witness bound. The [PRA witnessing theorem][PRA] therefore precludes a PRA proof. This argument gives no obstruction to an upper proof in PA. In particular, the individual functions in the displayed growth calculation and its diagonal have routine totality proofs in PA.

## 6. Draft upper bound from one 2-huge cardinal

This adapts the [one-huge proof for P, §2][P]. The change in the reflection argument is to retain three final parameters and require only consecutive windows. The argument uses the distributive version of [finite generation for simultaneous filtering, §§1–3][filters]. It does not need the elementary proof of $P$ or an unbounded family of hugeness axioms.

### The input construction

For clarity, the needed facts about the earlier construction are as follows. At an ordinal width $s$ there is an algebra $F_s$. Each element acts by an increasing list of ordinals below $s$, with missing entries set to $s$. The first move of $x$ is denoted by $\delta(x)$, with $\delta(e)=s$. The only identity action is $e$. The algebra is left distributive, has the two identity laws of $P$, and satisfies
$$
         (x*y)\circ x=x\circ y,\qquad
         \delta(x*y)=x(\delta(y)).
$$
Restriction clips at a smaller width. Padding preserves old visible values and sends a proper row's missing entries to the new marker. Both preserve products. Every finite set generates a finite subalgebra.

Here is the mechanism of the last assertion. A proper label with list length $r<s$ carries a well-founded tree, with one child $L(b)$ for each $b\in F_r$, and $x*y=L(y|r)$. A finite set of generators projects to a finite set at $r$. By induction its projected closure is finite. Thus each proper node has only finitely many children reached using terms in the original generators. Starting with those generators and stopping at identity, the resulting finitely branching well-founded trees are finite. Every term is found there by following left factors, skipping identity left factors. The distributive construction requires each child rule to preserve products and to agree with the corresponding rules on all prefixes. It uses a canonical label for an initial cut. The definitions and the induction ensuring that restriction is well defined on trees are in the linked proof.

### Adding the new window

Use a set-derived embedding $j:V\to M$ with critical sequence
$$
 \kappa=\kappa_0<\lambda=\kappa_1<\nu=\kappa_2<\xi=\kappa_3,
 \qquad M^\nu\subseteq M .
$$
Here $\kappa_{i+1}=j(\kappa_i)$. This is the fixed 2-huge assumption. For the measure convention see [Hu, §14][Hu]. The critical point is inaccessible and the next two points are inaccessible by elementarity and closure. We need agreement through $\nu+1$ and need to place the entire new operation inside $M$.

Below $\nu$ the families and restriction data have hereditary size below $\nu$, by strong inaccessibility and the tree codes on finite paths. At $\nu$, each proper tree already occurs by padding from a smaller width. Its list is bounded, and by tree induction one can bound the widths needed by its fewer than $\nu$ children simultaneously. The same holds at $\kappa$, so the labels in $F_\kappa$ are fixed by $j$.

At $\nu+1$ a proper list of length $\nu$ must be the initial cut at $\nu$. A list of limit length cannot have final entry $\nu$, and any proper prefix at width $\nu$ has length less than $\nu$. Encode that canonical cut by a symbol. All remaining trees have fewer than $\nu$ nodes before those symbols, with lists of length less than $\nu$ and edge indices from a set of size at most $\nu$. Thus $|F_{\nu+1}|\le\nu$ by $\nu^{<\nu}=\nu$. Closure and the well-founded codes give the same computation in $M$.

In $M$ take the row $z$ of width $\xi+1$ with list $j\,''(\nu+1)$ and child rule $b\mapsto j(b)$ on $F_{\nu+1}$. The size bound and closure put both objects in $M$. Its first three moves are $\kappa\to\lambda\to\nu\to\xi$, and the next reaches the marker. Its children are legal by elementarity, the rule preserves products, and evaluation at image points verifies transport and exact intersection of ranges. For a prefix at $t$ with $q$ image points below it, $t\le j(q)$ and
$$
                   j(b)|t=j(b|q)|t .
$$
This proves compatibility of the child rules including their future behavior. Every proper prefix crosses since the displayed orbit does. Identity prefixes are fixed, and the proper initial cut at $\kappa$ is canonical because the smaller labels are fixed. This verifies that the root qualifies in the earlier construction.

Induct on the number of marks in $F_{\nu+1}$ ending in $\kappa,\lambda,\nu$ with witnesses for every consecutive quadruple. Three marks require no row. In $M$ keep the whole old list and its witnesses by agreement and padding. Append $\xi$ and use $z$ for the sole new window. The final three parameters are now $\lambda,\nu,\xi$. Elementarity returns the longer list to $V$ ending in $\kappa,\lambda,\nu$ at width $\nu+1$. The hypothesis on $j$ has stayed fixed.

Finally clip each selected witness just after its fourth point, pad back, and generate with $e$. The resulting algebra is finite by the lemma. The cap persists under products because the critical orbit of $a*b$ is the pointwise $a$-image of that of $b$, with repetitions at the marker allowed. Each proper row fixes levels below its first move and sends that level and everything above it to the marker in four applications. Hence the intrinsic order-4 comparison agrees with the first-move order. The marked points occur as levels of actual terms for lists of at least four marks. The argument of §3 now supplies all quadruples.

### What this would calibrate

Accepting this upper argument, each candidate is provable in ZFC plus one 2-huge cardinal. Let $T_H$ be ZFC with a separate existence axiom for every standard positive finite order of hugeness. By [Hu's preprint, Theorem A][Hu], LT over PA gives uniform arithmetic reflection for $T_H$, and so implies each candidate. If any candidate implied LT over PA, $T_H$ would prove its own consistency. Thus, assuming consistency and the indicated results, they are all strictly weaker than LT over PA.

The unresolved interval still includes PA and ZFC. The lower bound proves that the earlier primitive recursive solution cannot work uniformly. It does not show that set theory is needed. The appeal of C is the possibility of using continuation on arbitrarily complicated products for a stronger lower bound. The appeal of F is that the whole additional requirement can be checked by inspecting one input to a row.

## 7. Prior work and next test

The closest prior work is [Dougherty's critical-point calculation][D]. It already contains overlapping four-point windows and the hierarchy of chain recurrences. The target here is the **existence at all finite sizes** of bounded-orbit tables, especially F and C inside an order-3 algebra. The earlier [project comparison][growth] already recognized the value of a row surviving an extra input. I would use G as a comparison problem and put the most weight on F and C. [Van Name, §§2, 9 and Problem 10.2][VN] studies generalized Laver algebras and calibration by the algebra of a single embedding. The present questions grow a family of overlapping trajectories with fixed orbit bounds. A targeted search of these sources, work on Laver patterns and the project notes did not turn up the identical F or C questions. Priority is unresolved.

**Next test.** In the old [elementary construction][sol], the doubling step can place a final image very far away while the row has already stopped reading inputs. Try to lift a row all the way through the predecessor of its second image. For C, the 28-element obstruction shows that the obvious level shift can fail on the very first product. Can the weaker equation on that one product force continuation on a larger subalgebra when more marks are available? A competing upper-bound approach would use recursion on the number of marks with a separate recursion on interval length. The growth proof leaves that type of PA construction open.

[P]: ../../../huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md
[sol]: ../../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[criteria]: ../../../../method/criteria.md
[filters]: ../../../delayed-deletion/upper-bound-attempts/DD-generated-filters.md
[cuts]: ../../../huge/overlapping-triples/2026-12-26-huge-lower-3/copies.md
[growth]: ../../../huge/overlapping-triples/2026-12-26-huge-lower-5/README.md
[D]: https://arxiv.org/pdf/math/9205202
[VN]: https://arxiv.org/pdf/1812.02761
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[PRA]: https://www.andrew.cmu.edu/user/avigad/Talks/asl04.pdf#page=13
[twenty]: ../../../huge/overlapping-triples/2026-12-26-huge-elementary-4/README.md
