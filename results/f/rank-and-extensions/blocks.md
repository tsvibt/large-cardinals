> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/blocks.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Translating full blocks in the tree hierarchy

Paper argument toward [the huge one-extension criterion][H]. The two background constructions are [the tree algebra and the window argument][A]. I work in ZFC.

**Result.** Either F already holds, or for every inaccessible $a$,
$$
                 |\mathcal L_s|=a\qquad(a\le s<a\cdot3).
$$
Thus, given a huge cardinal and working toward a contradiction from failure of F, the literal rows in [H §3.2][H] exist for lengths below $a\cdot3$ in place of $a\cdot2$. One can include length $a\cdot3$ by clipping at the supremum of the images. This is still below the required common output $z$.

The main structural result is that, under failure of F, any full input block of length $a$ in a label of width strictly below $a\cdot a$ goes pointwise onto a whole output block. A single exception would give F by a new source of consecutive windows. Throughout, products of ordinals with natural numbers on the right denote repeated ordinal sums.

## 1. Shifts

Use the conventions and tree laws of [A §U1][A]. At width $s$ a proper label $x$ has a mask of order type $p=\ell(x)<s$, enumerated increasingly and extended with the marker $s$ from $p$ on. Its first move is $d(x)$, its child on $v\in\mathcal L_p$ is $x*v$, and the action on arbitrary inputs uses restriction $R_p$ first. We use the raw-tree convention for padding. Write $P_q$ for the cut at $q$. A root squaring to $e$ is the cut at its start by the trajectory identity and the initial-segment rule.

**Shift lemma.** Let $a$ be any infinite cardinal, $D=a\cdot m$ for a positive ordinal $m$ and $0\le t\le a$. There is a canonical isomorphism
$$
 H_D:\mathcal L_t\longrightarrow
 \{x\in\mathcal L_{D+t}: R_Dx=e\}.
$$
It fixes the initial segment below $D$ on actions and acts on the tail by translation of the original action, including its marker. It commutes with restriction above $D$ and raw padding. There is also a legal label $S_D$ of width $D+a$, length $a$, with
$$
                  S_D(i)=D+i\quad(i<a),\qquad S_D*v=H_D(v)
                   \quad(v\in\mathcal L_a).
$$

Here are details of the construction. At widths at least $D$ call labels fixing everything below $D$ high and all others low. The only ordinal arithmetic needed for shorter tails is
$$
                     q<D,\quad p<a\quad\Longrightarrow\quad q+p<D.
$$
At width $D+p$ for $p<a$, a low label therefore has length below $D$ by counting its mask before and after $D$. At any width a high label $h$ fixes by left multiplication every label padded from width $q<D$. Indeed $h*P_q=P_q$ by the root observation. Apply $h$ to $P_q*v=v$ and restrict to $q$.

We first record a uniqueness fact that also applies at larger widths. A high proper label of length $D+p$ with $p<a$ is determined by its mask and its children on the high arguments at width $D+p$. On a low argument $y$ at that width, $q=\ell(y)<D$. The value $h*y$ has length $q$ and its mask is given by applying $h$ to the outputs of $y$, since $h$ fixes through $q$ and is ordinary at all these outputs. Its child on $v\in\mathcal L_q$ is
$$
                   (h*y)*v=h*(y*v).
$$
Use induction on $y$, since $y*v$ is a child and agreement on all high arguments is already known.

Construct $H_D$ by induction on $t$, with a further induction on the tree being shifted. Write $H$ for this shift. Put $H(e)=e$. For proper $x\in\mathcal L_t$ of length $p$, take the prescribed translated mask, of length $D+p$. Its rule $U_x$ on $\mathcal L_{D+p}$ is as follows. Denote the proposed ordinal action by $h$.

* On high inputs put $U_x(H(v))=H(x*v)$ for $v\in\mathcal L_p$. The representation of the input uses the shorter width, and the output uses a child of $x$.
* On a low input $y$ of length $q<D$ take the mask $h\,''A_y$ and children $U_x(y*v)$ for $v\in\mathcal L_q$. This is recursion on the low input, stopping at high inputs.

For the identity take $U_e$ to be the identity. We supply the checks because transporting the masks alone does not suffice.

The low-input construction preserves first moves below $D$ and commutes with restriction below or at $D$, where the result is the old restriction. At a width $D+u<D+t$, put $p_u=\operatorname{otp}(A_x\cap u)$. The prefix calculation is
$$
 R_{D+u}U_x(y)=U_{R_u x}(R_{D+p_u}y).                                \tag{1}
$$
On high inputs this follows by restriction of $x*v$ and the inductive shift rule on its child. On low inputs the two masks agree by clipping. At each retained child index $v$ the rule is the same calculation on $y*v$, since restriction commutes with products and $v$ is padded from below $D$. This proves (1) by child induction, including the full-prefix case. The same calculation below $D$ uses $h$ equal to the identity there. For the legality of a low output, the visible child equations follow by applying the increasing map $h$ to the old equations, using $U_x(w)h=h w$ on input levels. That identity follows from the mask rule for low $w$ and the high shift rule for high $w$. Exact intersection follows by the same argument, using exact intersection for $x*v$ on the high tail. An initial-segment mask of a low output must be unchanged below $D$. Its old input was the corresponding cut, whose children remain unchanged since $U_x$ fixes all raw labels padded from widths $q<D$ by the recursion. Prefix legality now follows from (1) and the smaller widths.

For clarity, the product verification and the last legality test for low outputs can be interleaved. With low left argument $y$, the identity
$$
                 U_x(y*w)=U_x(y)*U_x(w)                             \tag{2}
$$
follows from the rule just given and $R_qU_x(w)=R_qw$. With two high arguments it is the product identity for $x$ and the inductive high rule for the child $x*v$. With a high left argument $h_0=H(v)$ and a low right argument $y$, compare
$$
                   U_x(h_0*y)\quad\text{and}\quad H(x*v)*U_x(y).
$$
The masks agree by transported evaluation on the tail and fixation below $D$. In detail, both lists are obtained from the list of $y$ by the same composite action $h h_0=H(x*v)h$, stopping at the first saturation. Their common length is at most $q$. On any retained child index $w$ the same comparison applies with $y*w$ in place of $y$, since the high left factors fix $w$. This proves (2) by induction on $y$.

One well-founded ordering for these checks is by height of the low input trees. Left multiplication by any high label on a low input of length below $D$ need not decrease the height of its high descendants. Instead use height **pruned at the high nodes** for the low-input induction. This pruned height cannot increase under such a multiplication. Indeed the result remains low with length at most the old length, and each retained child is the same multiplication on an old child, with high children staying high. At a given pruned height first form the low outputs and check their masks and prefixes. Their own product tests are (2) for pairs of children of the old input, already available at smaller height or for high arguments. Then prove (2) with high left argument at this height by the preceding comparison. The low-left formula is immediate whenever both outputs are formed. This avoids assuming legality of a tree to prove that very legality.

These verifications give legal children for $H(x)$, its product rule, and its prefixes by (1). The new tree's equations on high arguments are those for $x$, and on low arguments are the mask rule above. Crossing is translated from $x$. If $x$ is an initial cut, the rule is the identity padding by the construction. The induction also gives compatibility with padding, since the rule on the same input domain is unchanged when a proper $x$ is padded. In particular the shift is a homomorphism, and injectivity follows by recovering the mask and the shifted children.

For surjectivity, given a proper high tree, delete the fixed initial segment of its mask and retain only the children on high inputs. Its length is $D+p$ for $p<t$. The shorter-width isomorphism identifies all those inputs with $\mathcal L_p$. By induction on the given high tree its high children come from shifted labels. This defines a legal tail tree. Its child equations, product identity and prefix rules follow from those of the high tree on the high arguments, using the shorter-width isomorphism for the proper prefixes and injectivity for the products. Crossing, identity and the initial-cut condition descend directly. The uniqueness fact then recovers the original high tree from this shift. This completes the induction.

Finally the mask $[D,D+a)$ with rule $H_D$ gives $S_D$. Its prefixes through $D$ are the empty cut at positive widths and the identity at zero, and at $D+u$ use the shift on $\mathcal L_u$. The visible equations are translation, and the product law is the shift isomorphism. The orbit $0,D$ saturates at the next step. This proves the lemma.

**One more position.** The same isomorphism extends to $t=a+1$. A low label at $a+1$ relative to $a$ has length below $a$, and the only proper label there of length at least $a$ is $P_a$. Set $H_D(P_a)=P_{D+a}$. This has the required action and product rule by restriction at $D+a$. Every other proper label has the shorter input domain needed by the preceding construction. Its width induction and child induction are unchanged, using the prescribed cut if that child occurs. Conversely, among labels high at $D$ in width $D+a+1$, a proper one of length at least $D+a$ must be $P_{D+a}$. Indeed, if its restriction at $D+a$ is proper then its mask there has length $D+\xi$ for $\xi<a$, and appending at most one point leaves the length strictly below $D+a$. The remaining labels are recovered by the same pruning argument. The shift thus gives a row $S_D^+$ of width $D+a+1$ with mask $[D,D+a+1)$, restricting at $D+a$ to $S_D$. The orbit crosses also for $D=a$, with the extra value $D+a$ before saturation.

## 2. A block which is not translated gives F

Now take $a$ inaccessible. We first allow a fixed prefix of length $B$, where $B$ is a multiple of $a$, possibly zero. Write $H_0$ for the identity. Let $Y$ fix all inputs below $B$, be ordinary on every $B+i$ for $i<a$, and have width less than $a\cdot a$. Write $t=\sup_{i<a}Y(B+i)$. Then $t=D+a$ for a multiple $D=a\cdot m\ge B$ with $m<a$. Indeed $\operatorname{cf}(t)=a$, whereas any nonzero offset in a block has cofinality less than $a$ and a nonzero limit multiple $a\cdot\delta$ with limit $\delta<a$ has cofinality $\operatorname{cf}(\delta)<a$. If $D=B$ then $R_tY=e$, since its mask at width $t$ already has length at least $t$.

Suppose $D>B$. We claim $Y(B)\ge D$. Otherwise take $p<a$ with $Y(B+p)\ge D$, and an infinite cardinal $p<\lambda<a$. Use the shift $S_\lambda$ from §1 with block size $\lambda$, padded from width $\lambda+\lambda$ to $a$. Apply $H_B$ to this padded label and pad to the width of $Y$. The product $Z=Y*H_B(S_\lambda)$ satisfies
$$
               d(Z)=Y(B)<D,\qquad Z(Y(B+p))=Y(B+\lambda+p)<t .
$$
Yet $R_t Z$ has mask length at most $D$, since its part below $D$ has order type $q<D$ and $q+a\le D$. This contradicts its ordinary value at $Y(B+p)\ge D$.

Consequently $Y_0=R_tY$ has mask of length exactly $B+a$ and
$$
                Y_0(B+i)=D+f(i)\quad(i<a)
$$
for a strictly increasing $f:a\to a$. For $v\in\mathcal L_a$ the child on $H_B(v)$ is high at $D$ by the first-move equation. By the shift lemma put
$$
                Y_0*H_B(v)=H_D(\Phi(v))\qquad(v\in\mathcal L_a).
$$
Then $\Phi$ is an identity-preserving homomorphism, and with $f(a)=a$ its properties include
$$
 \Phi(v)(f(i))=f(v(i)),\quad d(\Phi(v))=f(d(v)),\quad
 A_{\Phi(v)}\cap f\,''a=f\,''A_v .
$$
Moreover $\Phi(P_p)=P_{f(p)}$ for $p<a$ by the root equation. Hence
$$
                      R_{f(p)}\Phi(v)=\Phi(R_pv)                     \tag{3}
$$
using padding to $a$ on both sides. This calculation uses the homomorphism of trees.

**Suppose $f$ is not the identity.** Let $i$ be its first moved point. It fixes all smaller ordinals, and $\Phi$ fixes every padded member of $\mathcal L_i$. Indeed, induct on the input width $u\le i$ and then on a raw tree there. For a proper label $v$ of length $p<u$, the outputs at indices below $p$ are fixed and the output at $p$ stays saturated by the displayed evaluation identity. Thus its mask does not change. Its child indices in $\mathcal L_p$ are fixed by the width induction and the corresponding children are fixed by tree induction. The argument for an identity order map works through $u=a$ as well.

Define $i_h=f^h(i)$ for finite $h$. These ordinals strictly increase below $a$. At each positive width $w\le i_3+1$ use the clipped mask $f\,''a\cap w$ and $q_w=\operatorname{otp}(f\,''a\cap w)$. Through $i$ take the identity. Above $i$ take the tree with children
$$
                 v\longmapsto R_w\Phi(v)\qquad(v\in\mathcal L_{q_w}).
$$
Here $q_w<w$ since the orbit through $i_4$ crosses $w$, and $w\le f(q_w)$. These are legal labels by induction on $w$. Evaluation, first moves, exact intersection and the homomorphism law are inherited from $\Phi$ by clipping. The prefix calculation at $u<w$ is $R_u\Phi(v)=R_u\Phi(R_{q_u}v)$ by (3). Through $i$ this gives $R_u v$, and when $i<w\le f(i)$ the whole rule is canonical cut padding by fixation on $\mathcal L_i$. These are the full-prefix and initial-segment checks.

Pad the resulting label at $i_3+1$ to $a$. Its successive images by $\Phi^h$ realize all consecutive four-point windows $(i_h,i_{h+1},i_{h+2},i_{h+3})$. By [A §§U3–U4][A] this gives Q and then F. Briefly, restrict each of the finitely many required windows just after its fourth point, pad back to $a$ and generate a finite algebra. The fourth power of each generator cuts at its start and the property is inherited by products. In five points, transporting the first window by the last row $y$, by $y*y$, and by $y*(y*y)$ gives the three windows omitting one of the interior marks. Induction on span yields every quadruple. The cut to the third-power subalgebra gives F on dropping the last mark.

**Under failure of F**, therefore, $f$ and $\Phi$ are both identities. When $B=0$ and $D>0$ this identifies the entire restriction $R_tY$ with $S_D$. For general $B$ it proves the pointwise assertion for the block following the fixed prefix.

Now consider **any** label $Y$ with complete input block $[A,A+a)$ for $A=a\cdot k>0$. By the case $B=0$ its first block satisfies $Y(i)=B+i$ for some multiple $B$ and all $i<a$. Put $Z=Y*S_A$, padding $S_A$ to the width of $Y$. Its first move is $Y(0)=B$, and
$$
                   Z(B+i)=Z(Y(i))=Y(A+i) \qquad(i<a).
$$
Thus the fixed-prefix case applies to $Z$. In particular complete input blocks of $Y$ go onto complete output blocks in increasing order, although blocks may be skipped.

## 3. Counting through the third block

Assume F fails. The count up to $s<a+a$ follows from [H §3.1][H], or directly by §1 at $D=a$, with fewer than $a$ high labels at width $a+\xi$ for $\xi<a$ and fewer than $a$ children for each low label there. Consider
$$
                    s=a\cdot2+\eta,\qquad 0\le\eta<a.
$$
Every label low at $a\cdot2$ has length below $a\cdot2$. Otherwise two complete input blocks have to go to the only two complete output blocks, giving $R_{a\cdot2}x=e$. Use the following disjoint classes.

1. Labels fixing through the first two blocks, including $e$, number fewer than $a$ by §1 with $D=a\cdot2$.
2. Labels high at $a$ and low at $a\cdot2$ have length $a+\xi$, $\xi<a$, by the two-block argument. There are at most $a$ possibilities for their masks since the first block is fixed and the remaining list has length less than $a$. By the uniqueness fact in §1 retain only their high-at-$a$ children and iterate, stopping at class 1. At each node there are fewer than $a$ high arguments by §1 on $a+\xi$, and the path alphabet has cardinality at most $a$. Regularity gives fewer than $a$ nodes in each pruned tree, counting finite depths. Thus there are at most $a^{<a}=a$ possibilities.
3. Labels $x$ low at $a$ of length at least $a$ have length $a+\xi$ with $\xi\le\eta$, and $R_{a\cdot2}x=S_a$ by §2. Their masks are therefore determined by subsets of the last partial block. We show that the mask and the children on inputs high at $a$ suffice. Such children are high at $a\cdot2$ by the first-move equation. There are fewer than $a$ possible choices of the whole tuple for fixed $\xi$ by class 1 and inaccessibility.
4. The remaining labels have lengths less than $a$. Their masks have at most $a$ possibilities and each child alphabet has cardinality below $a$. Prune at the other classes and count as in class 2.

For the promised uniqueness in class 3, take a low $y\in\mathcal L_{a+\xi}$ of length $p<a$. The label $Z=x*y$ is high at $a$ and has length exactly $a+p$, by evaluating at $x(i)=a+i$ for $i\le p$. Its mask is thereby determined. For any $v\in\mathcal L_p$, we have $x*v=H_a(v)$ as raw trees. Indeed $x*v$ is fixed by the cut $x*P_p=P_{a+p}$ and its restriction at $a\cdot2$ is $S_a*v=H_a(v)$. Thus
$$
                        Z*H_a(v)=x*(y*v).
$$
By induction on low $y$, stopping at high arguments, these values are determined. They are the complete high part of the rule of $Z$ at width $a+p$. The uniqueness fact of §1 recovers $Z$, as required.

The lower cardinal bound follows from the cuts, proving $|\mathcal L_s|=a$ for all $a\le s<a\cdot3$.

## 4. Huge rows and the endpoint of the count

Use [H §§2–4][H]. For the huge ultrapower $j:V\to M$ write $r=\operatorname{crit}(j)$, $a=j(r)$, $b=j(a)$, $\sigma=\sup j\,''a$, and let $M_2$ be the internal ultrapower in $M$ by the image measure. Put $Y=V_{j(b)}^{M_2}$. The external restriction $j|M:M\to M_2$ is elementary, $M$ is closed under $a$-sequences in $V$, and $M_2$ under $b$-sequences in $M$. In particular $M$ and $M_2$ agree below $b$ in rank. Assume F fails. This arithmetic assumption holds in the transitive models as well.

For each $a<l<a\cdot3$, §3 in $M$ gives $|\mathcal L_l^M|^M=a$. Exactly as in [H §3.2][H], both $j\,''l$ and the graph of $j$ on $\mathcal L_l^M$ belong to $Y$. The ordinary image mask and child rule therefore give legal rows of length $l$ and width $j(l)$ in $Y$. They start at $r$, send $r\mapsto a\mapsto b$, and restrict at $b$ to the same fixed prefix $T$ as in H.

At $l=a\cdot3$ use width
$$
                        s=\sup j\,''l=b\cdot2+\sigma.
$$
The mask belongs to $Y$ by the two closures applied to its $a$-sized enumeration. The sequence of graphs on $\mathcal L_\xi^M$ for $0<\xi<l$ also belongs to $Y$ by those closures, since the graphs individually belong to $M_2$ and the sequence is indexed by an ordinal of cardinality $a$ in $M$. These objects have rank below the inaccessible $j(b)$ of $M_2$.

For $y\in\mathcal L_l^M=\mathcal L_l^{M_2}$ the individual label $R_s j(y)$ is in $Y$. It is the unique member $v\in\mathcal L_s^Y$ satisfying
$$
                R_{j(\xi)}v=j(R_\xi y)\qquad(0<\xi<l).                \tag{4}
$$
Existence for each $y$ follows externally from $j|M$ and the restriction law. For uniqueness at a limit width, equality of cofinally many restrictions first determines the masks. If the labels are proper, on each common child index the children also have equal cofinally many restrictions by the product rule. Well-founded induction on the first tree proves equality. The test (4) is internal to $Y$ using the mask enumeration and the sequence of graphs. Thus $Y$ can collect the whole child rule by Replacement without a bound on $|\mathcal L_l|$. The short-prefix calculation of H now gives a legal tree. At $w<s$ with $q=\operatorname{otp}(j\,''l\cap w)$ we have $w\le j(q)$ and $R_w R_s j(y)=R_w j(R_qy)$. At the full width the visible equations, exact intersection and homomorphism follow by clipping $j(y)$ at $s$, since $s\le j(l)$. The orbit still crosses because $l<b$.

## 5. What is still missing

The original sufficient condition requires length above a common output $z$ that exceeds an inaccessible above $a$ in the higher model. None of the finite block lengths reaches that output. The literal-image obstruction in [H §4.1][H] still applies above $\sigma$.

### Width and shape restrictions for synthetic rows

One consequence of §1 for a proposed replacement row $x$ with the specified prefix is
$$
                  x(D+i)\ge x(D)+j(i)\qquad(i<a)
$$
for each nonzero multiple $D$ of $a$ with $D+a\le\ell(x)$. Put $Z=x*S_D$. We have $Z(x(i))=x(D+i)$ and $Z(0)=x(D)$, so the assertion follows by strict increase through $x(i)=j(i)$. In particular taking the tail to be $a+i\mapsto b+i$ fails already at $i=r$.

For $D+a<\ell(x)$ there is a stronger restriction. In this case $S_D^+$ is available in the domain. Put $Z^+=x*S_D^+$. Then
$$
                   Z^+(b)=Z^+(x(a))=x(D+a)
$$
is ordinary, and $Z=R_{x(D+a)} Z^+$ by applying $x$ to $P_{D+a}*S_D^+=S_D$. Strict increase now proves that $Z$ has length exactly $b$. In particular
$$
                         x(D+a)\ge x(D)+b.
$$
If also $x(D+a)<b\cdot b$ and F fails, §2 applied at $b$ to the cut $Z$ at this width forces $x(D)$ to be a multiple of $b$ and
$$
                         x(D+i)=x(D)+j(i)\qquad(i<a).
$$
The use of the extra position matters since $x\,''a$ alone is bounded below $b$.

[H]: ../huge-one-extension/README.md
[A]: ../full-domain-triples/reports/F-upper-bound-audit.md
