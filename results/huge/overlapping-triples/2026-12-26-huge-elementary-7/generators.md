> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-7/generators.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for §§1 to 6. These are checked by a second reader (two reports, both by Claude, claude-opus-5-6), assuming the parts used of three earlier notes, which are drafts: [the action rules](../2026-12-26-huge-lower/README.md), [composition of labels](../2026-12-26-huge-elementary-4/README.md) and [doubling](../2026-12-26-huge-elementary-5/README.md). §§7 and 8 stay draft. Changes at import: 1 link remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-p-chain-comparisons-refuted-summary.md](../../../../reviews/2026-12-31-claude-p-chain-comparisons-refuted-summary.md), for §§1 to 6 only.

# Why the finite checks suffice

[Result and construction](README.md) · [Verifier](check.py) · [Six-mark certificate](p6.json)

The verifier checks some equations only on generators. This is sufficient because we can establish preservation of a restricted class of products **before** proving distributivity. The restriction concerns the left operand. Both inputs must already have been constructed in order to use a product for generation.

## 1. Induction data and notation

Use the [doubling construction, §§2–4][double] and its notation. The identity $e$ is encoded by 0. Write $A_i$ for the stage ending at $2^i$, and $\pi_k$ for projection down to $A_k$ from any later stage. At stage $i>0$ put $B=A_{i-1}$, $s=2^{i-1}$, $u=K_s\in B$, and write $\ell$ for the bottom jump of $B$. Write $J,I_c,X$ for the core constructors and $\rho=\pi_{i-1}$. Here $I_c$ is $i_c$ of the doubling construction. All subscripts denoting cuts are **levels**. In particular $K_0$ differs from $e$.

At every completed stage we have the table laws of P, the cut and bottom jump laws of [doubling][double], the indicated levels, and the homomorphic projections. We also have the [composition operation][comp] on labels, written $p\circ q$, represented by $L_p L_q$ in that order. A proper label is one other than $e$. In $B$, for proper $p$,

$$
p\circ u=p,\qquad p\circ \ell=p\circ K_0=K_0.
$$

The first follows by one reduction since $p*u=e$. We also use $\ell\circ p=\ell$ if $d(p)>0$, and $K_0$ otherwise. The four-label stage $A_0$ satisfies the base assertions by direct calculation.

Here are the added labels in the form needed for the proof. Each index $f$ at stage $i$ gives $R_f=Y_{f,e}$ at level $2^{a_f}<s$, predecessor $b_f$ of the same level in $B$, and a map $q$ on these indices with $q(q(f))=q(f)$, $b_{q(f)}=b_f$, $a_{q(f)}=a_f$. Below we also write $q$ for $q(f)$ when $f$ is fixed. Call fixed indices virtual. For proper $p$ put $Y_{f,p}=Y_{q,p}$, and in each virtual family put

$$
Y_{q,u}=R_q,\qquad Y_{q,\ell}=I_u(b_q),\qquad Y_{q,K_0}=I_e(b_q).
$$

The other tags in a virtual family are separate. Act by $J(v)*Y_{f,p}=Y_{f,v\circ p}$, and put $\rho Y_{f,p}=\rho J(p)*b_f$. These rules agree at the identifications by the composition laws above, $\rho J(p)=u$ for level-zero $p$ and $e$ otherwise, and $I_e(b)=I_e(u*b)$. For example a proper left factor makes the second tag proper, so forgetting the difference between $f$ and $q$ is consistent. Also $J(\ell)*z=I_u(\rho z)$ and $J(K_0)*z=I_e(\rho z)$ on **all** labels. For the new inputs use the formula for $\ell\circ p$ and the fact that $K_0\circ p=K_0$.

A record defines $H_f:A_t\to A_i$ for $1\le t\le i-1$ and $F_f=H_f\pi_t:B\to A_i$. Ultimately we require

$$
L_{R_f}=F_f\rho,\qquad L_{Y_{f,p}}=L_{J(p)}F_f\rho. \tag{1}
$$

Use (1) initially on the canonical representatives only. The core has priority in an identification, then the specified representative of a remaining tag. We prove (1) for every presentation below. The definition of $H_f$ uses the new upper action and core labels, so it does not depend on any unresolved action in (1).

## 2. A restricted generation argument

Call every element of $A_0$ clean. At a later stage take $e$, every $J(p)$, every $X_p$ and $I_c(a)$ for clean $a$. Take their **values**, including any labels identified with them. These sets are used just in the proof. Say a map is admissible if it takes clean inputs to clean outputs and preserves $x*z$ whenever $x$ is clean, for arbitrary $z$. Admissible maps compose.

Let $S_0=A_0$ and

$$
S_i=I_{K_0}(S_{i-1})\ \cup\ \{X_e\}\ \cup\ \{R_f:f\text{ at }i\}.
$$

The whole stage is generated from $S_i$ using only products with clean left operand. Inductively $I_{K_0}$ copies all the old generation steps. Then $X_e*I_{K_0}(a)=J(a)$ gives every upper label. These in turn give $X_p$ and $Y_{f,p}$ by acting on $X_e$ and $R_f$. They also give $I_c(a)$ by acting on $I_{K_0}(a)$ with $J(p)$ such that $p*K_0=c$. For this last assertion every stage has a row sending level 0 to each level including infinity. This holds at the base. In a doubling use the inclusion for the old range and $X_h$ for $s+h(0)$, with the convention $s+\infty=\infty$.

Consequently two admissible maps out of $A_i$ that agree on $S_i$ agree everywhere. The proof follows the generation steps, using agreement already established on **both** operands. No assumption that equality on levels implies equality of labels is involved.

## 3. What can be used before verifying any new row

All earlier stages are complete by induction. Every left multiplication there preserves cleanliness, in addition to being a homomorphism. For the current stage we first establish the following weaker facts.

* Projection $\rho$ is admissible. The core formulas prove this on core pairs by [doubling][double]. For an upper left operand and an extra right label use the projection of $Y$ and the preservation of $\circ$ by $\rho J$ between old tables. For a lower core left operand the computation depends only on the projection of the right input, so a core input with that projection suffices. Clean labels project to clean labels.
* Multiplication by any $J(v)$ preserves cleanliness and distributes over products with **core** left operand and arbitrary right operand. For an upper left operand and an extra right label use $(v*p)\circ v=v\circ p$ in the tag. For a lower core left operand use the projection calculation just given and replace the right input by a core representative of its projection. Cleanliness follows by inspection of $J,I,X$.
* Left multiplication by any lower core label is admissible. It factors through $\rho$ and an old multiplication, followed by $I_c$ or $J$. These last two are homomorphisms by doubling and preserve cleanliness. The core inclusions $I_{K_0}$, endpoint stretches $I_u$, and final cut $L_{J(u)}$ can therefore be used as admissible maps.

Here is a useful calculation for moving between stages. Suppose $D=A_{j+1}$ and let $\eta:D\to A_i$ either stretch the endpoint successively to the end of $A_i$, or first clip the last level by its cut and then use ordinary inclusions. The empty sequence is allowed. The image of the core of $D$ lies in the core at the target and the restriction is a homomorphism. For **lower core** $x$ in $D$,

$$
\eta(x)*w=\eta(x*z)\qquad\text{if }\pi_j w=\pi_j z,\quad z\in D. \tag{2}
$$

Indeed a lower core row reads only $\pi_j$. The last cut acts by an upper row, changing the $I$ tag or composing the $X$ index on the left, so clipping that row also clips its output. Each subsequent inclusion or stretch reads the projection of $w$ one stage down and places the result by the same map. The same argument shows $\pi_j\eta=\pi_j$ on the core.

For any identity-preserving homomorphism $h:A_{t-1}\to A_j$ write $A(p)=\eta J(h(p))$, where $J$ lands in $D$. We have, on arbitrary current inputs,

$$
L_{A(p)}L_{A(r)}=L_{A(p\circ r)}. \tag{3}
$$

Every $A(p)$ is clean, and $A$ is an identity-preserving homomorphism into the core. Perform the old word reductions $pr\mapsto(p*r)p$ after applying $A$. Each step is valid by distributivity of $L_{A(p)}$ on a product with clean left operand $A(r)$, proved above. This argument uses no composition theorem for the unfinished stage.

## 4. The maps on the source tables

Fix a record $f$ and abbreviate its parameters to $a,t,j$. Put $r=2^{t-1}$, $v=2^j$. The record has $0\le a<t$ and $t-1\le j<i$. It defines $h:A_{t-1}\to A_j$ by inclusion followed by multiplication by the record's $m$. This is an admissible homomorphism. It fixes level 0, takes the last level $r$ to $v$ and takes the bottom jump to the bottom jump, by the checks and $d(m)=2^a>0$. It transports all cuts by induction. Thus its level action is strictly increasing through the last ordinary input.

Use $\eta$ of §3 with the stretch option when the top flag is true and the clip option otherwise. On the core of $A_t$, the prescription is

$$
H_f=\eta\,\Delta h,
$$

where $\Delta h$ applies $h$ to every index in $J,I,X$. It is well defined and homomorphic there by [doubling, §4][double]. It preserves cleanliness. The level action through $2r-1$ consists of the two copies of the action of $h$, at offsets 0 and $v$. The value at $2r$ is $2^i$ or infinity according to the flag. All cuts are transported, including when the final one dies.

For each added source family $g$, the record gives $y_g\in A_i$ as its image of $R_g$. The rule on tags is

$$
H_f(Y_{g,p})=A(p)*y_g,\qquad A(p)=H_f(J(p)). \tag{4}
$$

The checks on $p=K_r$, the bottom jump, and $K_0$ in $A_{t-1}$ verify the three identifications in a virtual family. For any other family the first of these checks gives $A(K_r)*y_g=y_{q(g)}$. For every proper $p$ use (3) and $p\circ K_r=p$ to get $A(p)*y_{q(g)}=A(p)*y_g$. Thus all identifications are covered. Equation (3) now proves preservation of every product with upper left operand, using (4) and the core calculation.

The prefix check gives $\pi_j y_g=h(b_g)$. This also verifies the level of $y_g$, since $d(b_g)<r$ and $h$ takes that level strictly below $v$. For all inputs we have

$$
\pi_j H_f=h\pi_{t-1}. \tag{5}
$$

On the core this is the projection law of $\Delta h$ and (2)'s projection observation. For $R_g$ it is the prefix check. Extend to all tags by (4), since each projection already preserves products with clean left operand and $A(p)$ is clean. In particular the level calculation holds on the extra labels too. Finally (2) and (5) prove preservation of products with any lower core left operand. Its image before placement is a lower core row reading only $\pi_j$, which is exactly the information supplied by (5). This proves admissibility of $H_f$ for every record simultaneously.

## 5. Three tests on generators

We can now use the generation argument. All left multiplications in $A_i$ are admissible. For an extra label in canonical form this follows by (1) from admissibility of $H_f$, the projections and the upper action. Core labels were dealt with in §3.

**Projection and clipping.** The verifier checks the following equalities of maps from $B$ on $S_{i-1}$. Write $\iota=I_{K_0}:B\to A_i$.

$$
\rho F_f=L_{b_f},\qquad L_{J(u)}F_f=L_{R_{q(f)}}\iota. \tag{6}
$$

All maps are admissible, so the equalities hold on $B$. The right side of the second is $F_{q(f)}$. This proves (1) for all presentations. Indeed a proper $p$ ignores the clip by $J(u)$ because $p\circ u=p$. Thus its action on $F_f$ equals its action on $F_{q(f)}$. The tag $u$ acts trivially on $F_{q(f)}$ by (6) for the virtual family. The tags $\ell,K_0$ give $I_u L_{b_f},I_e L_{b_f}$ by (6) and §1, exactly the core formulas on those inputs.

Projection is now a homomorphism on the entire stage. For a new left input apply (6) and the upper rule. The fact used here is

$$
L_{c*b}=L_c L_b\quad\text{when }c\in\{e,u\},\quad d(b)<s.
$$

For $c=u$ this follows from left distributivity and $(u*b)*u=e$, since every proper row kills the last level. Equivalently, substitute $u*z$ for $z$ in $L_{u*b}$ and use $(u*b)*(u*z)=u*(b*z)$.

**Mixed products.** For each $g$ at stage $t$ the last test compares maps out of $A_t$ on $S_t$,

$$
H_f L_{R_g}=L_{y_g}H_f. \tag{7}
$$

Again both sides are admissible, so this is an equality on all inputs. To deduce the same for a left operand $Y_{g,p}$ we need one more calculation. For every $w$ of level below $2^j$,

$$
L_{A(p)*w}=L_{A(p)}L_w. \tag{8}
$$

Here is a proof which avoids cancelling upper rows. In any doubled stage the corresponding identity $L_{J(c)*b}=L_{J(c)}L_b$ for lower $b$ follows from the $I,X$ rules and (1) for $Y$. The upper multiplier changes a tag or composes it on the left. In each case this has exactly the effect of acting on the output of the lower row.

To see (8), start in $A_{j+1}$, where $A(p)$ before placement is upper, still upper after an optional last clip. If it is the identity the claim is immediate. At a subsequent step it is placed as $I_c(a)$ with $c$ the inclusion or stretch tag. If $a$ lies below the old last level, then

$$
(I_c(a)*w)*z=I_c((a*\rho w)*\rho z)
             =I_c(a*(\rho w*\rho z))
             =I_c(a)* (w*z).
$$

Here $d(\rho w)<2^j\le d(a)$, so $a*\rho w$ lies below the old top. Projection is now a full homomorphism. If $a$ is the old last cut then $I_c(a)$ is upper, and the upper calculation applies directly. This proves (8) by induction over the placement steps.

Apply (8) to $w=y_g$ using $d(y_g)<2^j$ from (5). By (1), preservation of upper products and (7),

$$
\begin{aligned}
H_f(Y_{g,p}*z)
 &= A(p)*(y_g*H_f(z))\\
 &= (A(p)*y_g)*H_f(z)
  = H_f(Y_{g,p})*H_f(z).
\end{aligned}
$$

Thus every $H_f$ is a full homomorphism. This order of proof is important. It is (6) that allows use of (8) even when the source and target have new rows with overlapping ranges.

## 6. Completing the induction

Every lower multiplication is now a homomorphism provided upper multiplications are. The remaining check for $J(c)$ is a product with $Y_{f,p}$ on the left. By (1) and the upper composition law, both sides apply $L_{J(c\circ p)}F_f$ to the projected right argument. On the right of distributivity there is an extra $L_{\rho J(c)}$ before $F_f$. This map is the identity unless $d(c)=0$. In that case $F_f(u)$ is either $e$ or the final cut, by projection to the source and the endpoint calculation in §4. The extra action therefore disappears because $c\circ p$ is proper. This proves distributivity. Formula (1) and the core formulas finish the lower multiplications.

The new labels transport cuts by their definition. On levels their action is $H_f$ through input $2^t$ and infinity thereafter, followed by the upper tag. It fixes the levels below $2^a$ and takes $2^a$ to at least $2^t$ by the first-image test. It increases strictly until saturation. Thus it raises every remaining ordinary input and its third iterate kills precisely the inputs at or above its own level. Core level actions on new inputs follow from the projection and tag formulas. No new label is at 0 or at the last level. The bottom jump laws persist because that jump projects to $K_0$ and each added row fixes level 0 and transports cuts. This completes the induction, including preservation of cleanliness by every left multiplication.

The argument concerns exactly the finite list of records that passes the tests. The construction of a list from a smaller table is a search procedure. The proof needs no assumption that such a search always succeeds.

## 7. A check on the first four stages

The new construction recovers the [previous five-mark example](../2026-12-26-huge-elementary-6/endpoint.md) **before reduction**. The four-stage table here is isomorphic to that entire 2,226-element table. Under the renaming in [prefix.py](prefix.py), every nonvirtual family $f$ corresponds to one old family. Its old tag $u$ corresponds to $R_{q(f)}$ here. The remaining proper tags of $q(f)$ go back to the same tags of the old family.

For an independent check, generate the old table.4 file as in the linked note. Run the following in the present directory.

~~~sh
python3 prefix.py /path/to/table.4
~~~

The script checks bijectivity of the renaming, all levels and all 4,955,076 products. This comparison is optional. In particular, none of the verification of the six-mark example assumes that the previous computation was correct.

[double]: ../2026-12-26-huge-elementary-5/README.md
[comp]: ../2026-12-26-huge-elementary-4/README.md

## 8. A single candidate recursion

A second experiment dispenses with the supplied exponent table. Run

~~~sh
python3 iterate.py
~~~

The script imports the label enumerator from [prefix.py](prefix.py) and uses [build.py](build.py) and [check.py](check.py). It reads **no certificate or saved table**. An optional output path writes the last certificate. It uses a different numbering from the supplied certificate, which was obtained from the reduced table.

Start with $A_1$ from an ordinary doubling, marked $0,1,2$ and carrying the single seed $X_e$. Use the entire raw multiplication table of the last stage as the next exponent algebra. Keep the consecutive witnesses as the exponent seeds. The candidate rule sends marks $M$ to $\{0\}\cup\{2^j:j\in M\}$. Each round reruns the same builder. In addition to verification, the script compares all the records of the old stages with the new ones up to renaming, including the old seed descriptions and every entry in the lists of images. Through the input stage 4 the tuple consisting of the first moved digit, source, lower target, top flag and virtual status names a record uniquely within its stage. That last convenience is used only for comparing the two lists.

| Marks after the round | Input labels | Number of doublings from the four-element base | Ordinary width |
|---|---:|---:|---:|
| $0,1,2,4$ | 9 | 2 | 5 |
| $0,1,2,4,16$ | 36 | 4 | 17 |
| $0,1,2,4,16,65536$ | 2,226 | 16 | 65,537 |

All three rounds succeed and preserve the earlier stages up to renaming. This suggests a precise sufficient target for a weak proof of P. Prove that on the iterates starting with $A_1$, the closure in the builder always yields records satisfying §§1–6, and that the selected rows have the specified trajectories. The comparison between successive prefixes is useful evidence of structure and is optional for that target.

The recursion has a primitive recursive size bound **conditional on successful steps**. If the input has $n$ labels, it has at most $n$ ordinary levels, so there are at most $n$ doublings and at most $n$ records per stage, one for each possible exponent label. At a split $s$, a stage with $m$ old labels has at most $(s+n+4)m$ labels after doubling, even counting the upper copy, every lower copy, the $X$ family and every new family separately. Hence $4(2^n+n+4)^n$ bounds the next table size. Iterating this numerical bound is primitive recursive. If the same mark rule continues, the width itself attains the known tower bound at each step.

There are two distinct questions here. A proof that these iterates succeed would settle the width problem. A proof formalizable in weak arithmetic would also address the proposed logical strength of P. A numerical bound alone does not supply such a formalization.
