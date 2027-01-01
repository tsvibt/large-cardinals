> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-8/endpoints.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6), as part of the proof of P in [the construction](README.md), assuming the earlier notes named in its header, which are drafts. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-p-elementary-construction-summary.md](../../../../reviews/2026-12-31-claude-p-elementary-construction-summary.md).

# What survives moving an endpoint

[Main result](README.md) · [Lifting argument](lift.md) · [Core and tags][core]

A jump that sends a level $t$ to the last level can identify different inputs. The key fact is that every other row sending $t$ to the last level identifies at least those same inputs. This allows us to use the image of that jump as the whole algebra through $t$, even inside a much larger construction.

## 1. The induction claim

Write $N$ for the last ordinary level of a completed table and $\infty$ for the level of $e$. Write $K_i$ for the designated cuts and $U_i=L_{K_i}$. A single jump at $t$ to $b$ has level $t$, sends $t$ to $b$, and kills every higher level. Every proper row in these tables kills the last level and fixes levels strictly below its own. We prove the following for every stage of the lift.

1. There is exactly one cut at each level, meaning a row that kills its own level. Single jumps exist for every $t<b\le N$. For $b=N$ there is a unique such row $z_t$. Put $P_t=L_{z_t}$ and $P_N=1$ (the identity map).
2. For $0\le i\le N$, the image $B_i$ of $P_i$ is
   $$
   \{e,K_N\}\ \cup\ \{x:d(x)<i,\ U_Nx=U_ix\}.
   \tag{A}
   $$
   Moreover, any $x$ in this image with $d(x)<i$ kills level $i$.
3. If $x(t)=N$, then $L_x$ factors through $P_t$. That is,
   $$
   P_t y=P_t y'\quad\Longrightarrow\quad x*y=x*y'.
   \tag{B}
   $$

Property (B) concerns equality of labels. Merely knowing where $x$ moves ordinary levels would be insufficient.

The base is the four-element table with $N=1$, where the assertions are immediate. Work by induction over the doubling stages. For a new stage $D$ with $N=2s$ let $C$ be the preceding stage with endpoint $s$. Use the [doubling notation][double] and the [rules for the new families][core]. In particular $u=K_s$ and $\ell=z_0$ in $C$, $J$ is the upper copy, $I_c$ is the lower copy tagged by a cut $c$ of $C$ (possibly $e$), and $\rho:D\to C$ is the projection. We indicate the ambient table by superscripts as needed.

For clarity, this proof uses the following features of the lift. Each group of new labels has one virtual index $q$, possibly with several genuine indices $f$ mapping to $q$. An untagged row is $R_f=Y_{f,e}$. A proper tag forgets the difference between those indices, and
$$
Y_{q,u}=R_q,\qquad Y_{q,\ell}=I_u(b_q),\qquad Y_{q,K_0}=I_e(b_q).
$$
There are no other identifications beyond the doubled core's own. A new untagged row has first image at most $s$, acts through projection to a source stage of endpoint $2^t\le s$, and sends that endpoint to $2s$ or infinity. Before composing with the upper tag its action on that source is the homomorphism $H_f$ of [the lift](lift.md). These features are established when forming the stage, before applying the present lemma to it.

## 2. Cuts, single jumps and their images

Upper rows inherit the assertions about cuts and jumps from $C$. For a lower $I_c(a)$ the last old output $s$ changes to $d(J(c))$, with every smaller output unchanged. A cut arises from a cut or from killing the first output $s$ by the tag $e$. In the latter case $a$ is a jump to $s$ and $I_e(a)=I_e(u*a)$ is the corresponding cut by induction. A single jump from below $s$ to $2s$ therefore has the form $I_u(z_k^C)$. To realize any earlier output use inclusion for outputs at most $s$, and $I_{K_{b-s}}(z_k^C)$ for $s<b<2s$. An $X_p$ can be a cut or jump to $2s$ only for $p=K_0$ or $\ell$, already identified. A new $Y_{f,p}$ has untagged first image positive and at most $s$. An upper tag can make it infinity or $2s$ only if that image is $s$ and $p=K_0$ or $\ell$, again core cases. This proves the first assertion of §1.

For $k<N$, the levels of $P_k$ are the identity below $k$, then $N$, then infinity. We have
$$
U_N P_k=U_k,
$$
since $K_N*z_k=K_k$ by cut uniqueness, and $K_k*K_N=e$. Here and below $L_b L_c=L_b$ if $b*c=e$. Also $U_kP_k=U_k$. Thus every image label satisfies (A).

The extra assertion that each image label of level below $i$ kills input $i$ follows by the structure of the jumps. For $i\le s$ one has
$$
P_i^D=I_u P_i^C \rho. \tag{1}
$$
For $i<s$ use the lower rule and $z_i^D=I_u(z_i^C)$. For $i=s$ use $J(\ell)*w=I_u(\rho w)$, including the new labels. Thus the assertion follows from $C$. For $i=s+v$ with $0<v<s$, lower labels kill $i$ since they act through $\rho$. On upper labels $P_i^D$ acts by $P_v^C$ on the index, so again use induction. The case $i=N$ is automatic.

### A calculation on the upper tags

In $C$ take $0<v<s$ and put $z=z_v^C$. The following holds for $p\in C$.
$$
z\circ p =
\begin{cases}
z*p & d(p)<v,\\
K_v & d(p)=v,\\
z   & d(p)>v .
\end{cases}
\tag{2}
$$
For the first case use $(z*p)*z=e$ by the extra assertion just proved at earlier stages. The second uses $z*p=u$ and $u*z=K_v$. The third uses $z*p=e$. The three ranges are disjoint, since the first has level below $v$ and the other two are distinct labels. In particular $z\circ p$ determines $z*p$. Replacing $z$ by a cut $K_v$ gives $K_v*p$ when $d(p)<v$, and $K_v$ otherwise. This cut calculation holds also for $v=s$.

## 3. Proof of the reverse inclusion in (A)

It suffices to treat $d(x)<i<N$ with $U_Nx=U_ix$. The identity and final cut are always in the image. We give the details for each type.

**When $i\le s$.** Both $U_s$ and the earlier cuts send lower labels into the clipped lower copy $I_e(C)$, by the projection formulas. For $I_c(a)$ with $d(a)<i$, the final cut changes the tag to $u*c$. Equality forces $x$ to lie in $I_u(C)$, since only $c=e,u$ are killed by $u$, and a tag on an already clipped label is immaterial. Write $x=I_u(a)$, allowing $a$ already clipped. Equality is now
$$
I_e(a)=I_e(K_i*a)
$$
with $K_i$ in $C$, hence $u*a=K_i*a$ by projecting. By induction $a$ is in the image of $P_i^C$, so use (1). For $X_p$ the tag after the last cut is $u\circ p$. This can yield $K_0$ or $\ell$ only from the two already identified tags. Indeed a proper tag below $s$ goes to $u*p$, and when its level is 0 only $K_0$ and $\ell$ can give $K_0$. The tags $u,e$ both give $u$. The same calculation shows that a noncore $Y$ remains noncore under the final cut. Thus neither type supplies more cases.

**When $i=s+v$ with $0<v<s$.** Here $P_i^D$ acts by $J(z)$ on the left. Upper labels reduce to the result for $C$. For $I_c(a)$ the two cuts change $c$ to $u*c$ and $K_v*c$. If $u*a=a$, the tag is immaterial. Otherwise equality forces $c=K_b$ with $b<v$, or $c=u,e$. All are in the image on tags since $z(b)=b$ for $b<v$, $z(v)=s$, and $z(\infty)=\infty$.

For $X_p$ equality requires $u\circ p=K_v\circ p$. The same is true for a noncore $Y$ in its virtual family, counting the untagged genuine case with $p=e$. Indeed the two new tags are proper and the map from proper tags in a given virtual family to labels is injective except possibly between the two exceptional core tags. For the latter, $I_u(b_q)$ and $I_e(b_q)$ are distinct whenever $u*b_q\ne b_q$. If they coincide, the cut tags in the comparison still cannot produce $\ell$, since an output of a proper cut on a lower tag never has first image $s$. Thus the argument needs only injectivity on proper tags other than $\ell$.

By the cut calculation there are just two possibilities.

* If $d(p)<v$, then $u*p=K_v*p$. By induction $p=z*w$ with $d(w)<v$, hence $p=z\circ w$ by (2).
* Otherwise equality of levels forces $d(p)=v$, and $u*p=K_v$. The row $p$ is either $K_v$ or $z$, as its first move is invisible or reaches $s$. These are $z\circ K_v$ and $z\circ e$.

Thus the tag is obtained by acting by $J(z)$ in the same family. If the family is genuine its untagged label cannot satisfy the equality, since the tag $e$ gives different levels $s$ and $v$ after the two cuts. This finishes (A).

## 4. Factoring an upper row

The identity at $t=N$ is immediate. Suppose $x=J(a)$ has $x(s+v)=2s$. Here $a(v)=s$ and $v<s$. For $v=0$ we have $x=J(\ell)$ by uniqueness, exactly the defining jump at $s$. For $0<v<s$ we must read $J(a)*w$ from $J(z)*w$, where $z=z_v^C$.

On upper inputs this is (B) in $C$. On lower copies it says that $I_{z*c}(b)$ determines $I_{a*c}(b)$, again by (B) on the tags. If $z*c=e$ then $a*c=e$ as well since the cut level exceeds $v$. Thus if the output loses the lower index $b$ down to $u*b$, this suffices also for the other action. A tag already lost because $u*b=b$ is irrelevant on both sides. A lower input stays lower.

On an $X$ or $Y$ input with tag $p$ we see the new tag $z\circ p$. By (2) this determines $z*p$, hence $a*p$ by (B) in $C$, and therefore $a\circ p=(a*p)\circ a$. Both actions send a $Y$ index to its virtual index. The only ambiguity left is when the visible answer is identified with a lower copy. The tag $z\circ p$ cannot equal $u$ or $e$ since its level is at most $v$. The two other exceptional tags obey
$$
 z\circ p=K_0\ \Longrightarrow\ a\circ p=K_0,\qquad
 z\circ p=\ell\ \Longrightarrow\ a\circ p=\ell .
$$
For the first implication use the representative $p=K_0$ and determinacy of $a\circ p$ just proved. For the second use a representative $p$ jumping from 0 to $v$. Then $z\circ p$ and $a\circ p$ are both single jumps from 0 to $s$, by composing their level actions. On $Y$ the corresponding lower copies are $I_e(b_q)$ and $I_u(b_q)$, and on $X$ they are $I_e(\ell)$ and $I_u(\ell)$. In each case the two actions give the same lower copy. They also agree on any lower input whose $J(z)$ output is such a copy. In fact $z*c=u$ for a cut tag only when $c=K_v$, in which case $a*c=u$ too. For $z*c=e$ we already observed that $a*c=e$. A lower copy fixed under all changes of tag cannot create an ambiguity. This covers any coincidence among the identified outputs. Thus (B) holds for upper rows.

## 5. Factoring all lower rows

A lower row with a final output has its last visible input $k\le s$ since it acts through $\rho$. At $k=s$, (1) suffices, because $I_u$ is injective. At $k<s$ an $I_c(b)$ reaching $2s$ must have $c=u$ and $b(k)=s$. For $X_p$ we must have $p(k)=s$. Use (B) in $C$ and then (1) in both cases.

Consider $Y_{f,p}$ and write $A_t$ for its source stage of endpoint $2^t$. If $k=2^t$, (1) iterated down to this stage shows that $P_k^D$ is its projection followed by injective endpoint stretches. Thus $P_k^D$ determines the whole input read by this row.

Suppose $k<2^t$ and put $2^t=2r$. Before the upper tag, the level map through input $2r-1$ consists of the two copies of $h$ at offsets 0 and $2^j\le s$, where $h$ takes the lower source endpoint $r$ to $2^j$. These outputs are strictly below $2^{j+1}$. To reach $2s$ after applying an upper tag we need $2^j=s$, and
$$
 k=r+v,\quad 0\le v<r,\qquad h(v)=b<s,\qquad p(b)=s.
$$
Here $h(v)$ denotes the action on levels. When $v=0$ we have $p=\ell$, already a lower copy. Otherwise $0<b<s$. Use §4 to factor the upper row through $P_{s+b}^D$. By (1) the input $P_k^D$ determines $P_k^{A_t}\pi_t$, where $\pi_t:D\to A_t$ is the projection. It remains to prove that
$$
 P_{s+b}^D H_f\quad\text{factors through}\quad P_{r+v}^{A_t}. \tag{3}
$$

### The endpoint that gets clipped

Let $w=z_v$ in $A_{t-1}$ and $z=z_b$ in $C$. The lower map $h$ takes $w$ to $z$ because it preserves the last point and both jumps are unique. Write $Q=J(z)$ in $D$ and $W=J(w)$ in $A_t$. If $H_f$ preserves the endpoint then $H_f(W)=Q$, so (3) follows by the homomorphism law. When $H_f$ clips that endpoint, use the following direct calculation.

On the source core the map is $\Delta h$ followed by the last cut. Since $Q$ is proper it ignores this last cut. We recover the required answer on core inputs by applying $\Delta h$ to the result of $W$. On extra inputs write $y_g=H_f(R_g)$ and use the upper action. For every source tag $a$,
$$
 Q*H_f(Y_{g,a})
   = J\bigl(z\circ h(a)\bigr)*y_g
   = J\bigl(h(w\circ a)\bigr)*y_{q(g)} .
$$
Indeed $Q$ ignores the clip on the multiplier as well. Explicitly $z\circ(u*h(a))=z\circ h(a)$, since $u*h(a)$ is the clipped upper index, and for $h(a)$ proper it equals $u\circ h(a)$ unless $h(a)=u$. For $h(a)=u$ or $e$ the equality follows from $z\circ u=z$. Also $y_{q(g)}=y_g$ since the source last cut maps to the identity. The formula now reads only $W*Y_{g,a}=Y_{q(g),w\circ a}$.

For consistency at a core identification, $w\circ a$ cannot be the top cut or identity by its level. If it is the bottom jump, the answer is $I_u(\rho y_{q(g)})$. If it is the bottom cut, the answer is $I_e(\rho y_{q(g)})$. By the prefix law $\rho y_{q(g)}=h(b_{q(g)})$, so these are exactly $\Delta h$ on the corresponding core values. This proves (3), finishing (B) and the structural induction.

[double]: ../2026-12-26-huge-elementary-5/README.md
[core]: ../2026-12-26-huge-elementary-7/generators.md
