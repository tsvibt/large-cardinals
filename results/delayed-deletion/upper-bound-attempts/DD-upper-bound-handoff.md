> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-upper-bound-handoff.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 9 links remapped; passages giving a work assignment restated as an open problem; the link to the program criteria now points to the public criteria page. Not peer reviewed.

# A weaker upper bound for delayed deletion

**Research note · 25 December 2026 · The converse remains open**

## 1. The open problem

The open problem is an upper bound for DD strictly below LT. Is DD, at all pass counts at once, provable in some theory weaker than the Laver period principle? The natural candidates assume hugeness of one finite order that does not grow with the pass count. Which order is not settled. One route needs a system of maps on ordinals in which each map may appear on the left or on the right of a challenge, plus a reason that a finite set of positions suffices. Sections 3–6 give obstructions that any such construction must survive.

**The question is about what suffices to prove DD.** Most of the earlier work tried to recover Laver tables from DD. Here we want to exploit the freedom to choose incompatible answers whenever that helps us build a complete board.

### The exact statement to prove

A width-$s$ mask keeps selected items of $0,\ldots,s-1$ in order. Close up the list between passes. Write $a(i)$ for the $i$th retained position, starting at zero. Missing entries, including $a(s)$, equal the end marker $s$. Let $d(a)$ be the first position moved, or $s$ for the identity. Write $ab=a\circ b$. Filtering by $A$ then $B$ retains position $a(b(i))$ at output rank $i$.

**DD.** For each $k\in\mathbb N$, find a finite width $s>0$, a family $B$ of masks of that width, and $h\in B$ satisfying

$$
d(h)=0,\qquad h^k(0)<s,\qquad
\forall a,b\in B\ \exists c\in B\quad ca=ab,\quad d(c)=a(d(b)).
$$

Thus $c$ starts deleting at the first item kept by $a$ and lost to $b$. If no such item exists, $c$ is the identity. Every answer must itself face every challenge in either role. Nothing requires an associative or left-distributive rule for choosing answers.

### What to try first

1. **Fix the strength budget** in §2 before starting. The target order must be independent of $k$.
2. **Test the proposed positions** against the two successive transports in §3. A normal measure on its full ordinal interval fails this test. Choosing arbitrary sparse positions has the opposite problem in §4.
3. **Prove closure and finiteness separately.** Sections 5–6 isolate an obstruction to finite extraction. Sections 7–8 give a first experiment, alternatives and links to the underlying notes.

The new arguments in §§3–4 and the refinement in §6 are working deductions made for this note. They have not been checked independently. No weaker upper bound has been obtained.

## 2. What would count as strictness?

LT says that the periods of row 1 in the classical Laver tables are unbounded. We already have $\mathrm{PA}\vdash\mathrm{LT}\Rightarrow\mathrm{DD}$ by the classical action on period-doubling positions. Strictness here means that PA cannot prove the reverse implication, conditional on a stated consistency assumption.

### A concrete target with a known comparison

Use Hu’s [§2.1, §14 and Theorem 18.1](https://hexagonmath.org/pdf/2612.03816v1). Write $E(r)$ for an elementary set map $e:V_\lambda\to V_\mu$ between limit ranks $\omega<\lambda<\mu$ with critical point $u_0$ and $u_0,\ldots,u_r<\lambda$, where $u_{i+1}=e(u_i)$. For a fixed standard integer $r$ set

$$
S_r=\mathrm{ZFC}+E(r),\qquad T=\mathrm{ZFC}+\{E(n):n\in\mathbb N\}.
$$

In Hu’s conventions, $E(n)$ implies $n$-hugeness for $n\ge1$, and $(n+2)$-hugeness implies $E(n)$. The preprint gives over PA the equivalence of LT with uniform arithmetic $\Sigma^0_1$ reflection for $T$. In particular PA proves $\mathrm{LT}\Rightarrow\mathrm{Con}(T)$.

**First success criterion.** Prove $S_r\vdash\mathrm{DD}$ for some fixed $r$. Even $T\vdash\mathrm{DD}$ suffices. A finite proof uses only finitely many orders, which can all be obtained by truncation from the largest. If PA also proved $\mathrm{DD}\Rightarrow\mathrm{LT}$, then $T$ would prove its own consistency by the ordinary interpretation of arithmetic. Assuming $T$ consistent, Gödel’s second incompleteness theorem rules this out.

### A second way to spend the same budget

A uniform procedure verified in PA that constructs an $S_r$-proof of each existential instance $\mathrm{DD}(k)$ also suffices. This asks for proof codes, so one need not exhibit the large finite witnesses in PA. To see why, $T$ can prove arithmetic soundness for $S_r$ using $E(r+2)$.

Indeed take the further image $u_{r+3}=e(u_{r+2})$. By [Hu’s Lemma 4.1](https://hexagonmath.org/pdf/2612.03816v1#page=8), $V_{u_{r+3}}$ satisfies ZF, and choice holds there in ZFC. It contains $e$ restricted to $V_{u_{r+1}}$, with target $V_{u_{r+2}}$. This witnesses $E(r)$ inside that rank. Its natural numbers are the ambient ones, so satisfaction checks of proofs yield the required reflection. Apply this inside $T$ to the uniform proof codes.

**Quantifier trap.** Having an $E(k+1)$ argument separately for each $k$ spends increasing strength. Collecting all those instances by reflection for $T$ takes us back to LT. Replacing the scheme by one internal universal assertion also changes the theory.

## 3. A test the full ultrapower cannot pass

A natural attempt starts with a measure and uses its ultrapower embedding on ordinals as $h$. The equation $j(b)j=jb$ on appropriate arguments makes the first copy look easy. There is a problem even before extracting a finite board.

### A necessary gap in the orbit

Allow positions in a well-order with an end marker. An action is increasing strictly until it reaches the marker, then constant. For the moment let the starter’s first move be $\alpha_0$ and set $\alpha_i=h^i(\alpha_0)$. Suppose $\alpha_3$ is visible. Write $x\triangleright y$ for any answer to $x,y$. Choose

$$
a=h\triangleright h,\qquad c=a\triangleright h.
$$

Then $ah=h^2$, $d(a)=\alpha_1$, and $ca=ah=h^2$. Thus $a$ fixes every $x<\alpha_1$, while $a(\alpha_1)=\alpha_2$. Evaluating the last equation below and at $\alpha_1$ gives

$$
c(x)=h^2(x)\ (x<\alpha_1),\qquad c(\alpha_2)=\alpha_3.
$$

Consequently $z=c(\alpha_1)$ is a single position with

$$
h^2(x)<z<\alpha_3\quad\text{for every }x<\alpha_1.
$$

In particular $\alpha_2<z$. If the values on the left are cofinal in $\alpha_3$, no possible choice of either answer works. This calculation uses the DD laws alone.

### Application to a normal measure

Let $j:V\to M$ be the ultrapower by a normal measure on $\kappa$, and take $\alpha_i=j^i(\kappa)$. On the entire interval starting at $\kappa$, use the ordinal action of $j$ clipped strictly above $\alpha_3$. In $V$, $\operatorname{cf}(\alpha_1)>\kappa$. Otherwise a cofinal sequence of length at most $\kappa$ belongs to $M$ by closure, contradicting regularity of $j(\kappa)$ in $M$.

The ultrapower is continuous at any limit $\lambda$ of cofinality greater than $\kappa$. Every ordinal below $j(\lambda)$ is represented by a function $\kappa\to\lambda$ with bounded range. Therefore $j$ is continuous at $\alpha_1$, and $\alpha_2$ has the same cofinality as $\alpha_1$ because the image is strictly increasing and cofinal. So $j$ is continuous at $\alpha_2$ too. Hence $j^2$ below $\alpha_1$ is cofinal in $\alpha_3$, a contradiction. See [Theorem 18, parts 6 and 8](https://logic.fudan.edu.cn/doc/Event/2022/prereq_summer_set.pdf#page=4) for the ultrapower facts.

**Scope.** This rules out that particular full interval and starter, even with arbitrary answers. It leaves open a proof of DD from measurability, a different starter, or a carefully chosen subset of the ordinals.

## 4. How much thinning buys

A sparse set of positions can avoid the cofinality problem. But merely realizing a desired finite starter by thinning an ultrapower is cheap. The real test is whether the source supplies the other actions on the **same** set of positions.

### Every finite starter can be placed inside the ordinal action

Let $h$ be any width-$s$ mask moving 0, with $r<s$ visible outputs. Fix a normal ultrapower $j$ as in §3. We can choose $\kappa=x_0<x_1<\cdots<x_{s-1}<\Gamma$ such that

$$
j(x_i)=x_{h(i)}\quad(i<r),\qquad j(x_i)\ge\Gamma\quad(r\le i<s).
$$

This uses no board. Here is a construction. Call a gap from $\xi$ to $\eta$ large at exponent $p$ if $\xi+\omega^p\le\eta$. For $p>0$ such a gap admits any finite number of subdivisions into gaps large at exponent $p-1$, since $\omega^{p-1}m<\omega^p$ for finite $m$. Applying $j$ preserves each such inequality because it fixes these small powers and respects ordinal addition.

Append a formal last output $h(r)=s$ and construct $x_s=\Gamma$ as well. For $i=0,\ldots,r$ in order, set $x_{h(i)}=j(x_i)$ and fill any intervening positions. The next input is always available, since $h(i-1)\ge i$ for $i>0$. The first gap, from $\kappa$ to $j(\kappa)$, is large at exponent $s+1$. Each later gap between consecutive forced endpoints is the image of an already filled input gap. Spend at most one exponent per stage. There are at most $s$ stages. All positions can therefore be chosen strictly increasing, and monotonicity gives saturation from $r$ on.

Thus an arbitrary thinning that simply encodes a previously chosen mask supplies no explanation of completeness. A productive construction must derive the set of positions and the answers together from some extra closure or reflection property.

### Test a proposed thinning before building all the answers

The gap test has a useful family of variants. One may close a board under composition. Transport by a product in two steps and transport a product on the right by multiplying answers, using $d(fg)=\min(d(f),d(g))$. For integers $i,t\ge1$ with $\alpha_{2i+t}$ visible, set

$$
A=h^i\triangleright h^t,\qquad W=A\triangleright h^i.
$$

Then $WA=Ah^i=h^{i+t}$, $d(A)=\alpha_i$ and $A(\alpha_i)=\alpha_{i+t}$. As in §3, $W(\alpha_i)$ must strictly dominate every $h^{i+t}(x)$ for $x<\alpha_i$ while staying below $\alpha_{2i+t}$. Check these inequalities on the proposed order, including any fresh positions introduced by answers.

## 5. Extracting a finite board

### Keep the labels until after restriction

For a fixed $k$, seek a set of labeled ordinal actions satisfying the DD equations with some answer for every ordered pair. Clip at $\Gamma=h^{k+1}(\alpha_0)$, keeping the first $k$ iterates visible. Clipping replaces values at least $\Gamma$ by $\Gamma$. The equations survive since the actions never decrease an argument. Generate from $h$ using chosen answers, retaining labels even when distinct labels act identically.

Let $C$ consist of the first moves below $\Gamma$ of the generated labels. Every generated $a$ sends $C$ into $C\cup\{\Gamma\}$ because $a(d(b))=d(a\triangleright b)$. This also puts the starter orbit through $\alpha_k$ in $C$. Its least point is $\alpha_0$ since generating answers cannot lower the minimum first move.

**If $C$ is finite, we are done.** Renumber $C$ in order, send $\Gamma$ to the new end marker, and retain the distinct actions on those positions. There are at most $2^{|C|}$ masks. Each pair has an answer by choosing representatives. No compatibility among different choices is needed.

### What infinity would force

Otherwise take the first $\omega$ points of $C$, renumber them by natural numbers and clip everything higher to $\omega$. All products are taken on labels before projection. Equality hereafter means equality of projected actions. The projected starter saturates within $k+1$ steps, so it has only finitely many visible outputs. This projection can lose required passes. Its purpose is to derive a contradiction.

The returns argument in the earlier notes works as follows. Take $m>0$ above the visible outputs of $h$. There is a nonidentity term keeping some $y\ge m$, since one with first move $m+1$ fixes $m$. Choose a shortest such term $c=a\triangleright b$. Neither operand projects to the identity, and both have all visible outputs below $m$.

Choose $j$ with $c(j)=y$ and a label $v$ with $d(v)=j$. Set $u=c\triangleright v$ and $e=u\triangleright a$. Then $d(u)=y$. Since $d(c)=a(d(b))<m$, we have $j<y$. Also $d(a)\le m$ since $a$ cannot fix $m$. If $d(a)=y$, then $a(j)=j$, giving $y=c(j)=a(b(j))$, impossible. Thus $d(a)<y$. Below $y$, the equation $eu=ua$ gives $e(x)=a(x)$. Since $a(y-1)$ has saturated, the equality holds everywhere.

This gives arbitrarily high three-step returns to the same projected action. Bounding these returns at this particular cut would suffice. Decreasing a rank on labels alone misses the equality $e=a$ after projection. A ban at every finite cut fails even on ordinary finite boards.

## 6. A more local obstruction to target

Instead of bounding the ranks of all terms, ask which **one pair** forces the first escape above a chosen bound. The following refinement uses finite sets of permissible answers. It is conditional on having constructed the ordinal system in §5.

### Prune first

Give each ordered pair a finite nonempty set of legal answer labels. Choose an inclusion-minimal subfamily $M$ containing $h$ in which every pair retains at least one permitted answer. Such an $M$ exists by Zorn’s lemma. A descending chain of viable families has viable intersection because the possible answers to a surviving pair are nested nonempty subsets of a fixed finite set.

Any selection of remaining answers inside $M$ generates all of $M$ from $h$, by minimality. Form $C$ from $M$ itself. If it is infinite, project as in §5. For $m>0$ above all visible outputs of the starter, keep just those labels in $M$ whose projection is the identity or has every visible output below $m$. Call that family $G_m$.

**Forced pair.** The family $G_m$ contains $h$ and omits a label with first move $m+1$. By minimality some $a,b\in G_m$ have no permitted answer in $G_m$. Both are nonidentity after projection. An identity on the left would give the right operand’s action, and an identity on the right would force the identity. Every remaining answer in $M$ therefore keeps a visible $y\ge m$.

### Locate the first dangerous gap

Use the projected masks. Put $r=|a|$, $q=|ab|$ and $p=a(d(b))$, where bars count visible outputs. For this pair, $r$ is finite, $p$ is visible and $q<r$. Indeed $d(b)<r$, so $b$ moves $r-1$ past the visible inputs of $a$. Each answer $c$ satisfies $c(a(q))=\omega$. Its fixed prefix and every forced visible entry have value below $m$. Any output at least $m$ but below $\omega$ must therefore occur at an index in

$$
[L,a(q)),\qquad
L=\max\{p,a(q-1)+1\}\ \text{if }q>0,\qquad L=p\ \text{if }q=0.
$$

**Sufficient target.** From the proposed source, rule out a forced pair for even one such $m$ in a minimal family. It suffices to find, for each pair in $G_m$, a permitted answer still in $M$ that keeps this gap below $m$ or saturates there. Then $G_m$ would be viable, a contradiction.

The quantifier “still in $M$” matters. A new solution of the projected equations need not lift to the original order. A full answer eliminated by pruning is also unavailable. Finite menus obtained by picking one arbitrary answer per pair give no useful freedom by themselves.

## 7. A first experiment

### Try a fixed two-huge measure

As a starting hypothesis, take $H(2)$ in [Hu’s Definition 14.1](https://hexagonmath.org/pdf/2612.03816v1#page=39). It supplies a normal fine $\kappa_0$-complete measure on subsets of $\kappa_2$ concentrating on sets $X$ with

$$
\operatorname{otp}(X\cap\kappa_1)=\kappa_0,\qquad
\operatorname{otp}(X)=\kappa_1.
$$

This is a proposed experiment. We have no evidence that order two is sufficient. It gives two simultaneous changes of scale, which is a reason to try it before introducing a longer list. A proof from any one fixed order would serve the main purpose.

1. **Find a source of positions.** Try ordered sets selected by the measure, with closure under the maps and partial inverses already in use. For a fixed ground-model function on the index ordinal, fineness and normality give closure on a measure-one set. Record which functions are actually available at the time of selection. An enumeration depending on the newly chosen set is a different matter.
2. **Test reuse before taking a limit.** Specify a starter and its self-answer $a$. Derive an answer for $(a,h)$ with the same positions. Check §3 and the larger family in §4. If the first new output is missing, identify which closure or choice of positions removed it. If this succeeds, specify the induction that treats arbitrary new left and right operands.
3. **Explain the source of arbitrary length.** The two displayed order types do not give $k$ shifts. Seek an iteration or reflection argument reusing the fixed-order hypothesis. Keep track of the model containing each map, the common domain on which composition is claimed, and whether later images remain visible.
4. **Explain why the construction stops.** If it produces an infinite ordinal system, try §§5–6. If it produces finite approximations, use the estimate in §8. Record the first unproved lemma if neither route works.

### A five-position test for any proposed trimming rule

At width 5 take $h=(1,2,4)$. The first two answers are forced even among all masks. They are $a=h\triangleright h=(0,2,4)$ and $c=a\triangleright h=(2,3,4)$. Indeed $c(0)=2$ and $c(2)=4$ force $c(1)=3$.

Clip at 4. Now $a=(0,2)$ and $h=(1,2)$. At $m=3$ the gap in §6 is $[1,2)$. The answer $(2)$ solves the clipped equations and stays below 3. It cannot come from any original answer. The output 3 was needed to reach the later forced value 4. Any argument that trims at an internal cut must explain how it handles this phenomenon.

## 8. Alternatives, blind alleys and sources

### The finite alternative

Let $D(k,t)$ ask for nested finite families $F_0=\{h\}\subseteq\cdots\subseteq F_t$ at one width. Require $k$ visible passes and an answer in $F_{i+1}$ for every pair in $F_i$, for $i<t$. The comparison note gives such towers for arbitrary $k,t$ in ZFC via increasing rational maps and a finite restriction. Width may grow with $t$.

There is a sharper sufficient condition than bounding the whole width. Clip strictly above the last required orbit value. Count only the distinct visible first moves in $F_t$, say $q$. The comparison note, §5, proves that $t\ge 2^{q+1}-2$ suffices. During a stretch with the same first moves, the earlier families act on those positions. Their restricted masks form a nested sequence with at most $2^q$ possible masks. Repetition gives a complete board. The precise count sums over the possible sizes of the first-move set.

**A real alternative goal** is one sufficiently deep tower per $k$ with controlled $q$. Having arbitrarily many rounds with no relation between $t$ and $q$ is already available. Likewise, maximizing a board one position at a time can introduce challenges that spoil later extensions.

### What to leave behind

**Classical labels.** Retaining every mask and enlarging a particular board to support Laver labels fails already at width 12. This gives no theory proving DD. A coherent successor on a monoid of names with unbounded survival, on the other hand, recovers LT by the project’s recognition argument. Building one would lead back to the original strength.

**Inference from the lower bound.** The proposed DD lower bound concerns arithmetic soundness for ZFC with separate stationary partition axioms at each finite arity. It needs independent review. Even a verified lower bound there would not give a weaker upper bound. The earlier 65/35 judgment was a guess.

**Changing the question.** Keep the two mask equations and survival test fixed. An elaborate model construction is legitimate inside a proof. Requiring the finite witness itself to encode a universe would change the program.

### Related notes

[Previous overview](../laver-reversal-attempts/DD-research-handoff.md) · [Program criteria](../../../method/criteria.md#where-the-strength-comes-from) · [Origin in simultaneous filtering](../../laver/simultaneous-filtering/filtering-and-flipping.md)

[Returns and one-position extension](dd-returns.md) · [Return checker](check-dd-returns.py) · [Rational maps and the tower bound](../laver-reversal-attempts/dd-versus-laver-tables.md) · [Trimming and its limitations](../laver-reversal-attempts/dd-trimming.md)

[Proposed lower bound](../lower-bound/delayed-deletion-large-cardinal-bound.md) · [Successor criterion](../laver-reversal-attempts/dd-successor.md) · [Hu, full preprint](https://hexagonmath.org/pdf/2612.03816v1)

**What would settle the problem.** A full answer consists of one theory, its precise comparison with LT, and a proof giving complete finite boards for arbitrary $k$. For a construction that fails, the useful record is the first obligation it does not meet and how far the obstruction reaches.
