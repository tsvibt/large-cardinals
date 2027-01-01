> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-prefixes.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Shortening DD answers and the first limit of first moves

26 December 2026

**Finite extraction theorem.** Let $C_0$ be the visible first moves of a countable ranked family answering every pair on each prescribed finite list, as specified in §1. If for every proper label $F$
$$
       \operatorname{otp}\{x\in C_0:\delta F\le x,\ F(x)<s\}\le\omega,
$$
then the requested finite instance of DD holds. This is a per-label bound, with no restriction on the total order type of $C_0$. It allows an infinite sequence of moved inputs with visible outputs for each label. No inverse tests are needed for this theorem.

The paired variation considered in [the overlap note, §7](DD-overlap.md) can be bypassed in the case for which it was derived. In a minimal failure of the improved extraction, some mask starting before the first limit of retained first moves must still have a visible value **at** that limit. An infinite list terminating there no longer suffices. The change is to let a generator keep just a prefix, including when retaining witnesses during thinning.

Write $d$ for the requested last point of the starter orbit and renumber the retained first moves from zero. In a minimal failure, if every mask starting below $\omega$ that is visible at $\omega$ sends it to $d$, a more specific obstruction is necessary. There is one fixed such left operand $A$. Its failing right operands must have a varying pair of low outputs, or an unbounded low output followed by **exactly** $\omega$. Their first move is strictly before the varying input and the value at their first move is bounded. An inverse equation from the 2-huge selection forces two masks to agree backwards along a finite chain of preimages. The chain can include points discarded when thinning.

These are ZFC reductions using the previous ranked-family input. I have not proved $H(2)\Rightarrow\mathrm{DD}$.

## 1. Problem and the inverse information

A mask on $[0,s]$ is a strictly increasing list of visible positions below $s$, padded by the marker $s$ forever. A cut $P_v$ fixes inputs below $v$ and saturates at $v$. Write $\delta A$ for the first move, default $s$, and $AB=A\circ B$. An answer $D$ to $A,B$ satisfies
$$
             \delta D=A(\delta B),\qquad D(A(x))=A(B(x)).          \tag{1}
$$
DD asks, for every natural $k$, for a finite family on a finite order answering every ordered pair at every input, with $h(0)>0$ and $h^k(0)<s$. On two visible points all four masks $(),(0),(1),(0,1)$ work for $k=1$. The left operand $(1)$ returns $(0)$ against $()$ and itself, and identity otherwise. A left cut returns the right operand clipped at the cut if its first move is earlier, and identity otherwise.

Use [the selection argument, §§1 and 5](DD-selection.md). The input under 2-hugeness is a countable collection of labelled masks on an ambient ordinal order, with identity and a starter $h$. All masks fix positions below $o=\delta h$, $d=h^k(o)$ is visible and the last ambient visible point, and each proper mask crosses, meaning that some finite iterate sends its first move to the marker. In particular it moves strictly at all visible positions at or above its first move. Every pair with proper left label has an answer of strictly lower ordinal rank on any given finite list of first moves.

We can obtain the following **diagonal test** at every tested $x$ simultaneously with (1).
$$
  D(x)=A(x)<s\quad\Longrightarrow\quad
             (\exists i)\ A(i)=B(i)=x.                           \tag{2}
$$
The witness $i$ is ambient. It need not be a retained first move. Indeed, let $F^-(v)$ be the first input where $F$ reaches or exceeds $v$. The selection can require
$$
                  D^-(A(x))=A(B^-(x))
$$
when $A(x)$ is visible, together with the square at $i=B^-(x)$. This uses one of the later replays, since the inputs are eventually named. Strict increase gives $x=A(i)$, and then $A(B(i))=A(x)<s$ gives $B(i)=x$.

We also arrange (2) along the whole chain of strict preimages of $x$ under $A$. Starting at $x$, request the inverse cut at the current point and test its value to see whether it is a strictly smaller preimage. Continue while it is. Strict descent of ordinals ends this process in finitely many steps for any given point. To schedule this in the countable selection, at stage $m$ run the searches to depth at most $m$ for the existing pairs and previously named first moves, including the points found as tests for that replay. Each stage takes only finitely many rounds of extending the partial records. Previously inspected values and inverse cuts are preserved. Thus any prescribed finite list of first moves eventually gets a single answer with all its predecessor tests. There is no assumption that we can make fresh requests after the limit of the run.

One cannot in general claim the inverse equation for the inverses recalculated on a thinned set. For example, take visible positions $0,1,2,3,4$, and $A=B=(0,2,4)$, $D=(0,1,4)$. Here $DA=AB$, $\delta D=2$, and $D^-(A(2))=2=A(B^-(2))$. On the invariant set $\{0,2,4\}$ the left cut at 4 is still 2, but the restricted $B^-(2)$ is 2, giving $A(2)=4$ on the right. The common preimage of 2 was 1. Condition (2) saves precisely this information.

The nearest classical comparisons are [Dougherty and Jech on embedding algebras](https://arxiv.org/abs/math/9209202) and [Jech on closure under inverse cuts](https://doi.org/10.1006/aima.1997.1603). Here there is no assumption of left distributivity or of closure of the retained positions under inverse cuts. The two original requirements in (1) are the entire finite question.

### Direct proof of the finite extraction theorem

The following short proof avoids thinning and uses only forward squares. It also gives a weaker sufficient hypothesis than the bound on every label.

Work on $C_0$ with its marker. Invariance follows from the first-move law. Partition the order into intervals of order type $\omega$ starting at multiples of $\omega$, with a possible shorter final interval. Call these blocks. Two points in increasing order are in the same block just when the interval between them is finite.

It suffices that $o$ and $h^{k-1}(o)$ are in the same block (take $k\ge1$), and that the following local condition holds. For any two proper labels $A,B$ starting in the same block $I$, put $b=\delta B$. Whenever
$$
             b\le x,\qquad x,B(x)\in I,\qquad A(B(x))<s ,
$$
the points $A(b)$ and $A(x)$ are in the same block. Under the theorem's hypothesis these conditions follow immediately. For the local condition, ask for a square at $x$. The answer starts at $A(b)$ and is visible at $A(x)$. If the points were in different blocks, the answer would have at least $\omega+1$ moved inputs with visible outputs. The starter condition follows by applying the hypothesis to $h$ itself.

Here is the construction under just the local condition. Work with prefixes of proper labels that keep their first move and have only finitely many moved inputs with visible outputs, all within the block of their first move. The prefix may fix an infinite initial segment. Keep the starter through the arrow to $d$. This is possible by the starter condition. A prefix can be written $P_v A$ for an output cutoff $v\ge\delta A$.

At a fixed left prefix $L=P_v A$ starting in block $I$, consider all right prefixes $R=P_w B$ of this kind starting in $I$. On $I$ only finitely many inputs have $L(x)$ visible, including any fixed inputs there. Earlier blocks are fixed by both operands. Later inputs are saturated by $L$. Thus there are only finitely many requests, specified by $L(\delta B)$ and the finitely many entries of $LR$ on those inputs. Each entry lies in the fixed finite set of outputs of $L$ on $I$ or is the marker.

For each possible request choose one representative pair. If $L(\delta B)=s$, use identity. Otherwise take an original lower-rank answer $D$ for $A,B$ on the finite inputs just listed. Put
$$
                     D'=P_{\min(v,A(w))}D .
$$
It has the desired first move $A(b)=L(b)$ and answers $L,R$ everywhere. Indeed $LR=P_{\min(v,A(w))}AB$, the same clipping works on $DA$, and the untested parts are fixed or saturated.

At a tested $x\ge b$ where $LR(x)$ is visible, $B(x)$ belongs to $I$ since $L$ saturates above that block. Hence $L(x)=A(x)$ is in the block of $A(b)$ by the local condition. For $x<b$ the answer fixes the relevant earlier arguments. Shorten $D'$ again, just through the greatest required visible answer input at or above its first move. If there is none, take the cut at its first move. Saturations are preserved. The result has only finitely many moved inputs with visible outputs, as required. It works for every right prefix presenting the same request.

Starting at the shortened starter and keeping these children gives a finite tree by finite branching and strict descent of the original left ranks. Between different blocks, if the left prefix starts earlier use identity, since $LR=L$. If the right prefix starts earlier use $LR$ itself, since $RL=R$ and $L(\delta R)=\delta R$. Include identity and close the finitely many generators under products. The generator squares give all word squares as explained in §2.

Finally retain the generator first moves and all their moved visible outputs. This is a finite invariant set containing the starter orbit, since fixed inputs stay put. Products have first moves equal to the minima of those of their factors. Restriction therefore preserves both equations. This proves the theorem. $\square$

The local condition is useful even if some original masks have much longer lists. To defeat this argument when the penultimate starter point is still in the first block, one needs a pair exhibiting the failure of that condition. The rest of the note studies what is unavoidable when we can also discard labels and change the order of the retained first moves.

## 2. What can be kept when shortening

Work with a set of generators from the labelled masks. Write $C$ for their visible first moves. Close the generators downwards under taking
$$
              A' = P_v A,\qquad \delta A\le v\le s              \tag{3}
$$
at proper labels, retaining the original label as a tag and its original rank. This operation preserves the first move even if the result is just the cut at that move. Identity is kept separately. A family consists of countably many different tags, although for convenience it can contain all ambient prefixes of each retained tag. We use only the following obligations for every proper left generator $A$ and every generator $B$.

* If $\delta B<\delta A$ and $AB(\delta A)=s$, no extra label is needed. The product $AB$ itself answers, since $(AB)A=AB$ and its first move is $\delta B=A(\delta B)$.
* Otherwise, on every finite set $X\subset C$ there must be a strictly lower-rank labelled answer satisfying the first-move law and the equations on $X$, with the allowances below.

When $x\in X$ and $A(A(x))<s$, require (2) at $x$ and along its chain of strict ambient preimages under $A$. This suffices for §6 and keeps the relevant tests finite in §5. At the **last** tested $x$ where $AB(x)$ is visible, allow $D(A(x))\le AB(x)$, still a visible value. Every other tested square, including every tested saturation, is exact. Only the points in $X$ count for the last-value permission. The extra preimages carry implication (2) alone. These requirements pass to smaller test sets. At pairs using the product exception the actual product satisfies (2), since $AB(x)=A(x)<s$ implies $B(x)=x$, and $A$ fixes everything that $B$ fixes below its first move in this case.

The first-move law, including at the exceptional pairs, gives invariance $A(C)\subseteq C\cup\{s\}$. Thus there are two orders in the proof. Actions and (2) continue to use the ambient masks. For counting inputs, comparing first moves and applying the squares, we use $C$ with the same marker.

### Prefix lemma

All shorter versions (3) of the generators can be added without creating new first moves or new answer obligations beyond shorter versions of existing answers.

For $A'=P_v A$ and $B'=P_w B$ with the same respective first moves, use identity if $A'(\delta B)=s$. In that case $A'B'=A'$ and for any visible $A'(x)$ one has $x<\delta B$. If $A'(x)=x$ then $i=x$ verifies (2). Identity has the least rank, arranging ranks so every proper rank is positive. The product exception is preserved under shortening.

Otherwise take an old answer $D$ on the given test set. Put
$$
              u=\min(v,A(w)),\qquad D'=P_u D .
$$
One has $A'B'=P_u AB$ and $D'A'=P_u DA$, by monotonicity and extensivity. Also $u\ge A(\delta B)=\delta D$ and the desired new first move equals $\delta D$. If the last allowed discrepancy was $a=D(A(x))<AB(x)=b$ with $a<u\le b$, lower $u$ further to $a$. No previous tested value is lost, since it was strictly below $a$. There are no later tested visible products. This makes the newly required saturation exact. The new cut is still at least $\delta D$ because a strict discrepancy is impossible at $x<\delta B$, and at $x\ge\delta B$ one has $a\ge A(x)\ge\delta D$.

For (2), the old double image of the initial test point was visible if the new one is. The new chain consists of old preimages since clipping creates no new visible graph entries. At any point $z$ of the chain a surviving equality $D'(z)=A'(z)<s$ was an old equality. Its common witness still works since $A(z)<v$ and $A(z)<A(w)$ imply $z<v$ and $z<w$. This proves the lemma. In particular the original exact ranked family generates such a family.

### Why a finite initial segment still suffices

If a family keeps the starter orbit and has just finitely many first moves through $d$, restrict to those positions and clip above $d$. Ask for the whole finite list. Correct a last discrepancy $a<b$ by postcomposing with $J_{a,b}$, which fixes below $a$, sends $a$ to $b$ and saturates thereafter. This also works if clipping has made $b$ the marker. The first move stays unchanged since $a\ge\delta D$. Any such extra mask $J_{p,z}$ with $p<z\le s$ is freely available after closing under products.

Indeed on the left $J_{p,z}$ against a right operand starting before, at or after $p$ uses respectively the product, the cut at $z$ or identity. On the right it gives $J_{F(p),F(z)}$ against $F$ if $F(p)$ is visible, and identity otherwise. Generator pairs now have answers in the finite monoid. Multiply answers for words on the right and transport successively through the factors of words on the left. The first-move law follows from $\delta(FG)=\min(\delta F,\delta G)$. This proves the requested instance of DD with no new requirements on its statement.

## 3. The role of the finite requirements

There is a small but essential change to [the earlier thinning argument](DD-thinning.md). A finite requirement can retain the cut at a specified tag's first move, or retain the prefix of a specified proper tag **through its value at one input $x\in C$** where it is visible. The latter means retaining $P_{A(x)+1}A$ and retaining $x$ as a first move, by also retaining a cut with that first move. Call these required prefixes pins. A pin of the second kind has last visible input $x$ even in the retained order. The cut at a specified first move can always be kept using (3) on a tag with that first move. Retain $h$ through its last required arrow and witnesses for its orbit points. Identity is always included.

Suppose no family of §2 retaining the starter requirements has finitely many first moves below $d$. There are then a family $\mathcal H$, a finite collection of pins $E$ including the starter requirements, and an initial segment $T$ of its first moves below or ending just before $d$ such that

* $T$ has order type $\omega$,
* every further family inside $\mathcal H$ retaining $E$ still has infinitely many first moves in $T$.

**Proof.** Denote the first moves of the original family by $C_0$. In that countable order minimize the length of a prefix below $d$ on which some family and some finite collection of pins force infinitude. This is a nonzero countable limit. Exhaust it by shorter prefixes. Successively shrink the family to one having only finitely many first moves in the next shorter prefix, retaining all current pins. This is possible by minimality over families and finite requirements.

At each step obtain answers for every required pair on the finite set of all currently required first moves. For a proper answer $D$, retain the prefix through the largest of the following inputs where $D$ is visible, or just its first-move cut if there are none.

1. The inputs $A(x)$ to the answer in the tested squares.
2. The tested positions $x$ themselves.

All these visible inputs are first moves by invariance. Add the cuts retaining those positions as well. The new prefix keeps the first move and every tested value on the retained list. A shorter answer can lose a visible value on an auxiliary preimage chain, but that only removes the antecedent of (2). There is no need to keep the rest of $D$.

Take the downward closure of the union of the finite pin sets. Every requested pair of pins and every finite list of first moves occur together at a finite step. The prefix lemma handles all shorter versions. The result lies in every successive smaller family and has only finitely many first moves in each shorter prefix. Infinitude in the full prefix is still forced, so each of its retained positions has just finitely many predecessors there. This gives $T$ and proves the assertion. $\square$

Renumber $C=C(\mathcal H)$, so the first $\omega$ positions constitute $T$, called low. Write $\omega$ for the **first retained high point**, which exists since $d$ is retained. Positions at least $\omega$ and below the marker are high. Symbols such as $A(\omega)$ refer to that actual retained position in the ambient order. When using (2), its witness may still be outside $C$.

## 4. Eliminating the case where all low-starting labels saturate at the first limit

**Theorem.** In $\mathcal H$ there must be a label $F$ with
$$
                         \delta F<\omega,\qquad F(\omega)<s.      \tag{4}
$$

Here is a direct proof. Suppose there is none. Keep every high-starting generator and identity. A high left and a low-starting right use the product exception. Two high-starting operands have an answer starting high or identity. Every low-starting pin in $E$ has **finite visible length on $C$**, since its last retained input is low, or it is a cut at a low position. The case of a list of length exactly $\omega$ is the reason to change the retention rule in §3.

At any such finite-length left generator $A$ of length $m$, there are only finitely many different requests from all right operands together. Use the clipped right action at width $m$, and for each $x<m$ and each point of its finite strict-preimage chain record one bit saying whether $A,B$ have a common ambient preimage of the point in question. If the double image of $x$ is saturated no bits are needed there. These data determine the product, the target first move and the permissions in (2). For first moves of the right operand at or above $m$ the desired answer is identity. The product exception, where used, needs no additional label.

Choose one lower-rank answer for each realized nonexceptional type, testing every input below $m$. This works for the whole retained order because the product and the left action saturate at $m$, and no diagonal test is needed beyond that. If the answer starts low it saturates at every high input by hypothesis. Shorten it through its last necessary visible value as in §3. Thus every new low-starting child is again of finite length. If the answer starts high we already kept it.

Follow these finitely many children from the finitely many low pins. The tree is finite by finite branching and strict ordinal rank descent. Its downward closure together with the high-starting labels forms a family by §2. There are only finitely many low first moves, contradicting §3. This proves (4).

**Deduction of the finite extraction theorem.** The witness in (4) is a prefix of an original proper label with the same first move. In $C$ the inputs from that first move through the first high point already have order type $\omega+1$. All are moved with visible outputs even for the original label, and $C$ is a subset of $C_0$. This contradicts the stated bound. By §§2–3 the failure of extraction was impossible. The argument uses only the forward squares if all clauses regarding (2) are deleted. $\square$

In particular, the previous obstruction with one infinite left list of length $\omega$ and two varying low outputs on the right no longer has to be ruled out. It can occur without forcing us to keep an entire infinite left list. This conclusion uses no inverse test if we omit (2) throughout.

## 5. Which infinite lists can actually obstruct the construction?

For $n<\omega$ write $H_n$ for all generators fixing the low positions together with all generators whose low outputs are at most $n$. Each fixed label eventually belongs to $H_n$. Indeed, crossing from a low first move leaves the low positions by a finite input. Define $S_n$ by induction on ranks, putting identity in $S_n$. A proper $A$ belongs to $S_n$ just when $A\in H_n$ and, for every $B\in H_n$ outside the product exception and every finite test set in $C$, there is a permitted lower-rank answer in $S_n$.

Each $S_n$ is downward closed by the prefix lemma and rank induction. A new exception needs no answer, an old exception survives, and the shortened answer stays in $S_n$ by the induction hypothesis. Also $S_n$ is a family since it answers even on the larger test set of all old first moves taken finitely at a time. Its low first moves are at most $n+1$. Therefore some required pin fails to belong to $S_n$ infinitely often.

Choose $A$ of least rank among **all** pins in $\mathcal H$ failing infinitely often, allowing the defining input of a pin to be any member of $C$. For infinitely many increasing $n$ we have $A\in H_n$ with a failing nonexceptional request $B_n\in H_n,X_n\subset C$ finite. Any fixed finite collection of lower-rank pins is eventually unable to answer those requests, since every such pin eventually belongs to $S_n$. We may enlarge the tests on each failing request.

If $A$ starts low and has finite length, take the finitely many types from §4 and choose one answer for each on all necessary inputs. Even if an answer is visible at high inputs, it only needs to keep finitely many observations, so it can be taken to be a pin. This contradicts the preceding paragraph. Thus this $A$, if low-starting, is itself visible at $\omega$. A list of length exactly $\omega$ is not a pin.

### The least value at the first limit

Put
$$
             v=\min\{F(\omega):\delta F<\omega,\ F(\omega)<s\}.
$$
It is defined by (4). It satisfies $v\ge\omega\cdot2$ because each such $F$ takes infinitely many finite inputs to distinct high outputs before reaching $F(\omega)$.

For any $A$ attaining $v$ let $r$ be the first finite input with $A(r)\ge\omega$. For every $B$ starting below $r$,
$$
              B(r)\ge\omega,\qquad
              B(r)=\omega\ \Longrightarrow\ A(r)=\omega.       \tag{5}
$$
Indeed if $B(r)\le\omega$ the product is visible at $r$. Since $\delta A\le r$, the product exception cannot apply. Test at $r$. The answer starts at $A(\delta B)<\omega$ and
$$
             v\le D(\omega)\le D(A(r))\le A(B(r))\le v.
$$
The first inequality holds because $D(A(r))$ is visible. Strict increase gives $B(r)=A(r)=\omega$ and $D(\omega)=v$. This even allows the last tested value to be decreased.

### When the only possible value is the endpoint

Assume now $v=d$. Every high-starting label belongs to every $S_n$. Against a low-starting right label the product exception applies because that label sends $\omega$ to $d$ or the marker and every proper left label saturates at $d$. Against a right label fixing the low positions use rank induction. Thus the selected failing pin $A$ starts low and has $A(\omega)=d$. It is visible precisely through $\omega$ on $C$.

A failing request must have $b=\delta B_n<r$, since a high-starting answer would belong to $S_n$. By (5) the product saturates by input $r+1$. If it is visible at $r$, then $A(r)=B_n(r)=\omega$ and the product there is $d$. Moreover the only possible diagonal tests are at $x\le r$, since $A(x)>\omega$ or saturation implies $A(A(x))=s$.

Pass to a subsequence with fixed $b$, fixed product length $l\le r+1$, and fixed bits for the diagonal tests. The **penultimate product entry must escape every finite set**. Otherwise, on a further infinite subsequence all product entries other than the last are confined to a finite set, by the following more precise argument. Nonfinal entries are $A(y)$ at finite $y$. The penultimate entry could in principle be a fixed high value, but its preimage under $A$ is a fixed finite position, which bounds every earlier preimage. There are then only finitely many initial lists. For each type select the least occurring final product entry, choose a lower-rank answer tested through $r+1$ and shorten to a pin. That answer works for every larger final value of the type by the last-value permission. Empty products need only the first-move law and the finitely many diagonal bits. These finitely many pins contradict the choice of $A$. In particular $l\ge2$.

Put $j=l-2$. We have $B_n(j)\to\omega$ through finite values, and, after a subsequence, exactly one of the following cases.

| Case | Last two right values | Necessary indices |
|---|---|---|
| Both finite | $B_n(j)<B_n(j+1)<\omega$ | $j+1<r$ |
| First limit reached early | $B_n(j)<B_n(j+1)=\omega$ | $j+1<r$ |
| First limit reached at $r$ | $B_n(r-1)<B_n(r)=\omega$ and $A(r)=\omega$ | $j=r-1$ |

The point of the distinction is that the last case pins the answer at $\omega$. In the middle case the final product value is still $d$, but the input $A(j+1)$ of the answer is low.

**The first move is strictly earlier.** In all three cases, for all sufficiently large members of the subsequence,
$$
                    b<j,\qquad b<B_n(b)\le r.                     \tag{6}
$$
In particular the first two cases need $r\ge3$ and the last needs $r\ge2$.

To see this, first consider any low-starting $G$ with $c=\delta G$ and $G(c)>\omega$. I claim it belongs to $S_n$ for $n\ge c$. Its low list is just the fixed prefix. Against a right operand $L$ starting at or above $c$ all answers fix the low positions, so are available in $S_n$. If $L$ starts earlier, $GL(c)$ must be saturated. Otherwise we may request an answer at $c$. Its first move is $\delta L$, so it starts low, but it is visible at $G(c)>\omega$. This contradicts $v=d$, since every low-starting label saturates above $\omega$. Thus the product exception applies to every earlier challenge, proving the claim.

Now $b\le j$ since $B_n(j)$ tends to infinity. Enlarge the failing tests through $r+1$. At $c=A(b)<\omega$ every answer has first move $c$ and takes the exact value $A(B_n(b))$ because a later tested product value is visible. If $B_n(b)>r$ this value exceeds $\omega$, and the previous paragraph gives an answer in $S_n$ as soon as $n\ge c$. Therefore $B_n(b)\le r$, implying $b<j$ eventually. We can also hold $B_n(b)$ fixed on a subsequence.

## 6. A common preimage and backwards propagation

We now use the inverse observation. The following argument works even if $v<d$.

**Common-preimage lemma.** Let $A(\omega)=v$, $\delta A<\omega$, and $A(r)=B(r)=\omega$ for a finite $r$. Write $b=\delta B$. Suppose
$$
                 b<A(b)<r .
$$
Then some ambient input $i$ satisfies $A(i)=B(i)=r$.

Take an answer $D$ on a finite set including $r$. It has $\delta D=A(b)<r$ and $D(\omega)=v$ by (5). Using (5) for $A$ with right operand $D$ gives $D(r)\ge\omega$. Since $D$ fixes $b$, an answer $Q$ to $D,B$ starts at $b$. The product $DB(r)=D(\omega)=v$ is visible, so the exception cannot apply. Test at $r$. Then
$$
              v\le Q(\omega)\le Q(D(r))\le v.
$$
Consequently $D(r)=\omega=A(r)$. Since $A(A(r))=v$ is visible, (2) at $r$ gives the stated common input. For a fixed $A$ that input is unique, so the conclusion holds simultaneously for every qualifying right operand, even when the answers used in the proof vary.

For comparison, the same conclusion holds if $A(b)=b<r$ and $B(b)<r$. In that case include $b$ in the first tests. We have $D(b)=A(B(b))<\omega$, which suffices in place of $D(b)=b$.

### Iterating the inverse test, even off the retained order

Fix $A$ as above, put $a=\delta A$ and assume $A(r)=\omega$. Starting at $t_0=r$, there is a finite chain of **ambient** points
$$
            r=t_0>t_1>\cdots>t_m,\qquad A(t_{i+1})=t_i
$$
obtained by continuing whenever $t_i>A(a)$ and stopping at the first $t_m\le A(a)$. In particular the preimage needed at each of those steps actually exists. The $t_i$ need not be retained positions. Comparisons in this paragraph use the original ambient coordinates of all named points.

For every $B$ with $B(r)=\omega$ and $b=\delta B<r$, put
$$
           M(B)=\begin{cases}
               A(b)&b\ge a,\\
               B(b)&b<a .
           \end{cases}
$$
Whenever $M(B)<t_i$, there is a common preimage of $t_i$ under $A,B$. This assertion also applies at the stopping point if its inequality holds.

**Proof.** For $i=0$ the two cases are the common-preimage lemma and its fixed-input variant above. Whenever $M(B)<r$, choose the answer $D$ there with the inverse tests along the chain from $r$ and with $b$ tested. We have $D(r)=\omega$, $\delta D<r$ and
$$
                              M(D)=A(M(B)).
$$
For $b\ge a$ this uses $\delta D=A(b)\ge a$. For $b<a$ it uses $\delta D=b$ and $D(b)=A(B(b))$, exact since the product at $r$ is visible.

Suppose $i>0$ and the chain has been constructed through $t_i$. If $M(B)<t_i$ then $M(D)<t_{i-1}$. By induction $D$ and $A$ share the preimage of $t_{i-1}$, which must be $t_i$. Thus $D(t_i)=A(t_i)$. The diagonal test on the original answer $D$ at this possibly discarded input gives the common preimage of $t_i$ under $B,A$. Taking $B=A$ produces each next step while $A(a)<t_i$ (in this case $a<r$). Its preimage is strictly between $a$ and $t_i$ by strict increase and crossing. The chain therefore terminates. $\square$

For $b\ge a$ this says that $B$ agrees with $A$ on every $t_i>b$, including $t_0$ by assumption. For $b<a$, if $a\le t_m<A(a)$ then $B(b)\ge t_m$, since $A$ omits the entire interval $[a,A(a))$. No conclusion about equality at $b$ is built into these statements.

### Backwards propagation along the starter

Suppose $u_i=h^i(o)$, $u_{k-1}=\omega$ and $u_k=v$, with $k\ge3$. Write $r=u_{k-2}$. For any right label $B$ with $B(r)=\omega$,
$$
       \delta B<u_i\quad\Longrightarrow\quad B(u_i)=u_{i+1}
                         \qquad(0\le i\le k-3).                  \tag{7}
$$
Indeed $h$ is a least-endpoint label with first high input $r$. For $b=\delta B<u_{k-3}$ the preceding argument gives $D(r)=\omega$ for an answer to $h,B$ tested through $r$. Here $h$ moves every low input, so $b<h(b)<r$. At $u_{k-3}$ the common preimage of $r$ is already named. Thus $B(u_{k-3})=r$. Alternatively use the exact earlier square at that point.

Continue by descending induction on $i$. If $b<u_i$ then $\delta D=h(b)<u_{i+1}$ and $D(r)=\omega$, so the result already obtained for $i+1$ gives $D(u_{i+1})=u_{i+2}$. The earlier square at $u_i$ gives $h(B(u_i))=u_{i+2}$, which proves (7). Exactness at that test follows from the later visible product at $r$. This part uses only forward squares because the relevant preimages are named.

For instance, in the last row of §5, if its $r$ equals $u_{k-2}$ in this situation, then $u_{k-3}<j=r-1$. If $b\ge u_{k-3}$ use (6). Otherwise (7) fixes $B_n(u_{k-3})=r$, so the unbounded entry must occur later. This eliminates the last row at a one-step gap. The assertion is conditional on the indicated positions coinciding.

## 7. What this gives for the upper bound

The new obstruction is narrower than the existence of an infinite list of moved inputs. One can now work with the following alternatives in an irreducible family.

* There is a low-starting action carrying the first retained limit to a visible point strictly before $d$. At the smallest such landing, (5) holds and §6 applies when the relevant operands hit the first limit.
* Every visible landing of that kind is at $d$. There must then be a fixed action with one of the three final patterns of §5, each subject to (6), and to §6 when applicable.

If the starter itself is visible at the first retained limit in the second case, its penultimate orbit point must equal that limit. In fact the penultimate point cannot be strictly above it by strict increase, and cannot be below it since its image is already $d$. If the starter saturates there, another generator is responsible for (4).

One can use the prefix argument without carrying any inverse information, by deleting (2) and the corresponding bits. This gives §4, §5 and the named-input part of §6. The extra inverse equation has a distinct use when the preimage of $r$ is absent from the retained order. No new condition has been added to DD itself.

**Finite checks.** The companion script exhausts masks and test subsets at widths one through five for the shortening calculation. At width five alone it checks 1,510,144 shortened requests, including 36,096 occasions on which the extra repair of the final value is needed. It also checks the one-point inverse deduction through width seven and the restriction example in §1. These are checks of local formulas. The predecessor induction, the thinning and the ordinal arguments are mathematical proofs.

**Decision.** Continue with the least landing $v$ and the common preimages of successive cuts. The paired variation from a left list that ends at the first limit can be set aside. Remaining work includes controlling labels visible through that limit, in particular when their least landing is strictly short of the desired endpoint. The criteria above give no proof that the 2-huge selection can avoid both alternatives. No lower bound over ZFC, strict upper comparison with LT, or arithmetic soundness claim follows here.
