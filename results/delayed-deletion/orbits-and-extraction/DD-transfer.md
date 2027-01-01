> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-transfer.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6; two reports) for the claim of sections 1 to 8: the rank-transfer lemma fails in an explicit ranked monoid of masks, in which every finite subset lies in a finite submonoid solving all ordinary DD squares. The remarks of section 9 are draft. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-dd-rank-transfer-counterexample-summary.md](../../../reviews/2026-12-31-claude-dd-rank-transfer-counterexample-summary.md), for that claim only.

# A counterexample to rank transfer for DD

27 December 2026

**Result in ZFC.** The proposed transfer lemma fails even with the full simultaneous transport property of [DD-simultaneous.md](DD-simultaneous.md). In the example every finite transport can be exact on the whole countable order. A three-pass starter $A$ forces a changing answer below $\omega$. Yet every proper answer it can give has a single rank-decreasing transport working for the *entire* right monoid. Even allowing descent to an arbitrary lower-ranked row fails at the least-rank obstruction $P_dA$.

There is a useful extra feature. **Every finite subset of this example lies in a finite submonoid solving all ordinary DD squares.** Thus the inability to prescribe low replies for every future enlargement is compatible with very good finite extraction.

The construction uses a short right list $(2,n)$, as suggested in §5 of [DD-drift.md](DD-drift.md). The earlier example failed an inverse test when an answer was used on the left. This one satisfies those tests. It addresses the abstract consequences of the draft 2-huge selection. Whether additional structure of actual witnesses suffices for DD is open.

## 1. Exactly what fails

On an ordinal order with last element $s$, a mask enumerates a strictly increasing list below $s$ and then returns $s$ forever. Its length is the first input with output $s$. Use $FG=F\circ G$, first move $\delta F$ with default $s$, identity $1$, cut $P_v$ fixing below $v$ and saturating from $v$ on, and
$$
 F^-(z)=\min\{i:F(i)\ge z\},\qquad
 \Delta(B,C)=\min((\operatorname{ran}B\mathbin{\triangle}\operatorname{ran}C)\cup\{s\}).
$$
Equivalently $\Delta$ is the smaller value at the first input of disagreement, with default $s$. Proper masks in the example cross, meaning a finite iterate sends their first move to $s$. All masks are extensive. A crossing mask has no fixed point between its first move and $s$.

For clarity, DD asks for every natural $k$ for a finite family on a finite order with $h(0)>0$, $h^k(0)<s$, and for every ordered pair $L,B$ a member $D$ satisfying $\delta D=L(\delta B)$ and $DL=LB$. The four lists $(),(0),(1),(0,1)$ on two visible points solve $k=1$. For a left cut use the product if the right starts earlier and identity otherwise. For left $(1)$ use $(0)$ against $()$ and itself, and identity otherwise.

Here the auxiliary hypothesis is stronger. A countable monoid $M$ with all cuts has ordinal ranks, identity at zero. For every proper $L\in M$ and every finite unital $N\subseteq M$ closed under products there is a unital homomorphism $T:N\to M$ satisfying
$$
\begin{aligned}
 \operatorname{rk}(T(B))&<\operatorname{rk}(L),\\
 \Delta(T(B),T(C))&=L(\Delta(B,C)),\\
 T(B)(L(i))&=L(B(i)),\\
 T(B)^-(L(i))&=L(B^-(i))\quad\text{if }L(i)<s .
\end{aligned}                                                       \tag{1}
$$
We obtain these equations for **all** $i$ simultaneously, even though the selection theorem only calls for each prescribed finite set of tests. Comparing with identity gives the ordinary first-move law.

Set $w=\omega$. A row $L$ starting below $w$ has a finite $q=L^-(w)$ by crossing. Within a transport,
$$
          P_wT(B)=P_wT(C)\quad\Longleftrightarrow\quad P_qB=P_qC. \tag{2}
$$
This follows from the first-difference law. There are only finitely many projections $R=P_q B$, themselves in $M$. A row is obstructed if one cannot choose their projected replies $P_wT(R)$ once and realize those choices on every finite enlargement of the right monoid and tests. It suffices to have this failure at one $R$. We prove the failure even if rank restrictions are dropped and only finite tests are requested. A global row means a single map satisfying (1) on all of $M$.

## 2. The mechanism and the example

Use $d=\omega^2+\omega$ and $s=d+1$. Write $+j$ in lists for $w+j$ and use ordinary ordinal addition in formulas. The three long generators have length $w+1$. They all send $w$ to $d$.

| Mask | Entries at inputs 0 through 6 | Entry at $7\le i<w$ |
|---|---|---|
| $A$ | $3,5,6,+0,+2,+3,+4$ | $\omega^2+(i-7)$ |
| $E$ | $0,1,2,+0,+1,+3,+4$ | $\omega\cdot(i-5)+4$ |
| $F$ | $+0,+3,+4,+7,+10,+13,+16$ | $\omega+4+3(i-2)$ |

The starter $A$ has orbit $0\to3\to w\to d\to s$. For every finite $7\le n\le t$ include
$$
          B_n=(2,n),\qquad D_{n,t}=(0,1,2,6,t,A(n)).               \tag{3}
$$
The other generators are specified by the finite construction in §§3–5. They are short lists or fix all natural numbers and have at most 13 additional entries. Include all cuts and take products. There are only countably many choices, since all entries lie on a countable order. The short generators cross because after their fixed prefixes they have only finitely many visible inputs. The three long ones cross by their displayed values. A product crosses by comparison with the iterates of any letter of least first move.

### Why the jump is unavoidable

The finite construction will verify two facts about the non-cut generators.

* The only ones fixing $0,1,2$ and sending 3 to a larger finite number have initial list $(0,1,2,6)$. They end there, continue by just one finite entry, or are exactly the $D_{n,t}$ in (3).
* Every generator fixing all natural numbers, other than the cuts, saturates by $w+13$.

Suppose $Y$ answers $A,B_n$ even just at 0 and 1, with the required first move. Necessarily
$$
                 \delta Y=3,\quad Y(3)=6,\quad Y(5)=A(n).          \tag{4}
$$
Read a word for $Y$ in order of application. All letters fix below 3. Until 3 is moved the only possible letters are cuts and masks fixing all natural numbers, by the verified facts. They must fix 5 as well, since the output at 5 is visible. The first letter moving 3 must send it to 6. To be visible on 5 it must be a $D_{m,t}$. No later non-cut generator can preserve both values. Another low one would move 6 or saturate it, and a high one would saturate $A(m)\ge\omega^2$. Subsequent cuts must keep the values. Hence $m=n$ and $Y(4)=t\ge n$, a finite value.

In fact the same proof applies to $A'=P_d A$. Both rows have $q=3$. For $R=(2)$ we have $P_3B_n=R$ for all $n$. By (2) every map containing $R,B_n$ and tested at 0 and 1 has
$$
                     n\le T(R)(4)<w.                              \tag{5}
$$
Consequently neither row admits fixed projected replies. The changing value is confined to a mask of length six when answering $B_n$. It is already beyond the entire visible domain of the answer in which it occurs. This is how the example evades the gap argument with that answer on the left.

## 3. Constructing the transports

We describe transports on all masks of the monoid. At $A$ the formula initially takes values in the larger space of masks. One integer $t$ will put every requested image back into $M$. At the other generators the formulas work globally.

### Block rule

For a left mask $L$, use the anchors $L(i)$ at its visible inputs. A block runs from an anchor up to the next anchor, excluding the latter. The last anchor, if present, has the whole remaining visible tail as its block. Fix all points before $L(0)$. If $G(i)=j$ is a visible index for $L$, map the block at $i$ into the block at $j$, taking its anchor to the target anchor. Use the identity when $j=i$. If $L(G(i))=s$, saturate the block. When a moved block goes to a last anchor, keep only the anchor image and saturate the rest. In particular a right action fixing the whole visible domain of $L$ gives identity.

For finite rows and the finite parts of high rows, preserve the offset from the anchor on all other arrows. This requires
$$
    \operatorname{otp}[L(i),L(i+1))\le
    \operatorname{otp}[L(j),L(j+1))                              \tag{6}
$$
whenever $i<j=G(i)$ and $j+1$ is a visible index. Section 5 verifies (6) for generator arrows, hence also for products by transitivity along the successive intermediate indices. Cuts introduce no new strict visible arrows.

This construction respects products when the offset maps compose on successive arrows. Indeed a nonzero offset stays positive until it saturates. If a moved block reaches the last anchor, all subsequent actions either fix the last block or saturate it. The first-difference equation follows because two block actions agree through the blocks before the first differing right input. At that input their anchor values give the required first difference if either image is visible. Otherwise both actions agree from that block onward too. The first input reaching $L(i)$ is $L(G^-(i))$, since previous blocks have strictly smaller outputs. These observations prove the equations in (1), aside from ranks.

### Three infinite rows

For $A,E,F$ the ordinary blocks indexed by natural numbers can leave a gap below $d$, the anchor at $w$. Handle a right action fixing every natural number by identity if it fixes $w$, and by $P_d$ otherwise. A right action starting low reaches at least $w$ at a finite input. Thus the block rule saturates at or just after some finite-index anchor. Keep it saturated throughout any remaining gap and from $d$ onward. Multiplication still works since the only action on the block at $w$ is to keep or saturate its single point. The inverse test at $d$ follows from the first block reaching $d$, including the case of a right action fixing the lows.

Among natural numbers the only strict arrows of generators, and also of words, are drawn from
$$
 0\to2,3,6,\qquad 1\to5,n,\qquad 2\to6,\qquad
 3\to6,\qquad 4\to n\qquad (7\le n<w).                           \tag{7}
$$
This follows from the types in §5. The list is transitively closed. Arrows strictly beyond the natural numbers either hit the last anchor or saturate.

For $A$ choose an integer $t\ge7$. Use these exceptions to the ordinary offset rule. Outputs in this display are absolute positions.
$$
\begin{array}{c|l}
  i\to j & \text{prescription}\\ \hline
 0\to2 & A(0)+1\mapsto t\\
 2\to6 & A(2)+r\mapsto E(6+r)\quad(r<w)\\
 3\to6 & A(3)+1\mapsto E(t)\\
 0\to6 & A(0)+1\mapsto E(t)
\end{array}                                                        \tag{8}
$$
All anchors map as before. These fit because the block at 2 is $[6,w)$, the block at 3 has length two and the block at 6 is $[w+4,\omega^2)$. The only nontrivial compositions of strict finite arrows are $0\to2\to6$ and $0\to3\to6$. Both send the extra input $A(0)+1$ to $E(t)$. The arrow $4\to n$ has a one-point source block. This checks the full multiplication requirement, including the relation that constrains the free entry.

For $E$ use offsets except on $2\to6$, where offset $r$ goes to offset $3r$. The block at 2 has type $\omega$, and the target block also has type $\omega$. The block at 4 has length two, which fits at each $n\ge7$. The block at 0 has just one point, so the composites agree. For $F$ use offsets throughout. Its block lengths on natural indices are $3,1,3,3,\ldots$, which satisfy (6) along (7).

### High left masks

A high generator $H$ fixes below $w$, then has a finite list on the high part. For high right operands apply the finite block rule on that part, leaving all lows fixed. For a low-starting right operand $G$, use $HG$ itself.

Here are the checks for the latter rule. All low-starting words send $w$ to $d$ or $s$ and eventually send finite inputs above each $w+j$ with $j$ finite. This holds for the individual generators, including low cuts, and follows for words by extensivity. Consequently $HG$ saturates from $w$ and $HGH=HG$. For $H(i)<s$ we have $i<w+13$ and $G^-(i)<w$. Therefore
$$
                  (HG)^-(H(i))=G^-(i)=H(G^-(i)).
$$
Two low right operands have their first difference carried by $H$ because the formula is ordinary postcomposition. Between a low and a high right operand the first difference is the low first move, fixed by $H$. For multiplication with a low operand on the right of a word, use the forward square for the other factor. With the low operand on the left followed by a high operand, the low answer $HG$ is already saturated on the high part and the high answer fixes the low part. Both $HG$ and the required product therefore agree. This proves (1) up to the rank assertion in this last case as well.

## 4. The long images explicitly

Here is the table behind the finite certificate. The notation $H(\ldots)$ means to fix every natural number, then append the displayed entries and saturate. Write
$$
   J=H(+7,+8,+9,+13,+16,+17,+18),\qquad
   J^+=H(+7,+8,+9,+13,+16,+17,+18,d).
$$
Write $V$ for the consecutive sequence $+0,\ldots,+6$ in a list. In the first column only right outputs $\le w$ are retained. For $u\ge7$ finite, let $f=F(u)$.

| Right list through $w$ | Left $A$ | Left $E$ | Left $F$ |
|---|---|---|---|
| $(3,5,6,w)$ | $E$ | $F$ | $J^+$ |
| $(3,5,6)$ | $P_d E$ | $P_d F$ | $J$ |
| $(0,1,2,w)$ | $H(d)$ | $H(d)$ | $H(V,d)$ |
| $(w)$ | $(0,1,2,d)$ | $(d)$ | $H(d)$ |
| $(2,u)$ | $D_{u,t}$ | $(2,E(u))$ | $H(+4,+5,+6,f)$ |
| $(2)$ | $(0,1,2,6,t)$ | $(2)$ | $H(+4,+5,+6)$ |
| $(6)$ | $(0,1,2,+4,E(t))$ | $(+4)$ | $H(+16,+17,+18)$ |
| $(0,1,2,6,u)$ | $H(+4,E(t),A(u))$ | $H(+4,E(u),E(u)+1)$ | $H(V,+16,+17,+18,f,f+1,f+2)$ |
| $(0,1,2,6)$ | $H(+4,E(t))$ | $H(+4)$ | $H(V,+16,+17,+18)$ |

A right cut gives the cut at its image, including identity at $s$. A right mask fixing all natural numbers gives identity or $P_d$ as explained in §3. Together these cases exhaust the types. The entries follow by applying the block rule. For instance the input $2+r$ of $E$ for finite $r$ goes to $w+4+3r$ under the lifted first row of the table with left $E$. This accounts for the tail of $F$. For the row $(0,1,2,6,u)$ with left $A$, the input $w+1$ between $A(3)$ and $A(4)$ goes to $E(t)$, strictly between $w+4$ and $A(u)$ for every $t,u\ge7$.

Choosing $t$ at least as large as all $u$ in the finitely many right letters $(2,u)$ ensures the constraint in (3). The other entries impose no additional lower bound on $t$. There is no dependence on a chosen word representation in the actual action formula. It depends only on the right mask's values.

## 5. Finite certificate for every parameter value

Run `python3 check-DD-transfer.py` with assertions enabled. The program specifies the remaining generators by a terminating finite recursion. Here are the semantics and verification of that computation. It works with types, so for example an arbitrarily large input parameter in (3) is not replaced by a small integer sample.

* The long types are the three specified masks. An $L$ type is a finite list starting at input 0. An $H$ type fixes every natural number and is a finite list starting at $w$.
* The alphabet consists of $0,\ldots,6$, $N$ for any finite value at least 7, $+0,\ldots,+18$, $X$ for any value from $w+19$ through $d$, and a separate symbol for an explicitly required $d$. Each type permits all strictly increasing instantiations, with the **sole additional restriction** that $L(0,1,2,6,N,X)$ must be exactly a $D_{n,t}$ as in (3). Two $X$'s in one type mean strictly increasing values. Types may overlap. The code uses 7, 100, 119 and 999 as tags for $N,w,X,d$ respectively.
* Start with $A$ and $L(2,N)$. Repeatedly adjoin the output types for every pair, omitting cuts and identity. Where an answer is a cut times a base, retain the base. The fixed point of this prescription gives the generating types. Add all cuts to the actual monoid separately.

**Why the type computation is sound.** For the long rows use §4. In particular the two cases of $(3,5,6)$ with and without the final $w$ require the same base generators for left $A,E$. Only the former images are clipped at $d$. All natural arrows of the types can be read off from the first column and the fixed prefixes. The computed lengths of $L$ and $H$ types are at most 7 and 13, respectively. These bounds are checked during the recursion.

For high after low, substitute each visible right value into the left high list. Values below $w$ pass unchanged and every $X$ is beyond the list. The first seven values of the long generators suffice since the later values are above all high domains. A low finite left list against a high starter just gives identity.

In the remaining pairs of short types use the finite block rule on the whole order for $L,L$ and above $w$ for $H,H$. The code locates the first moved block surviving on the left and appends its successors as needed. A symbol $N$ or $X$ used as a target **index** always lies outside the corresponding finite list, so no choice of its exact value is needed. For a moved source block with a nonfinal target the program requires that its width be an exact small finite constant. It checks (6) against a lower bound for the target width. A finite-to-high gap and a gap from $+j$ to $d$ are infinite. The gap from $+j$ to $X$ is at least $19-j$, and successive $X$ entries are at least one apart. The other bounds follow from the numerical endpoints. In particular no computation subtracts two representative indices as if arbitrary ordinals were finite.

The outputs at nonfinal targets are the target anchor plus all successive offsets of that block. At a final target only the anchor survives. The checks ensure the newly appended values are within the target block. Adding a finite offset to an $X$ in this situation still gives an $X$ because the next anchor bounds it. An input block of uncertain width is never expanded using an assumed numerical width. The program checks that an uncapped starting position for the moved part of a non-cut image is always known, and that the constrained type $D$ is only introduced by $A$ against $B_n$. Thus the type check is valid for every instance of every type, including instances formed by previous answers.

**Result.** The recursion has 60 types, 3,600 ordered pairs, and 315 distinct dependencies from a proper left type to an image type, ignoring the cut factors. Remove types with no remaining dependencies in parallel. The layer sizes from the bottom up are
$$
               10,11,9,9,5,1,1,5,2,1,1,2,1,1,1.
$$
The last three layers are $F,E,A$ respectively. Give each generator the degree of its layer, starting at 1. One may retain type tags for overlapping types. Every non-cut answer to a generator pair has a representation of strictly lower degree than the left generator, with cuts allowed for free. The printed layer list also verifies the two facts used in §2.

## 6. Extending to words, cuts and ranks

We give the argument since an acyclic calculation on generator pairs by itself would be insufficient. For each generator as left operand the transport formula is multiplicative on the entire monoid, initially as a map to ambient masks. Every right cut is mapped to a cut. A finite set of right elements is represented by finitely many words. For $A$ choose one parameter large enough for all letters used in those words. For any other generator the table is unconditional. The images of the words are therefore products of cuts and strictly earlier generators. For a word of proper non-cut left generators, compose the transports from the innermost letter to the outermost. Each intermediate right monoid is finite when the starting one is finite. The forward and first-difference laws compose by substitution. For the inverse law the successive images of the input are all visible if the final image is visible. The last transport supplies images of degree less than the maximum degree of the left word. If the word has no $A$ letter the whole construction works on the entire monoid in one choice.

To rank the actual masks, write every word as $P_v U$ with $U$ a word of non-cut generators, possibly empty. Indeed $G P_b=P_{G(b)}G$. For a proper action minimize $v$ first. At this width give the cut $P_v$ secondary rank 16. For any other action minimize the largest generator degree in $U$. Use the lexicographic order of these pairs, with identity put before everything. This well-order can be indexed by ordinals.

Take a minimizing representation of the left mask $L=P_v U$. Use the map for $U$, or inclusion for an empty word, then clip the images at $v$. Replace a clipped identity $P_v$ by full identity. This last operation is multiplicative because a product fixes the entire prefix exactly when both factors do. The first-difference law after clipping is precisely the one for $L$, with an invisible difference replaced by $s$. At forward tests with $L(i)<s$ clipping both sides gives the desired equation. A clipped identity also behaves correctly there, and the remaining tests saturate. Inverse cuts for arguments strictly below $v$ are unchanged. The required right-hand value $U(B^-(i))$ is at most $U(i)<v$ whenever $L(i)$ is visible.

Every proper result has a representation with width at most $v$. At width $v$ it cannot be $P_v$ by the identity convention. For a left cut this suffices. For a non-cut the final word transport gave lower degree, and moving all cuts to the front cannot increase degree. This proves strict rank descent in (1) for actual masks.

## 7. Every possible answer in the bad row is good

If $L=A$ or $L=A'$, every permissible answer has first move at least 3. No word representing such an answer contains $A$, since the first move of a word is the minimum of the first moves of its letters. By §6 every proper such answer has a global rank-decreasing transport. Identity uses inclusion. This proves the failure of transfer to an answer.

In fact the only two obstructed rows are $A,A'$. First, any finite-length left mask $L$ has a global transport. At length $r<\omega$ apply (1) to the finite submonoid of all projections $P_rG$, adjoining identity. Send $G$ to the image of $P_rG$. This works because $P_r$ maps to identity and the left mask ignores all outputs at least $r$. For inverses use the fact that clipping at $r$ does not affect cuts at arguments below $r$.

Now consider a minimizing representation $P_v U$ that contains $A$. A proper non-cut letter to the left of $A$ saturates by $w+13$ whereas $A(7)\ge\omega^2$, giving finite length. A low-starting letter to its right sends some finite input strictly above $w$, also giving finite length. In the remaining case $U$ agrees with $A$ at every finite input and either preserves or drops its last value at $w$. Clipping below $d$ gives finite length since the finite-input values are cofinal in $d$. Thus any infinite-length case involving $A$ is $A$ or $A'$ itself.

The least widths of $A$ and $A'$ are $s$ and $d$ respectively. Both require an $A$ letter, because every other non-cut generator has its outputs strictly below $d$ bounded away from $d$, apart from the possible single value $d$ itself. A finite word of them cannot have outputs below $d$ cofinal in $d$, even after clipping. In particular $A'$ is a least-rank obstructed row. This disproves transfer to any lower rank as well as the proposed transfer to a specific child. In the case that one insists on a visible value at $w$, $A$ itself supplies the counterexample to transfer to a child, and no lower-ranked obstructed row is visible at $w$.

## 8. Why the example still has finite extraction

Fix a finite set of elements of $M$ and word representations of them. Include $A$. Choose $t\ge 32$ bounding every natural entry in the short low lists in those words. Keep this one parameter for the $A$ row. Starting with the non-cut letters, repeatedly include the non-cut base of the indicated transport of each pair, recording any cuts needed. This closes after finitely many additions.

Here are details of the finiteness claim. The parameter $t$ continues to bound all natural entries of short low lists. Indeed the long table only introduces $t$ or a small constant as a new natural entry. A high left acting on a low list preserves natural outputs. In the short block calculation a natural target entry at least 7 is never increased by a positive offset, as checked by the assertion concerning $N$ in the program. Smaller entries acquire offsets at most 18. Thus no newly encountered $B_n$ invalidates the parameter.

All high entries introduced by long rows are now drawn from a fixed finite set of parameters and their displayed images, since the indices $u$ in §4 are bounded by $t$. For the other rows a new high entry comes from the **left** generator, either unchanged or by adding at most 18, or from the fixed small high prefix. In the high-after-low rule the high entry is always an output of the high left letter. Each step of this kind strictly lowers the degree. Consequently every high entry comes from the original finite set, the fixed long-row possibilities or the small constants by at most 15 successive bounded additions. This gives a finite set of values. With lengths bounded for the short types and only three long generators there are only finitely many actual generators to include.

After closing these non-cut letters there are finitely many required cuts. Besides the original ones, include cut factors from all generator-pair answers. Close their positions under the chosen non-cut letters, including $s$. The resulting set of positions is finite. Indeed finitely many crossing masks generate a finite monoid. For a quick proof, pick a generator of least first move $a$ and a power $m$ taking $a$ to $s$. Every word containing at least $m$ copies of this generator equals $P_a$ by extensivity. Every other word splits into at most $m$ words over fewer generators. Induct on the number of generators.

Use the monoid of these finitely many letters and cuts. Every generator pair has its answer there, including the right cuts by construction. Left cuts use the product against earlier starters and identity otherwise. Multiplying answers for right words and transporting successively through left words supplies all ordinary answers. This gives a finite submonoid solving the squares on the entire order. Restrict to its finite set of first moves, with marker. This set is invariant by the first-move equation, contains the starter orbit, and preserves first moves of all the masks. This gives an ordinary finite DD board.

As a separate check, the script starts with $A,B_7,B_9$ and uses $t=9$. For these specific seeds this smaller parameter suffices. It closes the 72 non-cut generators for this instance, takes a finite invariant set containing their first moves and the sample points, and adjoins cuts there. The resulting board has 33 visible points and 144 masks. A direct search over the board verifies the starter orbit and all 20,736 ordered DD pairs. This check does not use the dependency graph to decide that an answer exists.

The example therefore admits an exhaustion by increasing finite submonoids solving the squares. The selected answer for the same pair can change as one passes to a larger submonoid. That change is harmless for each individual finite extraction.

## 9. Implications for the 2-huge argument

The transfer lemma as proposed is false for the abstract ranked monoid. In particular, a change forced by enlarging a single row does not characterize failure of extraction. A meaningful transfer argument would have to use **why the different right challenges must be retained together in the attempt at finite extraction**.

In this example the obstructing challenges $B_n$ are optional in a particularly strong sense. Each moves 0 to 2, strictly inside the first gap of $A$. Starting with $A$ and identity and introducing only answers tested at 0, one can never generate such a mask. Inductively every mask moving 0 sends it to at least 3. An answer moving 0 requires its left parent to fix 0 and its right parent to move 0, so the square at 0 preserves this bound. Products also preserve it. Cuts can be handled by the explicit cut rules.

More generally, in a family generated from a single starter $h$ in this way there are no non-cut first moves strictly between $0$ and $h(0)$, provided any added cuts use just the cut rules. For the claim without cuts, assume the contrary at the first violation and apply the first-move law. The image of a positive earlier first move is at least that first move, and the image of 0 cannot lie in the gap. With additional cuts one may take products and first-move-preserving prefixes of the previously generated masks, and answer pairs of such prefixes by clipping answers for their original parents. Specifically if $D$ answers $L,G$, use $P_{\min(v,L(u))}D$ for $P_v L,P_u G$ when the desired first move is visible, otherwise use identity. This permits the same sparse choice of non-cut generators.

For a starter with $q=h^-(w)\le h(0)$ these observations leave only cuts in the right projections at $q$ in such a sparse construction. Cut images are forced by multiplication and the first-move law, since the only idempotent masks are cuts. This is a restriction on where to look next. It does not bound the later rows or justify assuming (1) for arbitrary thinnings.

**Decision.** Drop the proposed universal rank-transfer lemma. Focus on a finite set of required generators and on the provenance of any allegedly unavoidable sequence of right challenges. The companion reflection argument in [DD-witnesses.md](DD-witnesses.md) identifies another reason to distinguish available witnesses from witnesses one needs to keep. Neither the implication from 2-hugeness to DD nor the comparison with LT is settled by these results.
