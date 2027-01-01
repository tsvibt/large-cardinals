> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/Rows.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The counterexample (section “The counterexample”: the same-row version of Two equal maxima fails for k = 4 at every n ≥ 4) is checked by a second reader (Claude, claude-opus-5-6, two reports). The same-row equivalent stays draft. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-nearby-versions-refuted-summary.md](../../../reviews/2026-12-31-claude-nearby-versions-refuted-summary.md), for that claim only.

# Can the two strings be identical?

In [Two equal maxima](Maxima.md) a selection for row $x$ can come from any $y$ agreeing with $x$ through the first $2h$ bits. Demanding $y=x$ for arbitrary input relations is false already at $k=4$, **at every** $n\ge4$. There is also an equivalent same-row variant if one restricts the inputs.

## The counterexample

Use the first $n$ odd-numbered bits of $x$ to specify a number $t$ in $\{5,\ldots,n+1\}$ by any surjection. There are $n-3$ values. Let $b$ be the last bit, at position $2n$. Include $B=[5,n]$ in the fiber at every $x$, with reversed intervals empty. This meets the four-omissions condition.

According to the pair $(t,b)$ add the following sets.

| Last bit | Always add | Also add if $t\le n$ |
|---|---|---|
| 0 | $U_0(t)=\{1,3,4\}\cup[t,n]$ | |
| 1 | $U_1(t)=\{1\}\cup[3,t-1]$ | $Q(t)=\{1,2,t\}$ |

The only possible selection with even third position and at least four visible positions is the listed $U_b(t)$. With odd third position only $B$ can qualify. The three-element $Q(t)$ is never eligible. In either case the stated candidate might have too few visible positions.

For each possible $C$ we exhibit at most two arguments of the partial function on which **no answers** could satisfy the modified conclusion at a common level. Fix those arguments and pad to four distinct arguments anywhere in $A_C$. Using every possible set of four answers gives $2^{4n}$ pairwise conflicting maps, all bad.

### Even first differences

All even positions split at every occupied prefix. Take two strings differing only at the last bit. They have the same $t$. On the row ending in 0 inspect the argument $B$. Its selection $U_0(t)$ needs $h\ge t$ to have four visible marks. This is already impossible for $t=n+1$.

Otherwise on the row ending in 1 inspect $Q(t)$. At $h\ge t$ it beats $U_1(t)$ at position 2, but its last position is $t$, larger than $|U_1(t)_h|\le t-2$. The two maxima disagree.

### Odd first differences

All odd positions split. Choose a representative in $C$ for each $t$. Its last bit $b_t$ can depend on the odd bits. On that row consider the argument $U_{b_t}(t)$. The only possible selection is $B$, so $h\ge8$ and $m=|B_h|=h-4$. The input always beats $B$ at position 1.

* If $b_t=0$, then $h<t$ is necessary. At any $h\ge t$ the input contains $h$.
* If $b_t=1$, then $h\ge t+3$ is necessary. For $h<t$ the input contains $h$, and otherwise its last position is $t-1$, which must be at most $h-4$.

Consequently $b_5=0$ or $b_{n+1}=1$ gives an impossible single argument. Otherwise the bit sequence starts with 1 and ends with 0. At a consecutive switch $1,0$ the two inspected arguments would require $h\ge t+3$ and $h<t+1$. This exhausts the cases, including short horizons where $B$ never has four marks.

## A same-row equivalent

Instead require that the input families $A_x=\{T:(x,T)\in A\}$ satisfy, for all $j$,
$$
 x\restriction 2j=y\restriction 2j
 \quad\Longrightarrow\quad
 \{T_j:T\in A_x\}=\{T_j:T\in A_y\}.
$$
Now in the conclusion take $U\in A_x$ directly. This version is equivalent to the unrestricted two-string problem over PA, including each fixed $d$ and the plus variant.

In the forward proof choose the representative at the moment a play is stored. If the last mark of the returned path is $t$, the point witnessing the path at a nearby string can be replaced by one at $x$ with exactly the same trace through $t$, by the display. Every eventual tested level is below $t$ by the spare inspection. Fix this whole replacement before giving answers. The default already comes from $x$.

In reverse the relation built from a board already satisfies the display. At level $j$, all visible tail marks come from times at most $\lfloor j/D\rfloor$. If any are visible, truncate the path to these marks and use the same legal prefix on the other play, by the rule for legality at the last mark. If none are visible use the empty path in that entry. This preserves every visible part of the header. The fixed default and three-element sets occur everywhere. Thus the same-row conclusion supplies everything used in reverse.

The counterexample pinpoints the cost of this simplification. It allows the last bit to decide which earlier positions occur. Requiring agreement of the input families on prefixes prevents exactly that use of future information.

The test in [check_maxima.py](check_maxima.py) checks all 83,204 triples $(n,t,h)$ for $4\le n\le64$ in the two inequalities and the even obstruction. The proof covers arbitrary $n$.
