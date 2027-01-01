> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/dd-returns.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Delayed deletion and three successive transports

Research note · December 25, 2026

**Result.** There is a finite extraction argument using just a particular three-step return. It needs no left distributivity, no bound on the number of available answers, no rank on the whole algebra and no continuity of its maps. There is a serious caveat. At the first infinite sequence of generated critical points the returns in question are *forced*. One needs an independent reason to bound them there. I do not have that reason from a theory known to be weaker than LT.

The concrete finding about the width-16 counterexample is double-edged. Its exceptional answer produces precisely such a return. One can choose answers on the same board in decreasing rank, but then the exceptional mask is unreachable from the starter.

## 1. The setup

At width $s$ a mask $a$ is the increasing enumeration of a subset of $[0,s)$. It takes the value $s$ at all missing inputs, including $s$. Write $d(a)$ for its first moved point, or $s$ for the identity. An answer $c$ to $(a,b)$ satisfies

$$
c\circ a=a\circ b,\qquad d(c)=a(d(b)).
$$

DD asks for a finite family answering every ordered pair, with $d(h)=0$ and $h^k(0)<s$, for each $k$.

Allow the same definitions at an ordinal width $\Gamma$. It suffices to specify a nonempty collection of actions with one chosen answer $a*b$ per pair. Repeated actions may carry different labels. We only use the two displayed laws. We are free to discard labels outside the closure of $h$ under $*$. For an upper bound at $k$, ask that

$$
0=d(h),\qquad h^k(0)<\Gamma=h^{k+1}(0).
$$

If the orbit goes farther, clip at its next point, keeping labels. Clipping preserves both laws by monotonicity and extensivity.

Let $C$ be the set of generated critical points strictly below $\Gamma$. Every action sends $C$ into $C\cup\{\Gamma\}$ by the second law. Restrict to this ordered set and renumber it by its order type, with a new end marker. Critical points and both laws are preserved. A further projection to an initial segment also preserves the laws. All products of labels below are evaluated before projecting. We never assume that the answer is determined by the projections of the two inputs. If $C$ is finite we have the desired board, since the orbit points up to step $k$ are critical points of successive transports by $h$. There are at most $2^{|C|}$ distinct restricted actions.

## 2. A finite lemma about unused outputs

Work on a finite initial segment of $C$, or on its first $\omega$ points if there are that many. Use the projected actions in all comparisons. A return consists of three applications

$$
c=a*b,\qquad u=c*v,\qquad e=u*a,\qquad e=a
$$

where the last equality means equality of projected actions only. In particular, it is the original $a$ that occurs on the right in the third application. Write $y=d(u)$. We count only returns with

$$
d(a)<y,\quad d(c)<y,\quad
a(i)<y\text{ for every visible value of }a.
$$

Here and below $y$ is visible.

**Lemma.** Suppose $a$ is nonidentity and all its visible outputs and $d(a)$ are strictly below $y$. If $c=a*b$ is nonidentity and keeps $y$, then there is a return as above with $d(u)=y$.

**Proof.** Since $c$ keeps $y$ and $d(c)=a(d(b))$, its critical point is below $y$. Choose $j$ with $c(j)=y$, and a generated label $v$ with $d(v)=j$. Then $u=c*v$ first moves $y$.

For $i<y$, $u$ fixes $i$ and fixes every visible value of $a$. Thus $e(i)=u(a(i))=a(i)$, also when the value is the end marker. The entry $a(y-1)$ is already the end marker since $a$ strictly raises inputs from $d(a)$ onwards and has no visible output at least $y$. So equality holds everywhere. $\square$

A useful form includes the borderline case. Suppose $a$ is nonidentity and has no visible output at least $m$, and $c=a*b$ is nonidentity with a visible output $y\ge m$. Then $d(c)<m$, while $d(a)\le m$ since $a$ fixes everything below its critical point. If $d(a)=y=m$, then $c(j)=y$ forces $j<y$, hence $a(j)=j$ and $c(j)=a(b(j))$. That is impossible since $a$ omits $y$. Thus $d(a)<y$, and the lemma applies.

## 3. Extraction at the first countable limit

**Theorem.** If $C$ is infinite, the first $\omega$ critical points, with all larger outputs clipped, exhibit returns as in §2 with $d(u)$ unbounded in $\omega$. Consequently an independent bound on these returns suffices to extract a finite DD board. Only the first $\omega$ generated critical points need to be tested.

**Proof.** Project to the first $\omega$ points. The orbit of the projected $h$ reaches the end marker in at most $k+1$ steps. Hence $h$ has only finitely many visible outputs. Choose any natural number $m$ strictly above all those outputs and above 0.

Some nonidentity term has a visible output at least $m$. For instance take a term with critical point $m+1$. It fixes $m$. Take a shortest such term $c=a*b$. It is not $h$. If $a$ projects to the identity then $c$ projects to $b$, violating minimality. Thus $a$ is nonidentity with every visible output below $m$. Apply the borderline form of the lemma to any visible $y\ge m$ of $c$. This gives a return at height $y$. As $m$ was arbitrary, the heights are unbounded. $\square$

One sufficient condition is a rank on the projected actions decreasing from each nonidentity left operand to every nonidentity answer. In fact one only has to exclude the indicated returns at sufficiently high third critical points. The proof uses no other property of rank. The same shortest-term argument works with finitely many generators if each nonidentity generator has bounded visible range in the first $\omega$ projection.

**Why this leaves a problem.** A rank on labels can drop three times without contradiction when $e$ and $a$ have different labels for the same projected action. Even a rank on full ordinal actions need not descend to a rank on the projection. To use an elementary embedding one would need, for example, a bound that survives forgetting all coordinates beyond the first countable sequence of critical points. This is the unproved step. The theorem is a structural reduction, not a proof-theoretic separation. In particular, using finite boards as the starting systems would make the limit test vacuous.

## 4. What is forced at finite cuts

If $y>0$ is a generated critical point omitted by $h$ in the renumbered chain, there is a return at height $y$ after projection to the first $y+1$ points, for finite $y$.

Indeed, some term sends a point $j<y$ to $y$. To see this, take a shortest term with critical point $y$. It is a product and its left factor takes the critical point of its right factor to $y$. That input cannot be $y$ by minimality. Now take a shortest term $c$ keeping $y$ at a position $j<y$. Its left factor $a$ cannot fix through $y$, since then its right factor would already keep $y$ at $j$. It cannot first move $y$, since $c(j)=a(b(j))$ would be impossible. So it first moves below $y$ and by minimality misses $y$. The lemma applies.

Thus imposing a return prohibition at *every finite cut* is too restrictive. A last output above the cut can break a return that is forced below it.

### Two exact calculations in the 469-mask example

Write $P_i=(0,\ldots,i-1)$. The starter $h=(1,2,4,8)$ forces $a=(0,2,4)$ as its self-answer. Within the board all three of the following answers are unique.

$$
a*h=(2,3,4)=c,\qquad c*a=(0,1,2,4)=u,\qquad
u*a=(0,2).
$$

The third answer agrees with $a$ at width 4. At width 5, output 4 distinguishes them. This happens for every choice of answers on this board.

For the exceptional choice in the earlier counterexample let $A=(0,8)$ and $x=(8,9,10,12,14,15)$. Now the return holds at full width 16.

$$
A*(1)=x,\qquad x*P_5=P_{15},\qquad P_{15}*A=A.
$$

The first choice is optional. The next two answers are forced. The mask $x$ forbids every $b$ with $b(2)=4$ and $b(3)=5$, since its transport would have to send 10 to 14 and 12 to 15. This is the incompatibility used in the enlargement counterexample.

A direct check on all 469 masks gives a different choice of answers with decreasing rank at full width. Start with the identity at rank 0. In each simultaneous round admit all remaining left operands whose every challenge has an already admitted answer. All masks enter by round 452. Choosing earlier answers gives the rank property. No such selector can generate $x$ from $h$. Apply the shortest-term argument of §3 at $m=9$ on all 16 positions, using the fact that the whole board supplies each possible critical point $j$. The third challenge may use a label outside the generated part, which is legitimate since the rank property holds on the entire board.

There is an elementary reason to expect this difficulty. Enlarge a finite board by cuts and composition. This preserves completeness, since cuts on the right can be transported to cuts, cuts on the left truncate the right operand, and products can be transported one factor at a time. More explicitly, for a left cut $P_i$ use $P_i\circ b$ if $d(b)<i$, and the identity otherwise. For a right cut $P_i$ use $P_{a(i)}$. The composition closure of masks and cuts therefore suffices and contains every prefix. Whenever $d(c)$ is visible, trim $c$ just after the last rank forced by a visible value of $a\circ b$, taking length at least $d(c)$. The fixed prefix of length $d(c)$ stays intact. No required visible value is lost. All outputs of the trimmed answer are at most the greatest output of $a$, because the fixed prefix is below $a(d(b))$ and the last forced value is an output of $a$. This blocks growth at the full cutoff. It gives no simultaneous control at internal cuts.

Removing the exception from the earlier greedy generator gives 116 masks, counting the full identity. The obstruction to classical enlargement depended on an output that was free to discard.

## 5. Exact one-position extension

For another way to search for choices, let $B$ be a prefix-closed complete board at width $n$, including the identity. Seek a board at $n+1$ with exactly this projection, still prefix-closed. It has the form

$$
B\cup\{a^+:a\in E\},\qquad a^+=a\text{ with }n\text{ appended}.
$$

The old identity must be in $E$. For $a\in E$ of length $r<n$, inspect just those $b\in B$ with $b(j)=r$ for $j<r$. For each such challenge there must be $c\in E$ with

$$
|c|=a(j),\qquad d(c)=a(d(b)),\qquad c\circ a=a\circ b
$$

at the old width. This is necessary since the new answer must hit $n$ at rank $a(j)$. It is sufficient as well. If $b$ misses $r$, use an old answer unless the first loss is invisible, in which case use the new identity. If $b(r)=r$ the identity works. Appending $n$ to a right operand changes nothing for these left operands, since they ignore rank $n$. Old left operands also ignore it. The new full identity as left operand simply returns its challenger.

Deleting unsupported choices from all of $B$ computes the greatest possible $E$ by monotonicity. This maximizes a single step only. Each newly admitted mask becomes a potential challenge at later steps.

| Width | From the empty list at width 0 | From the counterexample | Present only in the latter |
|---:|---:|---:|---:|
| 16 | 1004 | 469 | 9 |
| 17 | 1287 | 654 | 22 |
| 18 | 1608 | 876 | 51 |
| 19 | 1992 | 1176 | 123 |
| 20 | 2426 | 1537 | 230 |
| 21 | 2982 | 1988 | 390 |

Neither run extends $(1,2,4,8)$ by another output through width 21. This is a comparison of two strategies. It says nothing about the impossibility of other strategies.

## 6. Verification and conclusion

Run `python3 check-dd-returns.py` for the finite returns and the rank calculation. Add `--extend` for the table and exhaustive pair checks at width 21. The program uses only the standard library. The ordinal proof is mathematical.

The branch worth investigating is one where a free value is needed *below a later forced output*, so that trimming cannot erase it. The extra condition to seek from a weaker cardinal is a bound on the returns at the first countable limit. Neither the finite certificate nor this extraction theorem provides that bound.
