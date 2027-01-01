# Report: Delayed deletion, gaps in powers and the cost of Silver parameters

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/upper-bound-attempts/DD-factor-gaps.md` at commit 4a9622ee2520. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes
claim: if a finite-test family for Delayed Deletion has a starter induced by a map of Silver indiscernibles and a finite set of active points definable over L from the whole orbit, ordinals below the third orbit point and later indiscernibles, then it makes at most two passes; if further indiscernibles may be named and the maps preserve L-regular cardinals, at least B(k)-1-k extra ones are needed for k passes, which outgrows every polynomial
verdict: holds as written

No error, no gap, four minor points. The `Status:` and `Report:` lines of the result are untouched.

## The claim as I understood it

The setting assumes that $0^\#$ exists. Positions are all ordinals from $u_0$ up to a marker $s$. A starter $h$ is the clipped action of an elementary $H:L\to L$ that comes from an increasing map of Silver indiscernibles. Its visible orbit $u_0<u_1<\dots<u_k<s$ consists of Silver indiscernibles, and $u_0$ is its critical point. A family of masks contains $h$ and answers every pair on every finite list of inputs, with the first-move equation exact.

Let $X$ be $u_0$, $u_1$, $s$ and all visible values $a(u_1)$ of maps $a$ that first move $u_1$. Keep the maps whose first move and whose value at $u_0$ lie in $X$. Let $M$ be the points of $X$ that a kept map moves to a visible point. An earlier note shows that a finite $M$, with ranks, would give a finite board. The hope was to make $M$ finite by naming a few indiscernibles.

The claim has two parts, both for finite $M$.

1. If $M$ is definable over $L$ from the orbit, ordinals below $u_2$ and indiscernibles above $u_k$, then $k\le2$. The other masks are arbitrary.
2. Suppose the kept maps send $L$-regular cardinals to $L$-regular cardinals where visible. If more indiscernibles may be named, at least $B(k)-1-k$ of them lie strictly between orbit points. Here $B(0)=1$ and $B(n)=B(n-1)+B(\lfloor(n-1)/2\rfloor)$.

This refutes one method of proof. It does not refute DD, and it does not refute every use of $0^\#$. The note says so.

## Checked

I went through every step of sections 1 to 6 by hand.

**Closure facts (section 1).** I rederived that kept maps preserve $X$, that answers to kept maps are kept when $u_0$ is tested, and that the monoid of kept maps still passes finite tests. The lists of test points are the right ones: $x$ and $b_2(x)$ for a product on the right, the image of the list under the rightmost generator for a product on the left. So the later sections do not depend on the earlier note for these facts.

**Factor lemma (section 2).** With $ab=h^r$ on $E$ and $d(a)=p$, the answer $e$ to $(a,b)$ gives $e(x)=h^r(x)$ below $p$ and $e(p)<e(a(p))=h^r(p)$. The answer $v$ to $(e,a)$ has $d(v)=e(p)$, $ve=h^r$ on $E$ and $v(e(p))=h^r(p)$. The sets of possible $q$ shrink as $E$ grows and lie in the finite set $M$, so one $q$ serves every $E$. The order of quantifiers is right: $a,b,e,v$ may vary with $E$, while $q$ does not. This is exactly what part 3 and the definition of $D_r$ need.

**The tree (section 3).** I checked the exponents, the remaining distances, the leaf count $B(\lfloor d/r\rfloor)$, inequality (5), the distinctness of the leaves, and activity by the last left turn. The sum telescopes to $B(k)-1$. The induction for growth beyond every polynomial is correct.

**Facts about indiscernibles (section 4).**

- *Support.* The two shifts agree on all parameters, and one moves $x$ while the other fixes it. This also covers a member of a finite definable set, by its index in the set.
- *Moving upper parameters.* This uses that an increasing index map that is the identity below the index of $I$ induces a map that fixes every ordinal below $I$. That is the standard remarkability property. The required index map exists because the range of the index map of $H^r$ is unbounded.
- *Cofinality.* The supremum is taken in $L$ for one fixed term, over fewer than $J(p)$ many tuples. It is definable from parameters in the range of $J$, so it has the form $J(x)$ with $x<p$. For $p$ regular in $L$ and not Silver, the bound $J(p)<I'$ follows from the support fact, and $\beta=I+1<p$ works.
- *Separation.* I checked both cases, and the case $J=H^0$, where it is trivial.

**First part of the theorem.** Apply the lemma at $p=u_1$, $r=2$. This gives $q\in M$ with $u_2<\sigma(q)\le q<u_3$, where $\sigma(q)$ is the greatest indiscernible at most $q$. No allowed parameter equals $\sigma(q)$. Each is an ordinal below it or an indiscernible above it. That contradicts support. Regularity of the other maps is not used here.

**Second part.** Every node is $L$-regular, and a node that splits is a discontinuity of a power of $H$, so it is Silver. Separation at the right child then gives $\sigma(v)<\sigma(w)$ for a left leaf $v$ and a right leaf $w$. Separation at the root gives $\sigma(w)>u_{j-1}$. Only the intervals with $j\ge3$ contribute, so ordinals below $u_2$ do no harm. The total is $B(k)-1-k$. The variants for definable $J_y$, finite or infinite, also follow, with $k-1$ in place of $k$ in the infinite case.

**Clipping.** All compared values are at most $u_k<s$, so $h$ and $H$ agree on them.

**Sections 5 and 6.** I checked the criterion (6) in both directions, the contradiction from four challenges at width 12 and more, the closure of a finite complete board under products, the displacement construction, and every line of the proof of (9), including the case $i>0$. The theorem of section 4 does not use these sections.

**Small computations, with my own scripts.** I did not run the appendix.

- The table of $B(k)$ and $B(k)-1-k$ is correct in all eight rows.
- Criterion (6) agrees with brute force over all pairs at widths 1 to 7.
- The factor lemma holds at every applicable point, for $r\le3$, on four complete boards. They are the 26-mask board at widths 5, 6 and 7, and a 116-mask board of width 9 from the starter $(1,2,4,8)$. Each board contains all products of its members.
- The four challenges of section 5 can be met at widths 8 to 11 and not at width 12, with arbitrary answers. With shortest answers they fail at widths 12 to 14, and there are three choices at width 11, as the note says.

## Not checked

- The cited pages were not read. These are Martin's book, section 3.4, and Goldberg's answer of 2018, which I could not open. I took the basic theory of $0^\#$ from memory: closedness of the class, Skolem generation, remarkability, regularity in $L$, induced maps. The note proves directly the discontinuity result that it needs, so Goldberg's answer is not a premise.
- `DD-terminal-intervals.md`: I read sections 1 to 5 and the start of section 6. I did not check its Theorem 1, that finite $M$ with ranks gives a finite board. It explains why finiteness of $M$ is wanted. The theorem under review does not use it.
- I did not open `DD-fixed-hugeness.md` or `DD-fixed-starter.md`. The note under review does not need them for its proof.
- I did not check the pair count at width 10 or the widths above 14 in the appendix.

## Findings

All four are minor.

1. Place: section 4, statement of the theorem, and the Scope paragraph.
   Problem (minor): the marker $s$ is not among the allowed parameters unless it is Silver or definable from them. A definition of $M$ may well mention $s$. An ordinal $s$ above $u_k$ that is not Silver could code an indiscernible between $u_2$ and $u_3$, for example $s=u_k+\xi$ with $\xi$ such an indiscernible. The Scope paragraph excludes coding by a single ordinal in general, but does not say that the marker is a case of it.
   Repair: add that $s$ counts as a parameter, and that the theorem covers it when it is Silver or definable from the listed parameters.
2. Place: the Status paragraph at the top, second to fourth sentences.
   Problem (minor): it says that the obstruction at three passes holds for arbitrary skips, and does not say there that $M$ must be definable over $L$ from the named parameters. Finiteness of $M$ alone is contradicted only for the shift through consecutive indiscernibles. The theorem itself is stated correctly.
   Repair: add "when the set of active points is finite and definable over $L$ from these parameters". A page that quotes the result should keep this condition.
3. Place: section 4, fact 2.
   Problem (minor): the introduction to the facts states only for tail shifts that ordinals below the first moved indiscernible are fixed. Fact 2 uses this for any increasing index map that is the identity below a given index. It is true, by remarkability.
   Repair: state the general form once.
4. Place: section 4, fact 2, last sentence.
   Problem (minor): the condition that $\sigma(z)$ is at least $H^r(u_0)$ is not needed for the conclusion, and the later steps do not use it there.
   Repair: drop it.

## Confidence

About 96 percent that both parts of the theorem are true as stated and that the argument proves them. The steps that carry the most weight are the intersection over all finite lists $E$ in the factor lemma and the cofinality step at regular cardinals. A concrete fault in either would change the verdict. So would a reading of "definable over $L$" that lets the marker or another ordinal above $u_2$ in as a free parameter. In that reading the support argument no longer applies.

## What the result depends on

- No other result in this repository is a premise of the theorem. The closure facts quoted from `DD-terminal-intervals.md` (draft) are proved again in section 1.
- Its use as an obstruction to a method rests on that note's Theorem 1 (draft), which says what a finite $M$ would have given.
- The existence of $0^\#$ and its standard theory, which is published.
