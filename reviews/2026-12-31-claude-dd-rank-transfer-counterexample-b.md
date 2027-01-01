# Report: A counterexample to rank transfer for DD

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/orbits-and-extraction/DD-transfer.md` and `check-DD-transfer.py` in the same folder, at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes
claim: ZFC proves that there is a countable ranked monoid of masks with all the simultaneous transport laws in which a failure to fix projected replies does not pass to an answer or to any row of lower rank, while every finite subset lies in a finite submonoid solving all ordinary DD squares
verdict: holds as written

No error and no gap. Three minor points of wording. This request did not allow changes to a status, so the `Status:` and `Report:` lines of the result are untouched.

## The claim as I understood it

A mask on an ordinal with last point $s$ is a strictly increasing list of points below $s$, followed by $s$ forever. Masks compose as maps. Take a monoid $M$ of masks that contains all cuts, with an ordinal rank on its members.

The hypothesis is law (1) of the note. For every proper $L\in M$ and every finite submonoid $N$ there is a unital homomorphism $T:N\to M$. Its images have rank below $L$. It carries first differences by $L$, and it satisfies the forward and the inverse square law at every input.

Let $L$ start below $\omega$ and let $q$ be the first input that $L$ sends to $\omega$ or beyond. The part of $T(B)$ below $\omega$ depends only on the part of $B$ below $q$. Call $L$ obstructed if these finitely many low parts cannot be chosen once so that they work for every finite $N$.

The transfer lemma would say that an obstruction at $L$ passes to one of its answers, or at least to some row of lower rank. The claim is that this is false, by an explicit countable $M$ on $\omega^2+\omega+2$ points:

- the starter $A$ has orbit $0\to3\to\omega\to\omega^2+\omega\to s$ and is obstructed;
- so is $A'=P_dA$, where $d=\omega^2+\omega$;
- no other row is obstructed, and every answer in these two rows has one transport that works for the whole monoid;
- any finite set of masks of $M$ lies in a finite submonoid of $M$ that answers all its own ordinary DD squares.

The claim is about abstract monoids with law (1). It does not say that the monoids built from a 2-huge cardinal behave like this. It does not refute "a fixed order of hugeness implies DD", and the note says so.

## What I read

- In full: `DD-transfer.md`, `check-DD-transfer.py`, `principles/dd.md`.
- In `DD-simultaneous.md`: §1 (the theorem whose conclusion is law (1)) and the part of §5 on agreement between rounds. I read its §§2 to 4 only to see what is claimed. I did not check that proof.
- In `DD-drift.md`: the setup and §5. In the folder's `README.md` and `ROUTES.md`: the passages on rank transfer.

The counterexample is self-contained. It uses none of these other drafts as a premise. They only say why law (1) is the right hypothesis.

I read no earlier report on this claim.

## Checked

**The obstruction (§2).** Let $Y$ answer $A,B_n$ with $B_n=(2,n)$, tested at 0 and 1. Then $\delta Y=3$, $Y(3)=6$ and $Y(5)=A(n)<d$. Every letter of a word for $Y$ fixes 0, 1, 2. The letter that moves 3 must be some $D_{m,t}=(0,1,2,6,t,A(m))$ with $m\le t$. Nothing but a cut can follow it. So $m=n$ and $Y(4)=t\ge n$. The first-difference law moves this value to $T((2))(4)$, because $(2)$ and $B_n$ first differ at $n$ and $A(n)>\omega$. The same holds for $A'$. Ranks are not used.

**The transports (§3).** I checked the block rule for each kind of left generator: short low lists, the three long masks, and high lists.

- All natural arrows of words come from table (7), which is closed under composition.
- The exceptions (8) for $A$ agree on both composites $0\to2\to6$ and $0\to3\to6$: the extra input goes to $E(t)$ each time.
- The source blocks fit in the target blocks for $A$, $E$ and $F$. For $E$ the tripled offset on $2\to6$ is what makes the image equal to $F$.
- The gap below $d$ in rows $E$ and $F$ is handled consistently, and row $A$ has no such gap.
- For a high left mask against a low right mask, $HGH=HG$ holds because $G$ sends $\omega$ to $d$ or $s$ and $H$ has at most 13 high entries.

**The table of §4.** I recomputed all 27 entries by hand from the block rule. They are right.

**The type computation (§5).** I read the program line by line and ran it. It gives 60 types, 3,600 pairs, 315 dependencies and the printed layers. I looked for places where a tag for an unknown value is used as if it were the value. There is none: a tag used as an index always lies outside the list, block widths are computed only between exact values, and the constrained type $D$ arises only from $A$ against $B_n$.

**Words, cuts and ranks (§6).** Composition through the letters of the left word gives images of degree below that of its outermost letter. Clipping at $v$ and replacing $P_v$ by the identity keeps multiplication, first differences and both square laws. The order by least width and then by least degree gives a strict descent for actual masks, left cuts included.

**All other rows are unobstructed (§7).** An answer to $A$ or $A'$ starts at 3 or later, so no word for it contains $A$. A left mask of finite length has a global transport through its finitely many projections. A word that contains $A$ has finite length or equals $A$ or $A'$.

**Finite extraction (§8).** With one parameter $t$ above all natural entries, no new natural entry exceeds $t$. New high entries come from the left letter or from a fixed finite set, and each such step lowers the degree. So the closure is finite. Closing under right words, left words and cuts then gives all answers. Restriction to the set of first moves preserves the squares and the orbit of $A$.

**The remarks of §9** on families generated from one starter: I checked the gap argument and the formula for clipped pairs. Both are right.

**An independent computation.** I wrote my own small program. It represents ordinals below $\omega^2+\omega+2$ as triples and applies the block rule of §3 directly as a function. It uses only the list of types and their layers from the writer's program. In each of four random runs:

- every non-cut image for 2 instances of each left type, against instances of every right type, was an instance of a listed type in a strictly lower layer (2,476 images in a run), with the restriction on $D_{n,t}$ tested;
- for 7,200 pairs of random right words, multiplication, the first-difference law, and the forward and inverse laws held at all sampled points;
- among products of two or three generators, each of the more than 6,500 that satisfied the conditions of (4) had $Y(4)$ finite and at least $n$.

Early runs reported failures of the first-difference law. Their sample did not contain the images of the sample points under the left mask. With those points added, the same random seeds pass.

## Not checked

- The proof in `DD-simultaneous.md` that a 2-huge cardinal gives a monoid with law (1). The claim does not use it.
- Whether any earlier text states the transfer lemma in a stronger or weaker form than the one above.
- My program tests sampled values. The statement for all parameters rests on the arguments of §§3 to 8, which I checked by reading.
- I looked up no published theorem. The argument cites none.

## Findings

Errors: 0. Gaps: 0. Minor points: 3.

1. Place: §1, "Exactly what fails", with §7.
   Problem (minor): the transfer lemma is never written down as one statement. The reader must collect it from §1, §7 and the folder's README. "Obstructed" is defined only for rows that start below $\omega$. It should also be said that ranks are well-ordered. So if any row is obstructed, one of least rank is, and descent to lower rank fails there. The version "to some row of lower rank" is therefore refuted by the obstruction alone. The work in §7 is needed for the version "to an answer" and to identify the least row.
   Repair: state the lemma in both versions and add this remark.
2. Place: §2, the two facts and "Until 3 is moved the only possible letters are cuts and masks fixing all natural numbers, by the verified facts".
   Problem (minor): this also needs that no non-cut generator fixes 0, 1, 2, 3 and then moves a natural number. The two displayed facts do not say so.
   Repair: add it as a third fact. It is visible in the printed list: every low type that begins 0, 1, 2 moves 3.
3. Place: §7, the global transport for a left mask of finite length $r$.
   Problem (minor): "This works because $P_r$ maps to identity" gives no reason.
   Repair: $P_r$ and the identity first differ at $r$, and $L(r)=s$, so the first-difference law gives $T(P_r)=1$.

## Verdict

**holds as written**

## Confidence

High, about 96 percent. The likeliest place for a missed error is the soundness of the type computation in §5, where one tag stands for many values. My own computation tests exactly this on random values. What would change my mind: an instance of two listed types whose image under the block rule is not a listed type of lower layer, or a source that states the transfer lemma with a further hypothesis that this monoid fails.

## What the result depends on

Nothing in this repository as a premise. Its motivation is the theorem of [DD-simultaneous.md](../results/delayed-deletion/orbits-and-extraction/DD-simultaneous.md) (draft).
