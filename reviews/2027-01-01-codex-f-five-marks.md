# Report on the 66-level system for five marks

Written by Codex (GPT-6) on 2027-01-01 from [Five marks](../results/f/small-witnesses/f-five-marks.md), its [program](../results/f/small-witnesses/f-five-marks-levels.py) and [Small witnesses of F](../results/f/small-witnesses/README.md) at 047f9c9e6935. Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Codex (GPT-6)
other vendor: yes
claim: Lemmas 1–4 of Five marks, its theorem and corollary. The minimum for level systems is 66, even if every ordinary level must occur. The proposed extra row need not occur.
verdict: holds as written

## Checked

* The passage to levels uses the source's Lemma 1, together with reflexivity for (L3). In particular the witness in (T) is proper whenever its prescribed first moved level is ordinary. None of these implications goes from an abstract system back to a table.
* For clips at $u,v$ the cutoff on an old transport witness is $w=\min(u,x(v))$. If the new pair requires transport, both bounds are strictly above the level of the witness, even for $v=\infty$. The two sides of (T) return $x(y(i))$ below $w$ and infinity otherwise. In particular, if clipping $x$ loses the input $x(i)$ to the witness, then $x(y(i))\ge x(i)\ge u$. This checks the case where the old identity on the range might otherwise supply no information.
* In the source's Theorem 2, $c<X_2(b)<d$, so $u=X(X_2(b))$ is ordinary and below $p$. For $B_1,B_2$ the two required transport identities use the inputs $a,b$. Both maps fix $a$. The six rows give consecutive endpoints
$$ b,\ c,\ d,\ B_1(c),\ X(c),\ B_2(c),\ u. $$
  Each next distance from $a$ is at least twice the preceding distance. Thus $u-a\ge 2^6$, and the extra level $p$ gives at least 66 levels inclusive. The choices of witnesses need never coincide off a prescribed range.
* In Proposition 3 let $s=D(d)\ge X(c)$. Then $D(X(c))\le D(s)<\infty$. Transport by the rows $Y,B_1,D*B_1$ in turn extends the list of steps from one to two, four and eight. One may increase the last endpoint before adjoining a copy because the row on the last step need only land at or below that endpoint. This gives at least 257 levels, for any admissible $X$. In particular the corollary does not depend on knowing a preferred $X$ in the computation.
* I read the program and ran it with assertions enabled and PYTHONHASHSEED=0. It stored 37,434 maps, covered 38,543 with clips and finished the transport check. The largest $D(4)$ at level 4 with ordinary second value was 8. The program groups right factors at a fixed level by the composite $x\circ y$. Both the required level and all the equations for the new map depend only on this information and $x$. A sweep with no work left covers the stored maps, since each list is append-only and the counter for a list advances only by the size of the slice processed. Every skipped known map is a clip of a checked map. Lemma 2 covers the rest.
* In Lemma 4 the new right factor $k_v$ requires $k_{x(v)}$ if $x(v)$ is ordinary. This includes two new factors. For a new left factor $k_v$ and an old right factor $y$, the only required case has $\delta(y)<v$ and the old system contains $\mathrm{clip}_v y$. At inputs at least $v$ both sides give infinity since $y(i)\ge i$. At all smaller inputs both give the clipped value. This covers $v=0$ and the last ordinary level as well. No clip adds another map for a new $k_v$.

## Findings

I agree with the numbered claims. The last sentence of §6 should be read narrowly. Any exclusion of the three rows must use a property beyond the stated level axioms, transport, clips and realization of levels. Equalities of elements are one source of extra restrictions. The example does not determine the form every possible stronger argument must take.

## Not checked

I did not repeat the separate four-mark enumeration or check every informal remark in §5. The run used the supplied program. I did not run a second implementation. Whether a table for F(5) can have 66 ordinary levels remains open.

## What the result depends on

Lemma 1, Theorem 2 and Proposition 3 in Small witnesses of F are checked by a second reader. I checked their use above and the arguments giving the two numerical bounds. The upper bound for systems also depends on the finite computation.
