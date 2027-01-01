> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-selection.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Selecting DD answers from fixed-order hugeness

26 December 2026

**Status.** I obtain simultaneous selection on one well-order for tests of large cardinality, with all the selected answers available on either side and with descending ordinal ranks. There is also a version that takes account of points named during the selection. I have not proved DD. The unproved step is keeping a previously selected square correct at points generated *after* its selection.

The application uses $H(2)$ to get arbitrarily many passes on a chain of regular cardinals. For a single ordinary huge embedding the selection argument already works on arbitrary finite portions of the critical sequence. In the latter case I give a sharp warning. With sufficiently many passes one can invalidate **any** proposed simultaneous choice by adding just **one common test input**, chosen after seeing the answers. This sharpens the gap argument in [the fixed-hugeness note, §§2–3](../upper-bound-attempts/DD-fixed-hugeness.md). The regular chain avoids that specific obstruction.

The proof below is a mathematical argument, not a formalization. For the measure convention see [Hu, Definition 14.1 and Proposition 14.2](https://hexagonmath.org/pdf/2612.03816v1#page=39). The selection argument does not use the comparison of LT with reflection.

## 1. Results

Use an ordinal width $s$ with visible positions $[0,s)$ and marker $s$. A mask $A$ has a strictly increasing visible list of length $r\le s$ and is constantly $s$ on $[r,s]$. Set $d(A)$ equal to the first move, default $s$. Call an action proper if it is not the identity. Require every proper action to cross, meaning that some finite iterate takes $d(A)$ to $s$. It then has $r<s$ and fixes no point in $[d(A),s)$. Products apply the right factor first.

An answer $C$ to $A,B$ must satisfy
$$
          d(C)=A(d(B)),\qquad C(A(x))=A(B(x)).                         \tag{1}
$$
In DD the equation is required at every input, the board is finite, every ordered pair has an answer on the board, and a starter moving 0 survives $k$ visible passes for any requested $k$. Shifting the least position is harmless if everything fixes below it.

**Theorem A (simultaneous selection).** Suppose $H(2)$. For every finite $k\ge1$ there are strongly inaccessible cardinals
$$
 \lambda_0<\cdots<\lambda_k,\qquad s=\lambda_k+1,\qquad \mu=\lambda_1
$$
and an action $h$ with first move $\lambda_0$ sending $\lambda_i$ to $\lambda_{i+1}$ for $i<k$. For **every** $X\subseteq s$ of size at most $\mu$ there is one countable family of labels with total actions on this same width, containing $h$ and the identity, and one choice of answer label per ordered pair, such that

* every proper action crosses and every label fixes the points below $\lambda_0$,
* the first-move law is exact, and for each proper left label the answer has strictly smaller ordinal rank, with identity of rank zero,
* the square holds simultaneously whenever at least one of
  $x,A(x),B(x),A(B(x))$ is in $X$, or $A(B(x))=s$, or $B(x)=x$,
* there is also an inverse equation. At every $v\in X$ with $A(v)<s$, writing $F^-(u)$ for the first input where $F$ reaches or exceeds $u$, we have
  $$
          C^-(A(v))=A(B^-(v)),\qquad
          A(v)\in\operatorname{ran} C\ \Longleftrightarrow\ v\in\operatorname{ran} B .
  $$
  The same can be required if $A(v)\in X$.

**A consequence for future inputs.** For any protected $v$ as in the last clause, and **every** $x\le s$, even one not yet named,
$$
               C(A(x))\ge A(v)\quad\Longleftrightarrow\quad A(B(x))\ge A(v).
$$
Indeed the left condition is $A(x)\ge A(B^-(v))$. If $A(x)<s$ it is equivalent to $x\ge B^-(v)$ by strict increase before saturation. If $A(x)=s$ both sides hold. So a future discrepancy must stay within a single interval determined by the protected cutoffs $A(v)$. Full equality at a new point need not follow from these comparisons.

One can even start with a countable monoid of actual actions whose restrictions to the $k+1$ orbit points and the marker realize **every mask on those points**, including the starter shift. This connects the construction to the whole-monoid test in the preceding minima investigation. Products here are genuine compositions at all positions. The representatives need not form a multiplicative section of restriction.

Repeated actions can have different labels. The quantifier on $X$ comes before the choice of family. This is distinct from the old result giving an answer to one supplied finite list and from having complete boards at varying finite widths for finitely many rounds.

**Theorem B (tests chosen during play).** On the same width one can start with $h,e$ and carry out countably many stages. At each stage one may specify up to $\mu$ positions to inspect and ask for answers to all pairs of existing labels, including repeat requests. Previously reported values never change. New answers are available at the next stage. Each new answer satisfies the same guarantees as in Theorem A for the union of the positions requested so far. The ranks of existing labels never increase. One may inspect the positions and answers before making the next requests.

In particular, include all earlier first moves at every stage and repeat every pair. On the order of generated first moves with the marker, we obtain a single countable ranked family with answers on every finite list. Indeed the list can be selected *after* the final family is given. Every one of its inputs was named by some finite stage. The inverse assertions refer to the ambient order. Restriction to first moves uses only the forward equations. A late answer in the same family works. Section 6 specifies when this already gives finite DD.

## 2. Partial records of an action

We need two kinds of observations. A value observation specifies $A(x)=y$. A cut observation at $v\le s$ specifies
$$
                     A^-(v)=\min\{x\le s:A(x)\ge v\}.
$$
This is an input, including the possibility of the marker. It can be queried even when there is no hit at $v$. In particular $A^-(s)$ is the length. Cut observations will let us protect inputs selected by an output condition.

For each infinite cardinal $\nu$ use records of size at most $\nu$. A record at $s$ consists of the following data.

* It specifies the length, first move and the entire finite crossing orbit ending with the marker. The identity is a separate record, with all evaluations understood.
* It specifies at most $\nu$ value and cut observations. It includes the explicit orbit evaluations. A record must be realizable by a total action as above.

Extensions add observations and preserve all old data. Say that a set of records is **extendible** if each of its members can be extended in the set to explicitly record any prescribed list of at most $\nu$ value inputs and cut arguments. No union condition on infinite chains is imposed.

Realizability is absolute between transitive models with the same ordinals containing the record. For clarity, run through $x<r$, fixing the required initial segment. Each cut $A^-(v)=t$ imposes $A(x)<v$ for $x<t$ and $A(x)\ge v$ otherwise. Choose the least visible output above all preceding values satisfying the local conditions, including any prescribed value and strict motion past the first move. At a limit this uses the supremum of the successors of previous outputs. Check the saturated tail and orbit data too. If a realization exists, this recursion stays below or equal to it pointwise. Thus existence of a total completion does not require agreement on arbitrary subsets of $s$.

For $t<s$ a projection of a record to $t$ must have the clipped first move, preserve recorded values by clipping inputs and outputs, and send each recorded cut at $v\le t$ to the recorded cut at $v$ with its input clipped at $t$. Require explicit observations for these constraints. We make no demand to determine the new length from incomplete data. A restriction of a realizing action shows the syntax is consistent. We will require existence of an *admitted* projection. The identity projects to identity.

## 3. The ranked families

Construct $W_s^\nu$ by induction on $s$. Within each width use all infinite test cardinals through any desired bound. The rules at $\nu$ mention only cardinals $\rho\le\nu$, so enlarging the bound has no effect on the earlier calculation.

Start with the identity at rank zero in every sort. At stage $\beta>0$, in sort $\nu$, take the union of all extendible sets of proper records $p$ satisfying both tests below. The tests apply to each member of the proposed set. Previously admitted records are retained.

1. At every $t<s$, $p$ has a projection in $W_t^\nu$.
2. Let $r$ be the length of $p$. For every infinite $\rho\le\nu$ and every $q\in W_r^\rho$ there is an answer record at width $s$ in sort $\rho$ admitted at a stage strictly below $\beta$. Demand (1) wherever the following data are recorded. If $p$ records $A(d(q))$, prescribe that first move. If $q$ records $B(x)=y$ and $p$ records both $A(x),A(y)$, prescribe the answer's value $A(y)$ at input $A(x)$. Require explicit values there. Likewise, for each recorded cut $B^-(v)=t$ for which $A(v),A(t)$ are recorded and $A(v)<s$, prescribe the explicit cut $C^-(A(v))=A(t)$. In these rules $A(r)=s$ and saturation are understood, and for the identity challenge take the identity answer.

The record $q$ lives at the **shorter** width $r$. This is why the right challenge pool is already determined. Even if $p$ is larger than $q$, there are only $\rho$ many nontrivial prescriptions from explicit values of $q$.

At each stage the largest eligible extendible set exists by union. Equivalently, repeatedly delete from the records satisfying the two tests any record missing an extension for some request, intersecting at limits until stable. Both this inner deletion and outer admission stabilize on sets. Rank means least stage of admission. An admitted proper record can be extended for any one request without raising its rank, by using its admitting set. Iterating this at finite stages is legitimate.

Two details are important.

**Reducing the test cardinal.** If $\rho\le\nu$, deleting observations from a $\nu$-record to leave a $\rho$-sized record with the same basic data preserves admission in sort $\rho$, without increasing rank. To see this, induct on width. Take the set of all such smaller records from an admitting set. It is extendible by first extending the large record, then keeping the old small observations and the requested ones. At a smaller width keep just the required projected observations, using the width induction. The second test for the smaller record is a subset of the tests already made, with exactly the same answer sorts. This last reason is why we included the lower sorts in test 2.

**Absoluteness.** If $M$ is a transitive inner model closed under $\mu$-sequences from $V$, the two calculations agree for *all ordinal widths* in every sort $\nu\le\mu$. The cardinals through $\mu$, the records, and all small requests agree, since records use sets of at most $\mu$ tuples of ordinals. Realizability agrees by §2. Induct on width and the admission stages, and within a stage on the deletion process. Each successor test quantifies over common individual objects. Equality of the surviving elements passes through intersections and unions. This argument does not assume that every collection of records from $V$ belongs to $M$.

## 4. How the embeddings select answers

Let $j:V\to M$ be a set-ultrapower embedding with transitive target closed under $\mu$-sequences. For every $q\in W_r^\nu$, $\nu\le\mu$, there is a record in $W_{j(r)}^\nu$ carrying all the pointwise images of the basic data and observations of $q$. In fact $j(q)$ is admitted internally in sort $j(\nu)$ by elementarity. The pointwise images of the observations form a set of size at most $\nu$ belonging to $M$ by closure. Keep these images, including the crossing orbit, reduce the test cardinal **inside $M$**, then use absoluteness to return to $V$.

This handles $\nu$ even at or above the critical point, when merely writing $j(q)=j\,''q$ would be incorrect. It also permits successive application to *different* embeddings. For a finite composition $g$ of such external ordinal actions one obtains an admitted record on $g(r)$ carrying all the specified $g$-images. No composite elementary embedding between the original universes is assumed.

**Seed lemma.** Suppose the action of $g$ clipped at $s$ crosses, or is identity. Every record of that actual clipped action, of size at most $\mu$, is in the corresponding $W_s^\nu$.

Induct on the clipping width, as every proper prefix also crosses. At a proper width let $r<s$ be the first input with $g(r)\ge s$. Use the extendible set of all records of the clipped $g$ in sort $\nu$. Its projections are admitted by induction. For an arbitrary challenge $q\in W_r^\rho$, use the image construction just proved at $g(r)$, then project to $s$ if necessary. The resulting record has first move $\min(s,g(d(q)))$. At every specified $x\mapsto y$ it sends $g(x)$ to $\min(s,g(y))$, including the case $y=r$. For a recorded cut $B^-(v)=t$ the image record has its cut at $g(v)$ equal to $g(t)$ before projection. If $g(v)<s$, the projected cut is therefore $\min(s,g(t))$, as required. This answers all required prescriptions. These outputs are already in the final calculated family at $s$. Take a stage strictly above their admission ranks over this set of challenges. The proposed extendible set passes both tests there. This proves admission. Moreover, a single rank bound for the seed works independently of the small observations one will later make of it.

**Source of a suitable $g$.** Under $H(2)$, write the critical points of its ultrapower as $\kappa_0,\kappa_1,\kappa_2$. Both inclusion and restriction of the embedding give elementary maps $V_{\kappa_1}\to V_{\kappa_2}$. For inclusion, first use pointwise fixation of $V_{\kappa_0}$ and agreement through $\kappa_1$ to obtain $V_{\kappa_0}\prec V_{\kappa_1}$. Apply the embedding and use agreement through $\kappa_2$. The same agreement justifies the restricted map. Projecting the measure to the first target gives a huge measure with critical point $\kappa_0$ and target $\kappa_1$ in $V_{\kappa_2}$.

Induct on $n$ that $V_{\kappa_1}$ sees an $n$-edge chain of ordinary huge measures starting at $\kappa_0$. Apply the restricted map to get the chain starting at $\kappa_1$ in $V_{\kappa_2}$. Prepend the projected measure and reflect back by elementary inclusion, using parameter $\kappa_0$. The zero case is empty, and the measures in these ranks are genuine. This is the chain argument from the fixed-hugeness note.

Choose such a chain $\lambda_0<\cdots<\lambda_k$ with ultrapowers $j_i$ taking $\lambda_i$ to $\lambda_{i+1}$. Each target is closed through at least $\lambda_1$. A projected measure may use an index set of size at most $\lambda_{i+1}$, since its sets have size $\lambda_i$ in the inaccessible $\lambda_{i+1}$. Every higher inaccessible $\tau$ is fixed by $j_i$. Indeed each $j_i(\alpha)$ for $\alpha<\tau$ has size below $\tau$ by counting representatives, and $j_i$ is continuous at $\tau$. Thus
$$
                       g=j_0\circ\cdots\circ j_{k-1}
$$
sends each $\lambda_i$ to $\lambda_{i+1}$ for $i<k$. The right-hand factors fix the input, and the left-hand factors fix the output. Clip at $\lambda_k+1$ to obtain $h$. This is where a fixed order of hugeness supplies an arbitrary number of genuine passes without making the upper orbit points singular.

### Prescribing all actions on the orbit

Take one extra edge of the chain and write $g_i=j_i\circ\cdots\circ j_{k-1}$ for $i<k$, and $g_k=j_k$. These are suffixes of the original list, with the final extra embedding used by itself. After clipping at $s$, each fixes positions below $\lambda_i$ and has first move $\lambda_i$. On the orbit it acts as the single deletion of index $i$. It sends index $j\ge i$ to its successor, with the marker after the last orbit point. Each nonempty word has first move the minimum of the indices' starting positions, and its orbit from there crosses since on the finite chain it moves every point from that index onward. The clipped product agrees with clipping the external composition because the actions are extensive. Thus the seed lemma applies to **every word**. All words can serve as initial labels, each with its own uniform rank bound. Applying single deletions in increasing order of the omitted positions realizes every mask. The clipped identity is included separately.

If desired close the initial test set under all these words and their inverse cut functions. There are only countably many functions and this preserves the test cardinal. This covers every point generated by the original monoid from the test set. The newly introduced answer labels are the source of the remaining issue.

## 5. Making the choices and retaining them

Here is the response procedure proving Theorems A and B. Keep an extendible record of each chosen proper label in sort $\mu$ and its current rank bound. For each designated seed, including the starter, use its actual values, extending it only by actual observations, with the uniform bound from the seed lemma. Ordinary answers remain separate labels even if their actions happen to agree with a seed. For a finite number of stages of simultaneous work each label can receive one combined request of cardinality at most $\mu$. If a single label occurs on both sides of a challenge, all additions to that label are retained.

For a pair $A,B$ with proper left operand of length $r$, first include the requested positions $X$ and the marker in a test set. Include $A^-(v), B^-(v)$ and $B^-(A^-(v))$ for every $v\in X\cup\{s\}$. Obtain these by successive rounds of cut requests. For increasing saturated actions the last expression equals $(AB)^-(v)$. Each visible output has at most one preimage, and the least saturated input suffices to secure the entire saturated tail. Thus these tests will suffice even for **later** completions of the records.

Also retain as arguments $v$ every member of $X$ and every $A^-(u)$ for $u\in X$. Request $A(v)$ and $B^-(v)$ there, adding $B^-(v)$ to the test inputs. This includes every $v$ with $A(v)\in X$.

Request $B(x)$ on the enlarged test set, and the needed $A(x)$ and $A(B(x))$, as well as $A(d(B))$. These operations take only finitely many extension rounds. Project the right record to width $r$. Where $x<r$, clipping $B(x)$ at $r$ has no effect after $A$. The same holds for its first move. Apply test 2, in sort $\mu$, to introduce a new answer with strictly smaller rank than the bound for $A$. For a designated seed use the projected image record of §4 directly. If $x\ge r$, both composites saturate. If $B(x)=x$ and $x<d(B)$, the first-move law ensures the answer fixes $A(x)$ whenever visible. The marker case is automatic. For the extra cut equation, $A(v)<s$ implies $v<r$, so the projected right cut is $\min(r,B^-(v))$. Applying $A$ gives exactly the required value. At $t=B^-(v)$ we also tested the forward square. If $A(t)=s$ then $C$ does not visibly reach $A(v)$ and $t>v$. Otherwise $C$ first reaches or exceeds $A(v)$ at $A(t)$, with value $A(B(t))$. This equals $A(v)$ exactly when $B(t)=v$. This proves the hit assertion. For identity on the left take the right label itself.

At a stage process all current pairs in parallel by taking the union of their requests at each of the finitely many steps, before choosing the next extensions. There are at most $\mu$ many requests. Repeat for $\omega$ stages, introducing countably many labels in total. For Theorem A use a constant $X$ and retain one answer per pair. For Theorem B retain every trial and use the enlarged input list at each later request.

**A limit detail.** The definition gives no union guarantee at a limit. In general even a sequence of nested, individually realizable partial increasing maps can fail to have a common total completion. For Theorem B, to retain total actions on the original order we use the following extra observation about limits of our records.

### Completing a countable run on the original ordinal

Make the following additional cut requests along the run, for both theorems. Regard a value constraint $A(x)=y<s$ as a lower bound at $x$ and an upper bound $A\,''[0,x+1)\subseteq [0,y+1)$. A cut constraint $A^-(v)=t$ supplies the upper bound $A\,''[0,t)\subseteq[0,v)$ and the lower bound $A(t)\ge v$. Include the visible-range bound $A\,''[0,r)\subseteq[0,s)$. Handle the saturated tail separately and keep the fixed prefix and crossing data. Each upper bound thus has an endpoint $U\le s$.

Whenever a new such endpoint is recorded, write $[0,U)$ as the finite concatenation of additively indecomposable blocks given by Cantor normal form, expanding finite coefficients. Ask for inverse cuts at all block boundaries, including $U$. For every right boundary $V$ of cofinality $\omega$, also ask for cuts at the members of a fixed increasing countable sequence cofinal in $V$. These requests can be made at the next stage. Each stage has capacity for them, and any new endpoints they introduce are treated in turn. They can be kept private to the construction.

Here is the verification for a single label. Take the union of the countably many successive records. On the visible input interval $[0,r)$ choose outputs successively by taking the least ordinal above all previous values and at least all applicable lower bounds. Make lower bounds at an input apply automatically at all later inputs. Include $A(d)\ge d+1$ when $d<r$. Below $d$ this gives the identity, since each finite stage was realizable. It suffices to prove that the recursion respects every upper bound.

Fix an upper bound with endpoint $U$. Write its block boundaries as $0=V_0<\cdots<V_m=U$, and the recorded cuts as $b_i=A^-(V_i)$. The required input interval lies below $b_m$ since a stage recording both facts was realizable. For each $i$ the order type of $[b_i,b_{i+1})$ is at most the length $\omega^\eta$ of $[V_i,V_{i+1})$, again by finite-stage realizability.

For $x\in[b_i,b_{i+1})$ all lower bounds at or before $x$ have a common weak upper bound $w<V_{i+1}$, which we can take at least $V_i$. Each finite stage after recording $b_{i+1}$ has such a bound, by realizing that stage. For successor $V_{i+1}$ or cofinality greater than $\omega$ this suffices. In the remaining case, some recorded cut at a member of the cofinal sequence has index greater than $x$. Otherwise the stage containing the countable batch of cuts would force $A(x)\ge V_{i+1}$, contradicting that stage's realizability. This gives the required bound even for all later observations.

Inducting across blocks, all earlier blocks have outputs below $V_i$. The greedy recursion through $x$ in the current block is bounded above at $x$ by
$$
                        w+\operatorname{otp}[b_i,x).
$$
This is below $V_{i+1}$ by additive indecomposability of the block length, also when that length is 1. This verifies the upper bound. A zero endpoint has empty required interval. Thus all the observations, first moves and crossing orbits are simultaneously realized. We need no assertion that the union belongs to an admitting set or permits new requests after stage $\omega$.

Taking these total completions preserves all reported squares on their promised tests. Keep each designated seed exactly as it was, using its original total realization. For ranks use the bounds at introduction. An ordinary answer was introduced at a smaller rank than the current rank of the left record, which is no greater than its rank at introduction. For each designated seed use the uniform strict bound in §4. This proves both theorems.

## 6. How close this comes to finite selection

Take the run of Theorem B with every pair replayed at each later stage. Include the earlier first moves as requests, and let $C$ consist of all visible first moves in the run. This set is countable. For every label $A$ and $x=d(B)\in C$, a response to $A,B$ has first move $A(x)$, so $C$ with its marker is invariant. The actions restrict to this order, retaining first moves, crossing and all starter passes. For any finite subset of $C$, any pair of labels has a single lower-rank response on that subset, since a late request includes all those points. The identity on the left is handled separately.

**Sufficient condition.** If one can arrange that every proper label has only finitely many moved visible inputs on $C$, then there is a finite DD witness for the requested $k$. In particular it would suffice to get $\operatorname{otp}(C)\le\omega\cdot2$.

Here is the extraction argument, adapted from [§5 of the fixed-hugeness note](../upper-bound-attempts/DD-fixed-hugeness.md). Renumber $C$ in order and split it into blocks starting at multiples of $\omega$. For a left label $A$ starting in the block at $v$, only finitely many inputs at or above $v$ have visible $A$-value. For a right label $B$ starting in that block, ask for one answer on those inputs. The fixed part below $v$ and the saturated part need no further tests. Only finitely many different demands occur, since $A(d(B))$ and all the values $A(B(x))$ in these tests lie in a fixed finite set. Choose one lower-rank representative per realized demand, which works for every right label with that demand.

Start at $h$ and follow this finite list of children at each proper node. The tree is well founded by rank descent, hence finite. For two resulting generators starting in different blocks, if $A$ starts earlier it saturates by the start of the later block and $AB=A$. Use the identity as answer. If $B$ starts earlier, $BA=B$, and $AB$ itself answers the pair. Close the generators under composition. Transport through a word on the left successively, and answer a word on the right by multiplying the individual answers, using $d(AB)=\min(d(A),d(B))$. Now retain just generator first moves, all generator moved visible outputs and the marker. These finitely many positions are invariant and preserve first moves of products. This gives the finite complete board.

For the stated bound on order type there is an endpoint detail. Here $C$ contains its greatest point $\lambda_k=h^k(\lambda_0)$, so if its order type is at most $\omega\cdot2$, it is finite or of the form $\omega+n$ for **finite** $n$. From the first block crossing forces entry into the finite last part or saturation by some finite input. Only finitely many visible inputs can follow that entry. For an arbitrary ranked system one should first clip just past the requested starter iterate. In particular, on an order of type exactly $\omega\cdot2$ the inference “every visible input is finite, therefore there are finitely many” in the earlier Corollary 6 proof needs this repair. The action $i\mapsto\omega+i$ for finite $i$, saturated thereafter, shows the issue. Clipping preserves the conclusion of that corollary.

There is a concrete diagnostic for an unsuccessful run here. If it has no such extraction, there must be a proper label with infinitely many moved visible inputs among the generated first moves. In particular there must be **two successive infinite intervals** before or up to the last visible position. The bound on the order alone is only sufficient. The actual finite-support condition can work on much longer orders.

## 7. Why a single embedding cannot simply keep its old answers

The seed argument applies also to a single ordinary huge ultrapower $j$ with critical point $\kappa$ and target $\lambda=j(\kappa)$. Put $c_i=j^i(\kappa)$ and clip at $c_k+1$ for any $k$. Here $\mu=\lambda$ works. In fact if $k\ge4$, **any fixed family of the following few answers, correct on the orbit, fails on a common additional input**. The obstruction applies if the positions contain a cofinal subset of $c_2$ in addition to the orbit, in particular on the full width.

Write $h$ for this clipped $j$. Choose
$$
 R_0=h,\qquad R_i=h\triangleright R_{i-1},\qquad
 C_i=R_i\triangleright h\qquad(1\le i\le2).
$$
Assume the first moves and the displayed squares on the orbit, including the positions through $c_4$. Then $R_i$ starts at $c_i$, $R_i(c_2)=c_3$, and $C_i(c_3)=c_4$. For each $i$ the two squares at a common input $x$ require
$$
                          C_i(R_i(x))=h(R_{i-1}(x)).                 \tag{2}
$$

The index set of the projected huge measure has size at most $\lambda$. Closure implies $\operatorname{cf}^V(c_2)>\lambda$, since a shorter cofinal sequence would belong to the target, where $c_2$ is regular. The ultrapower is continuous at any ordinal of cofinality greater than $\lambda$ by boundedness of the ranges of representatives there. Strict increase and continuity preserve that cofinality. Thus $h$ is continuous at $c_2$ and $c_3$.

Set $t_2=c_2$. In reverse order for $i=2,1$ choose $t_{i-1}<c_3$ with
$$
                         h(t_{i-1})\ge C_i(t_i).
$$
This is possible since $C_i(t_i)<c_4$ and $h$ is cofinal from below at $c_3$. Choose $x_0<c_2$ with $h(x_0)\ge t_0$. For any $x_0\le x<c_2$, if both equations (2) held, strict increase would give first $R_1(x)\ge t_1$ and then $R_2(x)\ge t_2=c_2$. Yet $R_2$ fixes $x$.

Thus every input on a final interval below $c_2$ defeats at least one of the four prescribed squares. Even more, some fixed equation (2) fails throughout a final interval. If $R_1$ never reaches $t_1$ there, use the first. Otherwise use the second from its first such hit onwards. On a sparse order the argument uses the same inequalities for the retained inputs, with the intermediate thresholds taken in the ambient order. For the latter observation about a fixed equation one can equally use any retained hit of $t_1$ or above.

There is no contradiction with Theorems A and B. Every preannounced test set of size at most $\lambda$ is bounded below $c_2$ on this interval. The next trial can give different labels. Replacing this one embedding by the chain of §4 removes this argument since $h\,''\lambda_i$ is bounded below $\lambda_{i+1}$ by regularity. It does not itself give a coherent final choice.

## 8. Remaining step

What the fixed-order hypothesis buys is a common well-order, a fixed starter and test capacity, and an actual way of responding to requests about previously selected labels without changing their observed values. These are compatible commitments about individual maps. For each ordered pair we can also keep a succession of answers covering progressively more of the generated points.

What is missing is either a way to thin the generated first moves enough for §6, or a different rule that keeps one answer per pair correct at all later first moves and supplies finite extraction. A new first move is $A(d(B))$. Its value can depend on an action chosen after an earlier square was committed. Recording that first move at the next stage protects subsequent trials but cannot retroactively protect the old square. The single-embedding calculation shows why this distinction matters even at one new argument. I do not obtain $H(2)\Rightarrow\mathrm{DD}$ or a strict comparison with LT.
