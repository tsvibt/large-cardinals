> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/RECORD-CLOSURES.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md). The delayed-reading route proposed here was not used; [ONE-PAIR.md](ONE-PAIR.md) calls it unnecessary for its step (1).

# Recording a relation at a prescribed cell

27 December 2026 · Proof notes for the lower bound on $F$ · **Unverified draft**

The first reflection target is $\mathrm{PA}\vdash F\to R(Z)$, where $R(Z)$ is uniform arithmetic $\Sigma^0_1$ reflection for Zermelo set theory without Choice. The [checked starting point](CHOICE-FREE.md) gives $\mathrm{PA}\vdash F\to C$ and a conditional reflection theorem [`Rise.lower_z`](Cardinals/Triples/FreeLower.lean) requiring `Rise.Builds false`. The following is a proposed route through one part of that hypothesis. No new Lean theorem is claimed.

**The main simplification to try first** is to define the physical reading of a record as $\neg(KR)$, where $R$ is its positive finite reading and $K$ is command denial at every permitted image. This is an arithmetic predicate on a trial. Keep $R$ itself in the finite label calculus. The advantage is that the first comparison gives the required predicate at the **start** of a trial, even though it produces $R$ only at the **end** of a chain. The converse uses compression and persistence of a finite support. Both steps are conditional on the label laws below.

## What has to hold at the start

Write $\mathsf{Supp}(\phi)$ if some internally finite set $g$ of selected tokens and some bounds $h,l$ have the following property. Every trial of height at least $h$ with at least $l$ edges left that fits $g$ satisfies $\phi$ at its current column. The bounds and tokens may depend on both later arguments. A proof that every long trial eventually reaches $R$ does not by itself give $\mathsf{Supp}(R)$. For example, allow starts in either of two states, with the first moving to the second and the second staying there. If all guards accept both states, truth only in the second state is guaranteed after one step but has no support at the start.

Fix a selected record name $z$ at a specified positive cell $c$. For any qualified names $x,y$ whose cells are strictly below $c$, put $u=(x,y)$. Suppress the decoding of the names at each trial. [`Reading.records`](Cardinals/Triples/PhysicalRecord.lean) needs exactly

$$
  \mathsf{Supp}\bigl(\neg(KR)(z,u)\bigr)
       \quad\longleftrightarrow\quad P([x],[y]).
$$

Its lower-cell guards already handle the other inputs. Here $K$ quantifies over images, so $\neg(KR)$ can hold without $R$ at this column. Do not replace one by the other inside a command.

Assume common realizations at arbitrary height and length, stable selected tokens, and supports for the declarations, saved history, qualifications and lower comparisons. Assume also that $P([x],[y])$ supplies a support for the guarded formula sign $B$, and its negation supplies one for $KB$. These are obligations of the signed formula interpretation. The local geometric claims needed are as follows.

1. No sufficiently high trial with $N+1$ edges left and the indicated data starts with both $B$ and $KR$.
2. In the class of configurations used by compression, $KB$ with the retained data excludes $R$ uniformly, including at transported starts. In the notation of [`Premises.abstract_command`](Cardinals/Triples/InternalCommandsCompression.lean), take $A$ to retain $KB$ and the necessary data, and take the premises to be `Premises.unbound R`. Prove `¬Realized A (Premises.unbound R) h m` at suitable bounds for each relevant table and base. Make sure every witness to `Realized` decodes to a configuration covered by the exclusion.

**Forward.** Combine the support of $B$ with the data supports and increase the thresholds to those in (1). Every fitting trial starts with $\neg(KR)$. This direction requires no decision token for $R$.

**Reverse.** Suppose $\mathsf{Supp}(\neg(KR))$ with guard $g$ and thresholds $h_0,l_0$, but $P$ is false. Take a common paired trial fitting $g$, the data and $KB$, of sufficient height and with at least $m+1+l_0$ edges left. Apply `abstract_command` to the first $m+1$ edges using (2). It gives $KR$ at their end. Retain a suffix of that same chain, with the numerical and record arrays unchanged. The remaining trial still fits $g$, meets $h_0,l_0$, and evaluates the extended names as in the command. Its support therefore gives $\neg(KR)$, a contradiction. Only the tokens in $g$ need to persist. The predicate $\neg(KR)$ itself need not persist under advances.

The quantifier over images in (2) matters. A clash proved only at the original start cannot rule out the witness that `Premises.Failure.on_pair` constructs in an image of a shorter chain. If the entire signed predicate must itself be a stable token, keep that token separate from [`Reading.read`](Cardinals/Triples/PhysicalRows.lean), whose structure requires arithmetic definability. Audit the later compiler's atomic truth lemma for agreement on selected names.

## The two finite comparisons

These calculations unpack [the two-copy draft, part 3](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md). Equalities of column coordinates below mean equality of levels. Literal equality of label codes is stronger. Write $O\to V\to T$ for the saved edge and the edge to the current start. The old parameters and $c$ must already be present at $O$. Take the command rank $b=r+1$ high enough for the matrix and the six eligibility coordinates, and height $H\ge b+1$. The source retains the prefixes of $O,V$ through $b$, the old parameters $p$ and the cell $c$.

A reading at $T$ uses a word $W$ fixing below the first eligibility coordinate of $c$, sending $O_0,O_1$ to $T_0,T_1$, and satisfying $WV_b<T_2$. Its command column has prefix $WV$ through $r$ and final coordinate $T_2$. The command denies the existence at an allowed image of two fresh pairs $u_1,u_2$ satisfying

$$
  u\preceq u_1\succeq u_2,\qquad
  H_{\rm low}(u_1),\ H_{\rm low}(u_2),\qquad KB(Wp,u_2).
$$

Only the fresh pairs carry the low qualification premises here. Slot extension to the appropriate time is implicit.

### First comparison — choose the inner action before the failure

Take a chain from $T$ of length $N$ ending at $D$, followed by $D\to F'$. The position-two witness $W$ of $O\to F'$ satisfies

$$
 WV_b<WD_H<WF'_0\le WF'_1\le F'_2 .
$$

This uses separation of $V$ from $D$ and visibility through the upper bound. Form the command column by replacing the last coordinate of the image of $V$ by $F'_2$. If the command fails with outer action $J$, visibility of $JF'_2$ implies visibility of $JWD_H$. Thus $JW$ carries the **entire** $N$-edge chain from $T$ to $D$. No full image of $F'$ is required.

The failure supplies its fresh tuple on a prefix tied to $JWV$ through $r$. Transfer the matrix across the image edge $JWV\to JWT$. At $JWT$ the transported guarded sign is on $JWu$, whereas the matrix starts with $Ju$. The required rollback law is $Wu\preceq u$ at the common extended time because $W$ fixes the lower cells. Transport by $J$ and compose slots to get $JWu\preceq Ju$. Use transitivity, or [`RankTest.Increasing.bind_reverse`](Cardinals/Triples/InternalCommandsSigns.lean) with the antitone matrix, to obtain the comparison with $u_1$. The forbidden pattern is now

$$
 B(JWp,JWu),\qquad JWu\preceq u_1\succeq u_2,\qquad KB(JWp,u_2)
$$

with low qualifications and $N$ edges still available. A uniform exclusion for this pattern rules out failure. Hence $R$ holds at $F'$, contradicting any initial $KR$ by passage along the chain and the identity image. This proves (1) **assuming** the slot, qualification and uniform exclusion laws. The monotonicity lemmas alone do not give that exclusion.

### Second comparison — transport only the surviving prefix

Start with the word $W$ witnessing $R$ at $T$. Let $Q$ be the position-$(b+1)$ witness for $O\to T$ (a local action, unrelated to the finite principle named $Q$). Set $I=Q\triangleright W$, $J=Q\triangleright Q$, $A'=QWO_{\le b}$ and $C'=QWV_{\le b}$. The key estimate is

$$
 C'_b<QT_2\le QT_b\le T_{b+1}.
$$

It keeps the raised endpoint of the command visible under $Q$. It also lets us map the truncated edge $O\to V$ to $A'\to C'$. The transport laws give $IQ=QW$ and $JQ=QQ$. As $QO_i=T_i$ through $b$, action $I$ sends $T$ to $A'$ through $b$. Both $Q$ and $J$ send $T$ to $A'$ through position one. Moreover $J$ fixes below $T_0$.

Move $KB(p,u)$ by $I$ and pass it along $A'\to C'$. The parameters there agree with the command's parameters because $Q$ fixes below $O_0$, so its action on the old parameters is extension, and $I(Qp)=Q(Wp)$. Prove this using slot composition at the **same final time**. Move the low qualifications by $J$ and $I$ to obtain the extended $u$ and $Iu$ at $C'$. Rollback for $Q$ and $I$ on the lower cells gives $Qu\preceq u\succeq Iu$. Thus the fresh witnesses can be $u_1=u$, $u_2=Iu$. They violate the command at its $Q$ image, since that image agrees with $C'$ through $r$ and the premises ignore the raised endpoint. Repeat this argument with arbitrary admissible image data to obtain the scope required in (2).

## Next Lean steps

1. **Prove the support argument independently of the label construction.** [`Rise.realize`](Cardinals/Triples/RiseRealization.lean) can be applied to a conjunction including “fits $g$”. [`Chain.split_add`](Cardinals/Triples/InternalChains.lean) already splits an unguarded chain. For a possibly nonstandard delay $k$, use PA induction on the arithmetic assertion that a coded chain of length $k+l$ from $U$ to $W$ fitting $g$ at its start splits at some $X$ into lengths $k,l$ with $g$ still fitting at $X$. Fix the table, height, arrays and $W$ and quantify over $U$. For the successor split off the first edge, use [`RecordStore.advance_fits`](Cardinals/Triples/RecordStorePrepare.lean), apply induction to the tail and prepend that edge. Keep the prefix witness to apply compression to those very columns. Check the remaining room bound separately. Avoid an external iteration indexed by a Lean natural number.
2. **Prove the geometric statements for arbitrary slots.** Separate construction of the padded column from the failure argument. In the second comparison package the four actions and two truncated columns together. Prove the three transports, the equality of pushed parameters and the violation of the command independently. Then instantiate with the positive labels. The open mathematical work includes the two qualification bits, rollback at every slot, the uniform two-comparison exclusion, and covariance of saved records. Check that finite label indices and all the data used by the commands survive fresh numerical and record writes.
3. **Connect comprehension to the row requests.** In [`Requests.Provides`](Cardinals/Triples/RowSelection.lean) keep readiness and preparation. One possible generalization replaces the final `Nonempty (Recording …)` by a proof of `T.Open s → D.QRecords L.below c P` for each eligible selected package. Use [`Requests.record`](Cardinals/Triples/SelectionRequests.lean) to obtain that package and `Reading.records` to prove the result. Preserve the existing sufficient condition via `Plan.recorded` and `D.records_iff`. This removes a demand for named reading and denial tokens on every pair. It still requires **one** qualified record in the specified cell to work for all pairs that arrive later.
4. **Check the remaining interpretation on that same selection.** Verify the atomic truth lemma before using the new physical reading recursively. A result about one record still leaves the fixed row families, failed-step arguments, arithmetic compiler and Separation requests of [the handoff](CHOICE-FREE.md#what-remains-conditional). Stronger text bounds depend on additional structure.

### Alternative if literal positive readings are needed

For a stable, local positive token $p$, reserve a request of the form $\langle1,r\rangle$ whose prerequisites are selected, with an eligible answer and every eligible package equal to $\{p\}$. This is a proof-side change to the arithmetic schedule. At the first scheduled occurrence after the prerequisites have accumulated, let $u$ be the current condition. If $p$ is never selected, $u\cup\{p\}$ cannot be open. Otherwise a legal step exists and every solution adds $p$, since this tag has no denial alternative. Unpacking failure of openness gives height and length thresholds beyond which every trial fitting $u$ fails $p$.

Consequently if every selected finite guard has arbitrarily high and long realizations with $p$, then $p$ is selected and supported. A delayed reading gives these realizations by advancing while keeping the guard and enough unused length. This approach requires an arithmetic request restricted to well-formed tests, proof of tag separation, and persistence and locality for the new token. It does not justify selecting arbitrary witnesses to a low-qualification command. Try the denial argument first because it requires no new requests.

## Finite problem and decision

[The exact statement and checked example](TRIPLES.md#the-finite-question) are unchanged. For each $n$, take a finite table with $e*x=x$, $x*e=e$, $x*(y*z)=(x*y)*(x*z)$ and total preorder $x\le y$ iff $L_x^3(y)=e$, where $L_x(y)=x*y$. Require $n$ increasing marked levels below $e$. For every marked $a<b<c$ a row at level $a$ must send $a$ to $b$ and $b$ to $c$. For every marked $a<b<c<d$ such a row must also send every level below $c$ below $d$. It may depend on $d$. In the order-32 residue table with label 1 removed, levels $0,1,2,4$ have triple witnesses $17,13,3,2$ in lexicographic order, with 17 serving the quadruple.

The interval bound keeps two images of every level below $b$ alive. Testing just marks loses the estimate at intervening levels. [The one-column reduction](ONE-COLUMN.md) preserves enough of this property to build the paired trials. Left distributivity gives the transport identities used above. The closest proof is [Hu, sections 5–9](https://hexagonmath.org/pdf/2612.03816v1). Here the two later arguments are both unshifted. The finite witnesses supply no labels for formula truth, proof checks or model fragments.

**Continue.** The first unresolved implication is from the selected physical cells to a qualified record with correct readings on arbitrary later lower inputs. A direct construction in ZFC, separation from LT and priority remain open in this account. Recheck the [project criteria](../../method/criteria.md) before changing the finite question.
