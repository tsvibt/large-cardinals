> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 6 links remapped; session wording restated. Not peer reviewed.

# Delayed deletion, Laver periods and finite extraction

Research overview · 26–27 December 2026 · [All 20 approaches and their checks](ROUTES.md) · [Original proposal](../orbit-splitting/README.md) · [Earlier DD research notes](../laver-reversal-attempts/DD-research-handoff.md)

**Does the freedom to choose a different answer each time make delayed deletion strictly weaker than unbounded Laver periods?** We tried to eliminate that freedom by recovering a classical period from one long orbit. We then tried to exploit it by constructing a finite board from one fixed order of hugeness. Both comparisons remain open here.

The most useful outcome is a distinction between two kinds of compatibility. A single finite board needs enough answers to its **own** challenges. An answer selected now might have to change when more challenges are added. The [last counterexample](DD-transfer.md) forces such changes even with strong algebraic compatibility, yet *every finite set of its masks lies inside a finite system solving all the ordinary squares*. This rules out the proposed rank-transfer lemma and changes what a proof of failure of extraction would have to establish.

| Question | Status on 27 December 2026 | Best entry point |
|---|---|---|
| Does LT give DD? | Yes, by the earlier finite row construction. | [Forward direction](../statement/delayed-deletion.md#L38) |
| Does a fourth pass force a third ordered link in Problem A? | Open for complete boards. Two substantial weakenings admit exactly two links. | [Two input ranks](DD-two-ranks.md) |
| Does DD give LT over PA? | Open. Four answers suffice for the three-pass comparison. Extending the chosen squares alone leaves the classical survival question. | [Last set](DD-paths.md) and [extension cost](DD-layers.md) |
| Does 2-hugeness give DD? | Open. A draft argument supplies simultaneous transport on a countable order. The finite extraction step is missing. | [Selection](DD-selection.md), [transport](DD-simultaneous.md) and [prefix extraction](DD-prefixes.md) |
| Can one transfer a failure of stable replies to lower rank? | The general lemma is false in the abstract setting, even with all inputs tested. | [Rank transfer](DD-transfer.md) |
| Will keeping all reflected shorter orbits help bound the order? | In the proposed enrichment this already forces large order type in the first gap. | [Shorter orbits](DD-witnesses.md) |

The notes are research arguments, including computer-assisted proofs. The claims involving hugeness and the strengthening by reflection are drafts for review. No Lean formalization, proof of independence from ZFC, PA reversal or strict separation is claimed here. The older notes retain their local open questions. [The chronological account](ROUTES.md) records which were answered later.

## 1. The whole finite question

Start with a list of length $s>0$. A mask keeps the entries under the 1s of a binary string of length $s$. Close up the list after each pass. If it is shorter than the mask, use the corresponding initial part of the mask.

A **complete board** is a set of masks of one width. For every ordered pair $A,B$ on the board, including equal pairs, some $D$ on the board must meet both requirements.

1. Filtering by $A$ and then by $B$ gives the same list as filtering by $D$ and then by $A$.
2. The first position deleted by $D$ is the first original position that survives $A$ and is lost to $B$. If none is lost in that second step, $D$ keeps everything.

**DD** says that for every natural $k$ some finite complete board has a mask $h$ deleting position zero that still leaves a nonempty list after $k$ successive passes. All answers themselves appear in later challenges in both roles. There is no requirement that choices of answer satisfy left distributivity.

For calculation, write a mask as its increasing list of kept positions, indexed from zero and padded forever with the marker $s$. Put $\delta A=\min(\{i:A(i)\ne i\}\cup\{s\})$ and $AB=A\circ B$. The first entry after filtering twice is $A(B(0))$, with $s$ indicating an empty result. The two tests and the orbit requirement become

$$
DA=AB,\qquad \delta D=A(\delta B),\qquad h(0)>0,\qquad h^k(0)<s.
$$

For $k=1$ take the four lists $(),(0),(1),(0,1)$ of width two and $h=(1)$. A cut $P_u$ keeps just the positions below $u$. For a left cut use $P_u B$ if $\delta B<u$ and identity otherwise. This handles three rows. In the remaining row $A=(1)$, use $(0)$ against $()$ and $(1)$, and identity against the other two. For instance $(0)(1)$ and $(1)(1)$ are both empty and the required first deletion is 1.

## 2. Why this interaction matters

The motivating embedding identities are $j(\ell)\circ j=j\circ\ell$ and $\operatorname{crit}(j(\ell))=j(\operatorname{crit}(\ell))$. On masks, the square copies the arrows of $B$ onto the range of $A$. It leaves choices at skipped positions. The first-deletion law fixes the entire prefix preceding the transported first move. Recursive reuse forces the fillings of skipped positions to face tests of their own.

Two controls locate the difficulty. Dropping the first-deletion law leaves a one-mask solution at width $k+1$ consisting of the shift that deletes zero. Keeping both laws but requiring only a prescribed finite number of rounds also admits [direct finite constructions](DD-minima.md). Their widths grow with the round budget. The problem is to stop with all pairs answered at one width. Ordinals, tests, ranks, and measures below occur in possible proofs only. A finite witness supplies just the masks.

### The classical comparison

At level $n$ the classical Laver table has $2^n$ entries in each row. With residues written cyclically and zero last, its left-distributive application satisfies $i\star1=i+1$. Let $p_n$ be the least positive period of row 1. **LT** says that the $p_n$ are unbounded.

Write $\nu_n$ for the two-adic valuation capped at $n$, with $\nu_n(0)=n$. The classical masks $J_i(q)=\nu_n(i\star 2^q)$ have answers $J_{i\star j}$ to $J_i,J_j$. Row 1 has $\log_2 p_n$ visible entries. Projection preserves each already visible value as the level increases. Under LT one can therefore make each next input of the starter orbit visible by raising the level. Conversely, $k$ surviving classical passes require $p_n\ge 2^k$.

The reversal over PA may change the board, discard masks, change width, or spend more than $k$ DD passes. Even very strong bounds on the number of points forced **within** one board still need a comparison with the actual $p_n$. The [four-answer construction](DD-cut-criterion.md) makes that comparison through three passes. The [six-square example](DD-layers.md) shows how much of a long orbit those few equations alone can accommodate at linear width. A proof of the next classical pass needs information from elsewhere.

### Why one fixed order of hugeness was worth trying

Both DD and LT can be expressed as $\Pi^0_2$ arithmetic sentences. Here is the intended separation argument. Take $S=\mathrm{ZFC}+H(2)$, with the measure convention in [the selection note](DD-selection.md), or use one other fixed finite order. The two inputs needed are

$$
S\vdash\mathrm{DD},\qquad
\mathrm{PA}\vdash\mathrm{LT}\Rightarrow\operatorname{Con}(S).
$$

With the standard proof translations and consistency of $S$, a PA proof of DD $\Rightarrow$ LT would then let $S$ prove its own consistency. The second input is the reason for targeting a **fixed** order. The [previous comparison, §§3 and 8](../laver-reversal-attempts/DD-research-handoff.md) points to [Hu, §18](https://hexagonmath.org/pdf/2612.03816v1#page=50) for the stronger uniform arithmetic reflection benchmark covering all finite orders. This overview uses that comparison conditionally. The first input remains open. Proving a separately chosen standard finite instance for each $k$ would leave the required uniform proof missing.

The earlier proposed lower bound via stationary partition axioms still needs independent review. Its motivation is that the squares can transport information across successive stages of an interpretation. The missing coherent graph of the shift is one reason the earlier argument falls short of the full LT comparison. These notes tested the opposite direction, including direct finite constructions. It supplies no new lower bound on DD's proof-theoretic strength.

## 3. The strongest proposed upper-bound argument

Work on a countable well-order with a last marker $s$. A proper mask **crosses** if finitely many iterations take its first move to the marker. For masks set

$$
B^-(y)=\min\{i:B(i)\ge y\},\qquad
\Delta(B,C)=\min\big((\operatorname{ran}B\mathbin{\triangle}\operatorname{ran}C)\cup\{s\}\big).
$$

Thus $\Delta(B,1)=\delta B$. The draft [simultaneous transport theorem](DD-simultaneous.md) uses 2-hugeness to obtain, for each $k$, a countable monoid $M$ of crossing masks and identity with all cuts, ordinal ranks, and a starter whose $k$th iterate of 0 is the greatest visible point. For every proper $A\in M$, finite unital submonoid $N\subseteq M$ and finite set of inputs $X$, it supplies a unital homomorphism $T:N\to M$ satisfying

$$
\begin{aligned}
\operatorname{rk}(T(B))&<\operatorname{rk}(A),\\
\Delta(T(B),T(C))&=A(\Delta(B,C)),\\
T(B)(A(x))&=A(B(x)) && (x\in X),\\
T(B)^-(A(x))&=A(B^-(x)) && (x\in X,\ A(x)<s).
\end{aligned}
$$

Multiplication and first differences hold on the full order. The two equations involving $x$ hold on the requested inputs. A later request may use another map.

**Where the proof would finish.** If a finite $N$ containing the starter could take the required images back into itself for each proper left member, restrict to its finite set of visible first moves and the marker. The first-move law makes this set invariant and retains the orbit. A power of every proper $C\in N$ is $P_{\delta C}$, so $T$ takes this cut to $P_{A(\delta C)}$. Applying the first-difference law to $B,BP_{\delta C}$ gives the forward square at $\delta C$. This already yields the finite board. Closure of this kind is sufficient and might cost more than ordinary DD requires.

There is also a weaker route. In a ranked family answering pairs on prescribed finite lists, let $C_0$ be the visible first moves. [Prefix extraction](DD-prefixes.md) suffices if each proper $F$ satisfies

$$
\operatorname{otp}\{x\in C_0:\delta F\le x,\ F(x)<s\}\le\omega .
$$

This can hold even on a much longer order. The unresolved case has a low-starting mask still visible at the first retained limit. The proof has to manage any such masks while keeping enough answers.

## 4. What the final two investigations changed

**Rank transfer.** At $w=\omega$ and $q=A^-(w)<\omega$, the first-difference law implies within any one transport

$$
P_w T(B)=P_w T(C)\quad\Longleftrightarrow\quad P_q B=P_q C.
$$

Only finitely many right projections occur. Could failure to choose their replies uniformly over future enlargements always be passed down to a lower-ranked row? The [counterexample](DD-transfer.md) defeats that descent. It gives all the displayed transport laws even on *all* inputs. The starter follows $0\to3\to\omega\to d$ with $d=\omega^2+\omega$. Here $q=3$. For $n\ge7$ the right masks $B_n=(2,n)$ all clip at 3 to $R=(2)$. Yet a request including $R,B_n$ forces

$$
n\le T(R)(4)<\omega .
$$

The problem persists at the least-rank obstructed row. Nevertheless any finite set of this monoid's masks has a finite extension inside it solving every ordinary square. One can choose a sufficiently large finite entry for each particular extension.

**Reflected witnesses.** The independent [shorter-orbit argument](DD-witnesses.md) asks whether existence of witnesses can be reflected to smaller widths and used to control later choices. Conditional on the selection draft, the additional test works. Realizing all those witnesses forces every retained tail of the first gap of a $k$-pass starter to have order type at least $\omega^{k-1}$.

**Why the two results belong together.** Start with $h$ and identity and introduce only answers tested at zero. Inductively every mask moving 0 sends it to at least $h(0)$. Indeed an answer moving 0 must have a left parent fixing 0 and a right parent moving 0. The square gives $D(0)=A(B(0))\ge h(0)$. The first-move law now also excludes first moves in $(0,h(0))$. Products preserve the argument. In the transfer example every troublesome $B_n$ sends 0 to 2, inside that very gap. In the reflection argument keeping extra witnesses populates the gap by construction. Neither phenomenon currently forces the same growth among answers generated solely to meet the starter's needs.

## 5. Open next steps

1. **Audit the input.** Check the absoluteness and rank recursions in [selection, §§2–5](DD-selection.md), then the comparison of independent records, taking products and adding cuts in [simultaneous transport, §§2–4](DD-simultaneous.md). An arbitrary thinning may erase a first distinguishing output.
2. **Work with finite requirements.** Start with the starter and a finite list of required masks. Use [thinning](DD-thinning.md) and [prefixes](DD-prefixes.md) to ask what would force infinitely many distinct low positions to survive every admissible choice of answers. Track how each indispensable right challenge was produced. Aim for finite extraction allowing replies to change as the finite requirements change.
3. **Stress-test that claim.** Try to force the changing-entry mechanism using only mandatory descendants in a later gap. A counterexample to that specific approach must explain why one finite set cannot be accommodated. An arbitrarily rich family of optional challenges is insufficient. In parallel, the direct finite question left by [minima](DD-minima.md) is whether some complete subfamily retains long starters despite the failure of simultaneous pruning.

The closest comparisons used here are [Dougherty and Jech on embedding algebras](https://arxiv.org/abs/math/9209202), [Laver on critical points](https://arxiv.org/abs/math/9204204), [Dougherty on critical sequences](https://arxiv.org/abs/math/9205202), [Jech on inverse cuts](https://arxiv.org/abs/math/9411207), and [Hu on Laver tables and the Wholeness Axiom](https://hexagonmath.org/pdf/2612.03816v1). The difference to check when comparing formulations is existential choice of a mask for each square, with recursive reuse and exact first deletion. These notes continue the project's [earlier finite squares](../commuting-squares/finite-squares.md). Priority remains open. See the [project criteria](../../../method/criteria.md).

## Reproduction

From this directory run `python3 run_checks.py` with Python 3.10 or newer. The [runner](run_checks.py) uses only the standard library, enables assertions and runs the 16 original companion programs and one reconstructed check with their default parameters. The [recorded output](check-output.txt) is from Python 3.12.16. The [route guide](ROUTES.md) pairs each program with the argument it tests. Finite certificates, exhaustive checks over specified ranges and sampled instances have different scopes. The ordinal constructions and the unbounded implications require the arguments in the notes.

**Continue.** Concentrate on finite extraction with a fixed set of required masks. Retire universal rank transfer and avoid realizing every available shorter-orbit witness during an attempt to keep the generated order small.
