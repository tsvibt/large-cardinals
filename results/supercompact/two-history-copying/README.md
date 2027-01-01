> **Provenance.** Imported 2026-12-31. Source: branch cardinals/two-history-copying, commit ca70cfa997c5, path jobs/2026-12-27-two-history-copying/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped, two words changed. Not peer reviewed.

# Two histories of a copied graph

Supercompactness research summary · 27 December 2026 · [Project criteria](../../../method/criteria.md) · [Previous investigation](../finite-operations/README.md) · [Reproduce the checks](CHECKS.md)

**The four-letter identity can fail. The finite delay problem has an elementary solution.** Starting from one supercompact, the [normal-measure argument](ABBA-incomparable-measures.md) gives a forcing extension with two Mitchell-incomparable normal measures on the same supercompact $\kappa$ such that

$$
ABBA(\kappa)<BABA(\kappa).
$$

The resulting points remember every letter of a word. Yet the copied graphs acting on those points obey simple rules. The [latest draft](ABBA-delay-obstruction.md) shows how far that rigidity extends and identifies precisely which initial bit has to change in a broad class of constructions.

These are proof drafts. The forcing claim is a relative consistency result. It does not say that every supercompact already carries such a pair. The checks concern finite calculations only. This summary supersedes the research recommendations at the ends of the earlier drafts.

## What the two histories do

Use ordinary composition, with the rightmost letter acting first. For $i=A,B$, let $g_i$ be the ordinal graph of $i$ below a common fixed ordinal $\rho$, taken to be $(2^\kappa)^+$ in the normal-measure construction. Put

$$
G_{uv}=G_u\circ G_v,\qquad G_\varnothing=\mathrm{id},\qquad
x_v=G_v(\kappa),\qquad C_i(u,v)=[G_u(g_i)(x_v)>x_v].
$$

The first word copies a graph. The second word supplies the point where we evaluate it. The graph only needs to act on ordinals in the indicated domain. We never assume it gives another elementary embedding of the universe.

In the example, all word points are distinct and their order agrees with the lexicographic order of the keys

$$
K(B^{d_0}AB^{d_1}\cdots AB^{d_k})=(k,d_0,\ldots,d_k). \tag{K}
$$

The two keys in the question are $(2,0,2,0)$ and $(2,1,1,0)$. One graph already sees the difference. In fact the example has the full table

$$
C_A(u,v)=[K(u)\le_{\rm lex}K(v)],\qquad
C_B(u,v)=[u\text{ is a prefix of }v].
$$

| Graph history $u$ | Point history $v$ | $C_A$ | $C_B$ |
|---|---|---:|---:|
| $B$ | $ABBA$ | 1 | 0 |
| $B$ | $BABA$ | 1 | 1 |
| $B$ | $A$ | 1 | 0 |
| $A$ | $BA$ | 1 | 0 |

The $A$ column follows from (K) alone. Its graph copied by $u$ moves $x_{uA^n}$ to $x_{uA^{n+1}}$, and those points eventually exceed any given word point. The corresponding $B$ sequence stays below $x_{uA}$. Whether the copied $B$ graph moves a point across that gap is the interesting question.

## How the argument developed

| Draft | What to keep | Where its question went |
|---|---|---|
| [1. Two histories of one copied graph](two-history-copying.md) | A fixed source and pair of copiers can give $\exp(\Theta(n^{1/3}))$ different tables through length $n$ in the specified family, even with the one-point observations held fixed. | Comparable measures still force the four-letter identity on ordinary ordinal inputs. Draft 2 changes the pair. |
| [2. Breaking ABBA with two normal measures](ABBA-incomparable-measures.md) | Varying the inner measure gives (K) and distinguishes the next letter after any known prefix. Section 5 separately treats two copies of one source graph. | Draft 3 computes every entry for this pair. |
| [3. The full two-history table](ABBA-full-table.md) | The word orbit has order type $\omega^\omega$. Copied outputs escape that orbit and can encode any subset of a fixed word level. All schedules together have order type $\varepsilon_0$. Whether the copied outputs exhaust them is a separate issue. | Draft 4 tests whether the $B$ column can change at $(A,BA)$ with the initial observations fixed. |
| [4. A sharp obstruction to moving BA](ABBA-delay-obstruction.md) | In the finite iterations of §2, (K) and the single bit $C_B(B,A)=0$ already force both columns. Relaxing that bit allows the exact patterns below. | The implication for arbitrary pairs of normal measures remains open here. |

### Which resource broke the identity?

Fix a Mitchell chain $D\triangleleft U_i\triangleleft U_j$ for $i<j<\kappa$. Take $B=j_D$. For $A$, first sample $i$ by $D$ and then use $U_i$. The map $B$ fixes the individual orbit values $j_{U_i}(x)$ used in the calculation. Copying their **sequence** supplies additional ordered entries. This gives $B^n(x)<A(x)$ and $AB^n(x)<BA(x)$ on the orbit for each finite $n$. A constant inner measure loses this mechanism.

This calculation starts with a sum that need not be normal. [Draft 2, §4](ABBA-incomparable-measures.md#4-making-both-measures-normal) uses Woodin's fast function theorem as given in [Hamkins, *The Lottery Preparation*, Theorems 1.5 and 1.8](https://arxiv.org/pdf/math/9808012#page=7) to obtain normal lifts with the required ground action. The preparation and the supply of long chains account for the supercompact upper bound. The finite scan below can be performed without this machinery.

## The finite question and exact answer

A string consists of draws $D$ and references $L_i,H_i$ to its $i$th **earlier** draw, numbered from 1. Put every $L_i$ below $D$ and every $H_i$ above $D$. Within either kind of reference, order by increasing index. Concatenation gives each new string fresh draw numbers.

1. **Compare** two strings from the left. Emit the smaller pending symbol and advance that side. On equality emit once and advance both. Each emitted draw gets the next common number, shared on a tie. Use these common numbers for references. The first string to finish is smaller, with equality on simultaneous finish.
2. **Insert** $I(s,c,t)$ by comparing $s$ and $t$, keeping the emitted string through the first finish. If $s$ has finished, append a fresh copy of $c$ followed by the unread suffix of $t$, retaining references to old draws and numbering new draws in order. If only $t$ has finished, keep just the emitted string.
3. **Test** with $B=D$ and any nonempty string $A$. Expand each word by concatenation, starting with the empty string for the empty word. Define $C_i(u,v)=[I(u,i,v)>v]$ on the expanded strings, using the same comparison.

Given $N\ge1$, require distinct word values ordered by (K) through word length $N+1$. Which two strings of $N$ bits can occur together?

$$
P_r=C_B(B^r,A),\qquad Q_d=C_B(A,B^d A),\qquad 1\le r,d\le N.
$$

**Exactly $2^{N+1}-1$ pairs occur.** For some $0\le t\le N$, $P=1^t0^{N-t}$ and $Q$ can be any bit string supported on the first $t$ positions. For $N=2$ this gives seven pairs.

| $P$ | Possible $Q$ |
|---|---|
| 00 | 00 |
| 10 | 00, 10 |
| 11 | 00, 01, 10, 11 |

For example $A=D\,D\,H_1\,D\,H_2\,L_3$ gives $P=10$ and $Q=10$. To realize any allowed pair, put $m=t+1$. Start with $m$ draws. Write $H_1,\ldots,H_m$ in order, inserting an extra draw after $H_j$ when $1\le m-j\le t$ and $Q_{m-j}=1$. Finish with low references to the extra draws in reverse order. The length is at most $4t+2$. The [finite proof in §7](ABBA-delay-obstruction.md#7-finite-statement-and-checks) uses finite induction available in PA. No formalization in PA is claimed.

## Why the zero matters

The set-theoretic extension in [draft 4, §§2–5](ABBA-delay-obstruction.md) allows each next normal measure to depend on the entire path of previous samples. It requires finite strings starting on $\kappa$, later cardinals at most $\kappa$ and above the preceding sample almost everywhere, and a common linear Mitchell order among the measures used at each cardinal in the source. Here (K) is required for **all** word lengths.

A step is high if a fresh $B$ uses only lower measures almost everywhere. Two facts interact.

- **Finitely many positive delays.** Compare the histories $B^{M-d}A$ simultaneously against $B^M A$ for a finite set of positive delays $d\le M$. Each $Q_d=1$ requires the last high step of its graph history to coincide with a distinct nonfinal high step of the point history. With $h$ high steps in $A$, at most $h-1$ delays can be positive.
- **Persistence from a zero.** Once $P_r=0$, the remaining part of $A$ is fixed at its point by $B$. The argument in §4 transfers this equality to the invariant graph arguments needed for cancellation. It makes $Q_d$ constant for all $d\ge r$. The preceding bound forces that constant to be zero.

Thus $P_1=0$ rules out $Q_1=1$. Applying the same argument after removing common prefixes gives the whole table. The ordered source assumption concerns the representation before lifting. Incomparability of the final normal measures alone does not evade it. For the limits of the representation argument see [draft 4, §6](ABBA-delay-obstruction.md#6-how-far-the-obstruction-reaches), including its comparison with Benhamou–Goldberg on finite normal iterations and Goldberg on the Ultrapower Axiom. Priority for the specific scan results remains open.

## Research decision

**Redirect away from longer finite iterations of a common ordered source.** The finite problem is intrinsic, has explicit witnesses, and admits an elementary solution. These results supply no consistency or arithmetic soundness lower bound and establish no strict comparison with the Laver period principle. The large-cardinal realization alone gives no reason to expect independence here.

The first outstanding set-theoretic implication is

$$
\text{(K)}\ \land\ C_B(B,A)=0\quad\Longrightarrow\quad C_B(A,BA)=0
$$

for arbitrary normal measures on the same $\kappa$. A useful test outside the representation above is whether $Q_1=1$ and $Q_2=0$ can coexist with (K) and $P_1=0$. This would break persistence. If all $Q_d$ stay positive, one would instead need unboundedly many simultaneous movements. Either outcome would still leave the project looking for a simple finite operation whose strength survives removal of the measures.
