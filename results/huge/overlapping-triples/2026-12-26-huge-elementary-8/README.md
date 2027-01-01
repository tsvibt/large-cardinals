> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-8/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for two claims. The claim that P holds, by finite induction with a primitive recursive construction (§§1 to 3, with the two linked files), and the formula for w(k) (§4) are checked by a second reader (Claude, claude-opus-5-6), assuming the parts they use of four earlier notes, which are drafts: [the action laws][P], [composition of labels][comp], [doubling][double] and [the generator argument][gen]. Provability in primitive recursive arithmetic and in PA (§6) and the smaller tables (§5) stay draft. Changes at import: 2 links remapped, working-process wording restated. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-p-elementary-construction-summary.md](../../../../reviews/2026-12-31-claude-p-elementary-construction-summary.md), for those two claims only.

# The huge-cardinal triple principle has a primitive recursive construction

[Original question][P] · [The six-mark example][six] · [Endpoint lemma](endpoints.md) · [Inductive lift](lift.md) · [Reproduction](uniform.py)

**Result.** We obtain a proof of P by finite induction, with a primitive recursive construction of witnesses. The width is optimal at every step. If $w(k)$ is the minimum number of ordinary levels for $k$ marks, then

$$
\boxed{w(2)=2,\qquad w(k+1)=1+2^{w(k)-1}\quad(k\ge 2).}
$$

In particular the widths for two through seven marks are $2,3,5,17,65537,1+2^{65536}$. This is a research proof. The two arguments below have been checked against one another and against the earlier doubling proof. They have not been formally verified.

The conclusion concerns **the triple principle for hugeness**. DD and LT are separate questions.

## 1. The precise statement

Take a finite table with a distinguished element $e$ satisfying

$$
e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$

Require $a\le b$ iff $L_a^3(b)=e$ to define a total preorder, where $L_a(b)=a*b$. The classes below $e$ are the ordinary levels $0,\ldots,N$. The level of $e$ is $\infty$. Write $d(a)$ for the level of $a$ and $a(i)$ for the action of $L_a$ on levels. A triple $p\to q\to r$ means that the levels of $x,x*x,x*(x*x)$ are exactly $p,q,r$ for some $x$.

P asks for arbitrarily many ordinary marks with all their increasing triples. We use the [elementary action laws][P]. In particular the action of $a$ fixes the levels below $d(a)$ and then raises them strictly until saturation. Left translations transport a triple to the triple of its images whenever the last image is ordinary. Two overlapping consecutive triples $p\to q\to r$ and $q\to r\to s$, witnessed by $c,b$, supply the other two triples via $b*c$ and $(b*b)*c$. Induction on span thus reduces the requirement to consecutive triples.

## 2. What changed

The [earlier search][six] supplied a promising iteration, but there was a problem in trying to prove it works. Restricting an old algebra by deleting all outputs beyond $t$ can retain two different labels which become equal when the endpoint is subsequently moved. Even a row's entire visible action need not specify its label. Choosing an arbitrary inverse for the move is unsafe.

We keep the same doubling, extra rows, projection formulas and products on tags. The change is how to select the older labels used as indices. In an exponent table $B$ with last ordinary level $N$, let $s_t$ be the unique row at $t<N$ sending $t$ to $N$, and put

$$
P_t=L_{s_t},\qquad P_N=1,\qquad B_t=P_t(B).
$$

We view the endpoint $N$ of $B_t$ as being in position $t$. The levels before it are exactly $0,\ldots,t-1$. Two facts make the induction work.

* The $B_t$ are nested. The same label can be used at a later stage by stretching its last point.
* If a row $x$ sends $t$ to $N$ then $P_t y=P_t y'$ implies $x*y=x*y'$. For instance a row witnessing $4\to16\to65536$ can act on earlier labels using just their images under the single jump from 16 to 65536. It makes no difference which preimage was used.

Concretely, suppose $x(t)=N$ and $g$ belongs to $B_t$. Pick any $G$ with $P_t G=g$. The value $x*G$ is independent of the choice. Using $x*g$ directly could erase the very endpoint we need, since $g$ already has its last level moved to $N$.

The second assertion thus supplies a well-defined map on **labels**. The key distributivity check compares acting successively by two such maps with acting by a composite. The relation $L_f L_g=L_{f*g}L_f$ in the old table gives two factorizations of the same map. [Equations (11)–(15) of the lift](lift.md#6-composition-on-the-core) show that those factorizations still agree in the doubled tables.

## 3. The induction, with dependencies

Start with the four-element table whose rows and columns are ordered $e,\ell,K_1,K_0$.

| $*$ | $e$ | $\ell$ | $K_1$ | $K_0$ |
|---|---|---|---|---|
| $e$ | $e$ | $\ell$ | $K_1$ | $K_0$ |
| $\ell$ | $e$ | $K_1$ | $e$ | $K_1$ |
| $K_1$ | $e$ | $K_0$ | $e$ | $K_0$ |
| $K_0$ | $e$ | $e$ | $e$ | $e$ |

It ends at 1, has both marks $0,1$, and satisfies the endpoint lemma. Here $\ell$ is the bottom jump from 0 to 1. A cut $K_i$ fixes levels below $i$ and kills all higher inputs including $i$. We use $K_\infty=e$.

Suppose we have a completed exponent table $B$ ending at $N$, satisfying the table laws and the endpoint lemma. Starting again with the four-element table as $A_0$, build stages $A_1,\ldots,A_N$, each doubling the previous last ordinary level.

1. [The lift](lift.md) uses only properties of the completed **input** $B$ and previously completed output stages. It selects the indices at each height, gives their actions on old labels, and proves the projection, clipping and mixed equations on every input.
2. The [proof for the doubled core][double] and the [proof for extra rows][gen] give the table laws on each $A_i$. In particular the preliminary preservation facts used in the lift require only products with certain known left operands. Full distributivity at the current stage follows after the mixed equation. The proof uses no search hypothesis or finite test extrapolated to larger sizes.
3. [The endpoint lemma](endpoints.md) applies to the resulting tables by induction on their doubling stages. Its input is the completed table laws, the formulas for the maps and the same lemma for smaller stages. Thus the output $A_N$ has all properties needed of the next exponent table.

To read off the marks, let $M$ be the old set. Each triple $a\to b\to c$ first projects by $P_c$ to a row with second image $N$. The lift sends it to a witness for $2^a\to2^b\to2^c$ at stage $c$. The ordinary inclusions preserve that witness. Each $0\to2^a\to2^b$ is available by taking the bottom translation $X_e$ at stage $a+1$, stretching its endpoint to stage $b$ and using the inclusions thereafter. Consequently the mark update is

$$
 M\longmapsto\{0\}\cup\{2^a:a\in M\}.
$$

It adds one mark, keeps the last mark at the last ordinary level and takes the width from $N+1$ to $2^N+1$. The first round is just the ordinary doubling to nine labels.

For example, at the step from five to six marks, the old consecutive witnesses and the new bottom translation give

$$
\begin{array}{c|c}
\text{source} & \text{new triple} \\
X_e\text{ at stage 1} & 0\to 1\to 2 \\
0\to 1\to 2 & 1\to 2\to 4 \\
1\to 2\to 4 & 2\to 4\to 16 \\
2\to 4\to 16 & 4\to 16\to 65536
\end{array}
$$

The binary positions explain these numbers. The point of the proof is that the rows also act coherently on the earlier witnesses themselves.

## 4. Why this width is minimal

Here is the [counting argument][count] in a form independent of the construction. A weak step from $b$ to $p$ at base $a$ is witnessed by $a\to b\to p'$ with $p'\le p$. Each weak step at least doubles distance from the base, by strict increase on the interval $[a,b]$.

Given $a\to b\to p$ and a chain of $m$ weak steps based at $b$ starting at $p$, one gets a chain at $a$ of length $2^m$ from $b$ ending no later than the original end. Start with the step from $b$ to $p$. At each step on the $b$ chain, its witness fixes $a$ and takes $b$ to the current endpoint. Append the image of the entire chain already constructed at $a$, matching the endpoints and enlarging the new last bound if necessary. This doubles the length.

For $k\ge3$ marks, start with the last consecutive triple as a chain of length 1. Apply this operation $k-3$ times with the preceding triples. The chain now begins one or more levels above the first mark. Apply the distance bound at the first mark. With $T_0=1$ and $T_{n+1}=2^{T_n}$, the final distance is at least $T_{k-2}$. Thus there are at least $1+T_{k-2}$ ordinary levels. The construction in §3 meets the bound, also for $k=2$.

## 5. Retaining only the required records

The full proof selects every eligible new row. For a smaller table we may retain records starting with the descriptors of the consecutive witnesses and closing under the following references. The descriptors are those in [the certificate format][six].

* For every retained $f$ at stage $i$, retain the virtual index $q(f)$, the record used in the predecessor $b_f$, and the record used in the multiplier defining the lower map $h$. Follow any stretches down to the stage of the record. Core descriptions need no record.
* For every such $f$ with source stage $t$, and every retained $g$ at $t$, retain the record used to describe $H_f(R_g)$. Repeat until stable. At every retained index keep the whole family of tags from the smaller preceding table.

This really is a restriction of the completed table. Induct on stage. At the next doubling, the core on the smaller table embeds into the larger core with exactly the same identifications. The only tests are on the distinguished cuts, the bottom jump and earlier products. Composition of labels is preserved by the word reduction. The projections and identifications on retained tags agree by closure under $q,b$. Each $h$ restricts because it is the earlier multiplier acting after inclusion. Formula (3) of the lift then restricts on the core and formula (4) restricts on added inputs by the second closure condition. To evaluate the product in (4) one needs only an upper row or a placed core row acting on a retained label, which is already defined by the core and tag rules. The formulas for the new left multiplications now restrict too, proving the embedding.

All ordinary levels remain, since the core supplies their cuts. The endpoint lemma is proved again on these smaller stages by the very same induction. Its proof uses the earlier stages, the maps on retained families, all their tags, and closure under $q$. It never requires that every possible index be present. Thus we may also feed a restricted table into the next round.

## 6. Strength and bounds on the computation

There is a direct primitive recursive bound on **labels**, in addition to the sharp width calculation. If the input has $n$ labels, then $N<n$ and there are at most $n$ new indices at any stage. With $m$ old labels and split at $s$, the next stage has at most

$$
(s+n+4)m
$$

labels. Count $m$ upper labels, at most $(s+2)m$ tagged lower copies, $m$ bottom translations and at most $nm$ new tags. Thus $F(n)=4(2^n+n+4)^n$ bounds the size after one round. Iterating $F$ beginning at 4 gives a primitive recursive bound on every table used.

The existence proof also has a weak-arithmetic implementation. Here are details of the formalization argument, since a primitive recursive numerical bound by itself would not settle provability.

* Store each finite table, the finite maps, the levels and marks as arrays of integers. The endpoint images and choices of preimage use bounded searches. The formula for $H_f(R_g)$ can take the least preimage because the endpoint lemma proves independence. No guessing of a successful certificate is needed.
* One can fill in entries by the indicated stage order. First form the core, the index descriptions, the projections and the upper action. Then fill in the finite maps on source labels and finally the new products. All source stages of active records are earlier. In the old [composition rule][comp] a pair reduction either removes an identity, raises the level sum, or swaps unequal levels so the next reduction raises the sum. For the associativity proof it suffices to normalize words of length at most three, using the inversion count between increases of the sum. These loops admit primitive recursive bounds.
* For example, with a fixed stage-size bound $b$, one map or table takes at most $b^2$ entries, and the sets of indices and the lists of maps at a stage are bounded by the input size and $b$. Finite index lists, maps, auxiliary relations and stage histories can all be coded by primitive recursive functions of the size and stage bounds. Each induction assertion used here is a test on bounded arrays. The factorization test quantifies over two individual labels with equal images. It requires no quantification over an unbounded class of functions. In proving the lift's composition rule the triples of arrows range over finite lists at the indicated stages. Even simultaneous induction over all earlier stages is just a bounded conjunction.
* Thus the subsidiary inductions can be carried out as inductions on primitive recursive predicates, with the input table as parameter. The outer induction says that the explicitly computed table at step $k$ passes the finite tests, with its computed marks and endpoint data. The optional restriction step may be omitted entirely.

This gives a proof in the usual sense of formalizability in primitive recursive arithmetic, in particular in PA. We have not produced a proof-assistant development. Assuming PA is consistent, this P cannot imply $\mathrm{Con}(\mathrm{PA})$ over PA. The original upper argument from a huge cardinal can still be of interest as motivation for the algebra. It provides no evidence of a large-cardinal lower bound once this construction is available.

## 7. Finite checks and the earlier algorithm

Run with Python 3.10 or newer, assertions enabled, keeping the neighboring folder `2026-12-26-huge-elementary-7` in place.

~~~sh
python3 uniform.py
~~~

The [script](uniform.py) builds from the nine-label table, applies §5 at each step and checks the input endpoint identities before each lift. The [existing verifier][check] checks the output, including all 20 marked triples in the six-mark case. Only then does the script read the earlier certificate for comparison.

| Output marks | Input labels | Available records | Retained records | Output width |
|---:|---:|---:|---:|---:|
| 4 | 9 | 3 | 2 | 5 |
| 5 | 36 | 24 | 16 | 17 |
| 6 | 2,226 | 2,080 | 928 | 65,537 |

The comparison matches the whole earlier 928-record certificate. It allows a permutation of record indices, the combination of successive endpoint stretches, and replacing inclusion by stretch on a virtual row fixed by the last cut. The last equivalence follows from the identifications on $I_c$.

The proof is for the construction with the endpoint rule in §2. It does not require or establish that every tie-breaking choice in the [old search program][old] always works. The agreement at six marks is an extra check. The proof for arbitrary $k$ is the algebraic induction of §3.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
[six]: ../2026-12-26-huge-elementary-7/README.md
[old]: ../2026-12-26-huge-elementary-7/build.py
[double]: ../2026-12-26-huge-elementary-5/README.md
[gen]: ../2026-12-26-huge-elementary-7/generators.md
[check]: ../2026-12-26-huge-elementary-7/check.py
[comp]: ../2026-12-26-huge-elementary-4/README.md
[count]: ../2026-12-26-huge-lower-6/overlap.md

### Optional check without removing any records

A separate run kept all eligible records at each round. The input sizes were 9, 42 and 6,859 labels. The final diagram contained 6,713 records and passed the generator checks and all 20 marked triples. This run needs substantially more time and memory. To repeat it from this directory, use the following code. The builder can compute just the products it uses, or store the entire multiplication table of the input. The two versions give the same entries.

~~~sh
python3 -u - <<'PY'
from uniform import lift, verify
data = dict(stages=[[], []], seeds=[])
for k in range(3, 7):
    levels, seeds = verify(data, require_six=(k == 6))
    if k < 6:
        data = lift(levels[-1], seeds)
PY
~~~
