> **Provenance.** Imported 2026-12-31. Source: branch cardinals/woodin-replies, commit ec684dfba33f, path jobs/2026-12-26-cardinals-woodin/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, heading renamed. Not peer reviewed.

# Woodin cardinals and finite games of linked replies

26 December 2026 · [Project question](../../program/questions-by-cardinal/README.md#woodin) · [Literature](LITERATURE.md) · [Proof for all lengths](TRIPLES.md) · [Next steps](#next-steps)

**Question.** Can one public strategy handle a list of possible plays when a defense against one play supplies the adversary's input on the next, and all defenses must work at the same cutoff?

**Current result.** [ZFC proves the numerical principle for every finite list length](TRIPLES.md), including three plays and the original variable-length version. The proof covers both transfer rules. The honestly defensible infinite game still has the consistency strength of one Woodin. These are research drafts, without formal verification or claims of priority.

## The finite principle

Write $[n]=\{1,\ldots,n\}$ and $X_N=(\{0,1\}^2)^N$. Fix $2\le k<N$ and list length $h\ge1$.

**Board.** A rule $T$ assigns to each $(x,b,r)\in X_N\times[N]^N\times[N]^N$ a nonempty prefix-closed tree in $[N]^{\le 2N}$. Its restriction to length $\le 2j$ depends only on the first $j$ entries of $x,b,r$. The public play $x$ consists of $N$ rounds of bits, Blue then Red. A strategy for one side chooses its bit from the preceding public bits. Let $[\sigma]$ denote the compatible completed plays. The private words $b,r$ belong to Blue and Red, respectively.

**Defense.** The tree game alternates edge labels, Blue first. For side $D$, tree $t$, and $k<m\le N$, let $\mathrm{Def}_{k,m}(D,t,f)$ mean that $f:[N]^{\le N}\to[N]$ passes the following test against every permitted attack.

* The attacker may use any legal edge labeled at most $m$. If none exists, the defense succeeds.
* After the attacker's sequence $s$, the defender must use the legal edge $f(s)$. Blue opens with $f(\emptyset)$ when defending. If $s\in[k]^{\le k}$, require $f(s)<m$. Otherwise labels through $N$ are allowed. An illegal or oversized required reply fails.
* Stop with success at the defender's $m$-th move. Values at unused cells of $f$ are arbitrary.

**Transfer.** Put $W(f)_j=f(1^j)$ for $1\le j\le N$, where $1^j$ denotes $j$ repetitions. Thus an opening by Blue is omitted. Write $T_B(x,u,w)=T(x,u,w)$ and $T_R(x,u,w)=T(x,w,u)$.

**Statement.** Let $D_h(k,N)$ be the assertion

$$
\begin{aligned}
&\forall T\ \exists D\in\{B,R\}\ \exists\sigma_D\\
&\quad\forall (x_1,\ldots,x_h)\in[\sigma_D]^h\
  \forall w_0\in[k]^N\\
&\qquad\exists m\in\{k+1,\ldots,N\}\ \exists (u_i,f_i)_{i=1}^h\\
&\qquad\qquad\bigwedge_{i=1}^h
  \mathrm{Def}_{k,m}\big(D,T_D(x_i,u_i,w_{i-1}),f_i\big),
\end{aligned}
$$

where $u_i\in[N]^N$, $f_i$ has the domain and range above, and $w_i=W(f_i)$. Lists may repeat plays. Private witnesses may use the entire list and the initial word. They need not be the same for different lists.

$$
F_{\mathrm{word}}\quad\equiv\quad
\forall k\ge2\ \exists N>k\ D_k(k,N).
$$

For fixed list length $h$, write $F_h$ for $\forall k\ge2\ \exists N>k\ D_h(k,N)$. All of these assertions are $\Pi^0_2$ because their finite checks are primitive recursive. In $F_2$ the early threshold $k$ is still variable. The stronger [whole-table rule](woodin-reply-table-relay.md#2-the-stronger-version-with-whole-tables) passes the whole private choice and reply function under separate prefixes. Reading the addresses $(2,1^j)$ recovers the word version.

## Current bounds

All upper bounds are uniform in $k$. They refer to the numerical assertions. Theories in the right column are sufficient, with no minimality claim.

| Variant | Upper bound and proof |
|---|---|
| Separate cut at each link | PA by intersection of refuting rows and the one-tree bound, [relay §§6–7](woodin-reply-table-relay.md#6-which-changes-bring-the-upper-bound-down) |
| Fresh bounded opposing inputs at each play, with one common cut | ZFC by analytic separation and Borel determinacy, [relay §6](woodin-reply-table-relay.md#6-which-changes-bring-the-upper-bound-down) |
| Retain any finite set of entries specified from $k$ before $N$ is chosen, filling the rest with 1 | ZFC by the countable set of possible transmitted states, [relay §6](woodin-reply-table-relay.md#pass-arbitrarily-many-entries-fixed-in-advance) |
| **$F_3$, $F_{\mathrm{word}}$, every finite length $h$**, word or whole table | **ZFC** by [nested analytic prefix tests and a Borel coloring](TRIPLES.md), uniformly in $k,h$. Includes $F_2$ and the all-ones variants |
| **Infinite** public strategy with honest private defenses for every recursive local rule | Equivalent in ZFC to **lightface** $\Delta^1_2$ determinacy, hence equiconsistent with one Woodin, [derivation](LITERATURE.md#the-infinite-game-is-equivalent-to-lightface-determinacy) |

For $k=3$ the first universal one-tree size is 551, and the three-play word problem requires at least 4,926. The latter bound already works with a single transmitted integer. This finite growth is consistent with the low upper bound for retaining a fixed finite set of entries. See [relay §§7–8](woodin-reply-table-relay.md#7-size-of-the-first-finite-interaction).

**Why the finite game is weaker.** For a list failing at every cut, try infinite defenses on longer and longer prefixes. At the first failed extension, the defending side fails honesty on that play. The tests for successful prefixes are analytic. Two rounds of countable iteration using Borel separation give a Borel coloring that prevents every forbidden triple from being assigned the tested color. Interior bits can split a long clause into triples, because the reference value at each boundary is exactly the corresponding prefix test. Borel determinacy supplies the public strategy. The proof allows the final coloring to change the honest choice at individual plays.

**Consequence.** Assuming ZFC is consistent, no PA proof can derive $\operatorname{Con}(\mathrm{ZFC})$ from these numerical principles, even for the full table and all finite lengths taken together. The earlier $\Pi^1_2$ hardness is a lower bound for a specific way of choosing a payoff that preserves all honest plays. The new proof avoids that requirement.

## Next steps

1. Start with [TRIPLES.md](TRIPLES.md). Check the simultaneous pair property (3), the trigger (4) on just the shorter suffix, and the three cases for (5). The proof works uniformly for all finite list lengths. [PAIRS.md](PAIRS.md) gives the earlier independent pair argument and a construction realizing every closed forbidden relation on one side.
2. For future candidates, test whether every failure has a sequence of nested analytic prefix tests with one common assignment satisfying the first failed step. If so, the same Borel coloring proof applies. Increasing the finite list length or transferring richer continuous data alone leaves this obstacle in place. A remaining question for this game is how far below ZFC one can lower its upper bound.
3. Keep [the earlier relay note](woodin-reply-table-relay.md) for the error-detection construction, the bound on numerical sizes and the independent upper proof. [The first note](woodin-cardinals-and-bounded-replies.md) gives the original control experiment. Its symbol $F$ denotes a different game with several cutoffs on one tree. That problem has an upper bound from uniform $\Sigma^0_1$ reflection over PA. It uses an exclusive final cap, which increases comparable board sizes by one.
4. The [literature review](LITERATURE.md) identifies precedents, theorem numbers and proof status. In particular, the feedback idea alone is not a novelty claim. The Woodin upper bound by forcing remains useful for comparison with the honest infinite game.

## Reproduce the finite checks

Run from this directory with Python 3.10 or later, standard library only, assertions enabled.

~~~sh
python3 check-woodin-duels.py
python3 check-woodin-relay.py
python3 check-woodin-pairs.py
python3 check-woodin-triples.py
~~~

| Script | Checked scope |
|---|---|
| [check-woodin-duels.py](check-woodin-duels.py) | 571 cuts, 112 small profile spaces, 12,540 minimax comparisons, 19,767 pointwise tables and 100,000 color comparisons |
| [check-woodin-relay.py](check-woodin-relay.py) | Small one-tree and two-tree examples, all cuts in the linked constructions through 43 and 4,925 for $k=2,3$, and error detection including 40,800 seeded tests of word timing |
| [check-woodin-pairs.py](check-woodin-pairs.py) | All 4,096 systems of same-color pair prohibitions on three points including loops, 1,087 satisfiable systems, 51,108 priority orders, and 43,008 checks on all 256 ternary relations on a two-symbol column |
| [check-woodin-triples.py](check-woodin-triples.py) | 28,900 periodic sequence pairs, 18,624 cases of signed clauses, 699,050 auxiliary bit assignments through length 10, and 200 systems of overlapping lists through length 12 |

These are finite sanity checks. They do not verify the infinite proofs or decide the numerical principles.
