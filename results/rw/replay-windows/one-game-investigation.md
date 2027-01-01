> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/one-game-investigation.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6), for the theorem and its consequence for Con(ZFC), sections 1 to 4, assuming Martin's published Borel determinacy theorem. The remarks on prior work in section 5 were not checked. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-s-zfc-proof-summary.md](../../../reviews/2026-12-31-claude-s-zfc-proof-summary.md).

# One public game is provable in ZFC

27 December 2026 · Research proof for review · Supersedes the open question in [the audit, §6](replay-windows-audit.md#6-a-cleaner-question-left-by-the-audit).

**Theorem.** ZFC proves $\forall d\ge0\,\forall k\ge1\,\exists N>k\,S(d,k,N)$ for the one-game replay rule below. This includes the single sentence with $d=k$. In particular, if ZFC is consistent, even the uniform statement cannot imply $\mathrm{Con}(\mathrm{ZFC})$ over PA.

The central observation is that all moves needed to maintain a *finite obstruction* can be found inside a countable collection of reals closed under arithmetic definitions. We can arrange for a single bit strategy to win with all the real quantifiers restricted to that same collection. A four-symbol Borel game supplies it.

## 1. The finite statement

A word has $N$ bits. A board is a function $G(x,y,z_1,\ldots,z_d)$ from $d+2$ words to a word. Its first $n$ output bits depend only on the first $n$ bits of the inputs. At the outset Keeper chooses A or B and one permanent strategy for that side in the alternating bit game $x_1,y_1,\ldots,x_N,y_N$, with A writing $x$.

Each of $k$ rounds starts with Challenger supplying any bit play compatible with this strategy. A and B then alternately write $z_1,\ldots,z_d$, one entire word at a time, starting with A. Keeper plays the chosen side and Challenger plays the other. Alternatively Challenger may resume any prior play immediately before any whole-word move, retaining the same public play and the exact preceding words. Save all such positions, including those newly reached on replays.

Append the output word as a row. Starting at $t_0=k$, Keeper chooses $t_{j-1}<t_j\le N$ at the end of round $j$. For side A every **earlier** row must have a 1 in $(t_{j-1},t_j]$. For side B every earlier row must have no 1 there. A row has its birth interval free. Let $S(d,k,N)$ mean that Keeper can complete all rounds on every such board.

For example, with $d=1$ let every output bit be $[x_1=(z_1)_1]$. A can always copy the opening bit in the whole-word move, so $N=2k$ suffices. When $d=0$ there are no whole-word moves or saved tail positions. Repeated bit plays are still allowed.

## 2. A single strategy with a common countable range for the quantifiers

For a real $r$ write
$$
 \mathcal A(r)=\{u\in 2^\omega:\ u\text{ is arithmetical in }r\}.
$$
This collection contains $r$ and is closed under finite joins, Turing computation and arithmetic definitions with parameters from the collection. In particular
$$
 r\le_T w\quad\text{and}\quad w\in\mathcal A(r)
 \quad\Longrightarrow\quad \mathcal A(w)=\mathcal A(r).
$$
Here $\le_T$ is Turing reducibility. We will use closure under arithmetic definitions to choose paths through certain closed sets in §3.

Fix any infinite causal board $G$, coded by the real $g$ listing its finite-prefix labels. For a set $C$ of binary streams define
$$
 P_C(x,y)\ \equiv\
 \exists z_1\in C\ \forall z_2\in C\ \cdots Q_d z_d\in C\
 \operatorname{Inf}(G(x,y,z_1,\ldots,z_d)),
$$
where $\operatorname{Inf}$ means that 1s occur at unbounded positions. At $d=0$ simply use $\operatorname{Inf}(G(x,y))$.

**Lemma.** There are $r$ with $g\in\mathcal A(r)$ and a side and bit strategy coded in $C=\mathcal A(r)$ such that against every opponent stream in $C$, the resulting play satisfies $P_C$ for side A, or $\neg P_C$ for side B.

**Proof.** Play an auxiliary infinite game. At turn $i$, A writes the pair $(x_i,a_i)$ and B then writes $(y_i,b_i)$. Each move is one of four symbols. Let $w=x\oplus a\oplus y\oplus b$ be the interleaving of the four streams. A's payoff is $P_{\mathcal A(w)}(x,y)$.

This is Borel. Enumerate all arithmetic formulas $\theta_e(n,w)$ with one number input and the displayed real parameter, allowing numerals. The functions $w\mapsto\{n:\theta_e(n,w)\}$ are Borel, since each coordinate is arithmetical. Their values enumerate $\mathcal A(w)$ with repetitions. Replace each real quantifier by the corresponding quantifier over $e\in\mathbb N$. At the leaves, the output is obtained by composing the Borel stream maps with $G$, which is continuous. Unboundedly many 1s is a countable intersection of open conditions on that output. The finite string of index quantifiers uses countable unions and intersections. No uniform bound on the arithmetic complexity of the formulas is needed.

By [Martin's Borel determinacy theorem](https://www1.cmc.edu/pages/faculty/MONeill/math188/papers/martin1.pdf), one side has a winning auxiliary strategy $\sigma$. Take $r=g\oplus\operatorname{code}(\sigma)$.

* If A wins, simulate $\sigma$ against B's pairs $(y_i,r_i)$, emitting only $x_i$ and retaining $a_i$ privately. This defines an ordinary A strategy. Its output at $i$ uses only B's earlier pairs.
* If B wins, simulate $\sigma$ against A's pairs $(x_i,r_i)$, emitting only $y_i$ and retaining $b_i$ privately. The current $x_i$ is available at B's turn.

Both policies are computable in $r$. One may define their answers on arbitrary public histories by recomputing the simulation from the opponent moves. For every opponent stream in $C$, the four-track play $w$ belongs to $C$ by closure. The fixed auxiliary track gives $r\le_T w$. Hence $\mathcal A(w)=C$ on every such play. The winning condition becomes precisely the one in the lemma, including the negated condition for B. $\square$

The extra track occurs solely in the proof. The finite board, the public game and its strategy have no additional moves. We do not conclude determinacy of $P_{2^\omega}$ on the original infinite board.

## 3. Why a finite obstruction survives the restriction to $C$

Fix $d,k$ and suppose no $N$ suffices. A board on which Keeper wins at some size remains winning on every extension. Project to the small board and pad newly chosen moves, retaining the cuts. Prefix preservation and replay of the same occurrences make this legal. The finitely branching tree of losing boards therefore has an infinite branch $G$ with every truncation of length $N>k$ losing. Include all prefixes through height $k$.

Apply §2 to this $G$. From now on work in the ambient ZFC universe and use only real moves belonging to the resulting $C$. Retain all natural-number cuts. A partial history is **bad** if its truncation at every sufficiently large $N$ loses for Keeper under the ordinary finite rules, with *all* remaining finite choices available. The minimum legal truncation must exceed $k$ and cover the cuts already made. Subdivide rounds into individual moves. A public challenge can be given by the free opponent stream, since the committed strategy supplies the rest of the public play.

The empty history is bad. The following facts justify continuing the bad history.

1. A fixed legal Keeper extension of a bad history remains bad. If the extension won at a sufficiently large finite restriction then Keeper could use that move in the previous position. This applies to the initial choice of strategy and to cuts as well.
2. At a Challenger turn, there is an extension in $C$ preserving badness. For each sufficiently large $N$, the choices giving a losing truncated continuation form a nonempty clopen set $E_N$ of infinite moves. Every finite opponent word extends. The choices can include an index from a finite menu of saved occurrences. By the same padding argument $E_{N+1}\subseteq E_N$. Membership at level $N$ is computed by a finite minimax search using the board and current history as oracles, and depends only on the index and the first $N$ bits of the new move.

For the second fact, the finite menu and the entire history are coded in $C$. Select the least index and then successive least bits so that the prefix still has extensions in $E_N$ for arbitrarily large $N$. This test is arithmetic in the history and $g$, by finite search at each $N$. It keeps succeeding by finite branching. The chosen stream is arithmetic in these parameters, since a finite list of preceding bit decisions can be checked by the same fixed arithmetic predicate. It belongs to $C$ and lies in every required $E_N$ by nesting. An index-only move is the finite special case.

This is the reason for using arithmetic closure. A principal Turing ideal alone need not contain a path through one of its infinite binary trees.

## 4. Contradiction

Choose the side and strategy of the lemma. Every compatible public play supplied by the preceding procedure satisfies the appropriate polarity in $C$. At a whole-word boundary keep the corresponding remaining quantified assertion true over $C$. A Keeper move is existential in that polarity, so choose one witness from $C$. Challenger moves are universal, including each move after a replay. The earlier witnesses remain valid because the boundary retains all the inputs on which the residual assertion depends. Only actual finite histories are involved. No global function selecting real witnesses is necessary.

All completed A rows have unboundedly many 1s. For B the 1s of every row are bounded. In an A round increase the cut to include a fresh hit of each older row. In a B round increase it past all 1s of the new row as well, maintaining the invariant that the previous cut was already beyond all the 1s in older rows. The free birth interval is used here. This reasoning also works at $d=0$ directly from the lemma.

Use §3 at each step, so the history remains bad. After $k$ rounds its finitely many successful tests survive any truncation covering the last cut. This contradicts badness.

Everything above is a single argument in ZFC with $d,k$ arbitrary natural numbers. The payoff is obtained by finite recursion on $d$ using countable operations on Borel sets, so the argument proves the uniform assertion. The least board length and any sharper arithmetic upper bound are separate questions.

## 5. Scope and prior work

The main idea comes from [Gabe Goldberg's answer to Noah Schweber, *A game with boldface strength*](https://mathoverflow.net/questions/279891/a-game-with-boldface-strength/279905#279905), using the Kechris–Solovay method. Compare [Koellner and Woodin, *Large Cardinals from Determinacy*, Theorem 6.6 and its proof](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=150). Goldberg uses principal Turing ideals and a game selecting a failing definition. Here a fixed payoff suffices, arithmetic closure gives paths through the trees of bad moves, and the remaining argument uses finite inspection histories. No claim of priority is made.

This resolves the ZFC question in [the earlier audit](replay-windows-audit.md) for one game. It is compatible with its proposed lightface lower bound. The argument finds a collection $C$ for one externally fixed $G$. If further boards depending on previous responses can be introduced, reapplying the lemma may change $C$, potentially falsifying the old tail assertions. The proof gives no ZFC collapse for the original unrestricted replay principle.

**Decision. Redirect.** A single side and strategy with this finite replay test is too weak for the large-cardinal target. A future variant would need a genuine operation tying new commitments to earlier ones tightly enough to avoid the arbitrary new tables in the audit while evading the common arithmetic closure used here.

