> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-three-colors, commit 640fcc1b1ecb, path jobs/2026-12-27-rw-three-colors/QUESTIONS.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The claim in "Why the reformulation is exact" that PA proves the three-questions sentence equivalent to RW is checked by a second reader (Claude, claude-opus-5-6). Changes at import: 1 link remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-rw-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md), for that claim only.

# Three questions

27 December 2026 · [Matrix checkpoint](MATRIX.md) · [Earlier reductions](UNIFORM.md) · [Project criteria](../../../method/criteria.md)

## A finite question

You are given three yes-or-no questions about a binary $k\times 2n$ matrix. Choose Odd or Even.

Play $k$ times. Fill a matrix row by row, taking turns writing bits, Odd first. **The first time you reach any sequence of complete rows, publish your strategy for the next row.** It binds you whenever those rows recur.

Can you guarantee a column of yours at which, in **every** play, the number of questions settled by the columns so far has your parity?

More precisely, does every $k\ge1$ admit $n\ge1$ for which you can do this for any three questions? The empty sequence counts, so the first row also has a single published strategy. A strategy for a row specifies your bit at each of your turns as a function of the preceding bits in that row. When first publishing it you know the whole previous game history. Questions are arbitrary functions to $\{0,1\}$, public from the start. A question is settled when all binary matrices agreeing through the specified column have the same answer, including matrices incompatible with your strategy. The column is common and can be chosen at the end.

**Example.** For $k=n=2$ ask for the top left bit, the bottom right bit and the parity of the last column. Choose Odd and always write zero. Column 1 settles exactly the first question in both plays. Any Odd strategy works for this example.

**One, two, three.** One question takes four columns. Solve the alternating game on a single matrix with Even winning if the question is unsettled at column 2. If Odd wins, column 3 works by persistence. Publish the winning row strategies for all plays. Two questions are automatic for Even at the final column. Three give the full strength of Replay Windows. With any number of questions, dropping the requirement that the column be yours makes a fixed column work by the same single-game backward induction.

## Why the reformulation is exact

Let $q_t(x)$ count the questions settled through column $t$. It is determined by those columns, is nondecreasing along paths, and ends at 3. These are **all** the constraints on a profile in $\{0,1,2,3\}$.

Think of prefixes of columns as a tree with $2^k$ children at every internal node. For any such prescription $q$, label each node by a binary word of length $q$ extending its parent's word. Number the children starting at zero. Append copies of bit $i\bmod2$ to reach the prescribed length at child $i$. At the leaves we have three answers. At a node of length $j$, its first $j$ answers are settled. For any later answer, either some child still leaves it open, so it varies by induction, or all children fix it and children zero and one disagree. The root can be assigned length zero when only positive levels were specified.

Consequently one can count **either all settled answers or just the initial run of settled answers**. On the constructed instances the settled answers always form an initial segment.

Write $h_t$ for the number of possible colors in [the checkpoint](MATRIX.md). The entire translation in either direction is

$$q_t=4-h_t.$$

This preserves parity. From colors to questions use the binary labeling just proved. In the other direction realize the prescribed palette sizes by giving each child a cyclic interval of its requested size in the parent's palette, starting at the child's index modulo the parent size. The children cover the parent when $2^k\ge4$. For $k=1$ pad by playing a second, ignored row. As in [the checkpoint, §1](MATRIX.md#1-recovering-the-offers-from-the-score), published strategies for a row are exactly the maximal sets of rows whose pairwise common prefix lengths have your parity.

In the notation there the question game at fixed dimension $k\ge2$ is equivalent to $V_4(k,k,n)$ **at the same width**. To get $V_4(d,r,n)$ take $k\ge\max(d,r,2)$ and ignore extra trailing rows. Complete each play with fixed legal choices and use extra plays as fillers. All repeated prefixes keep their strategies. The upper reduction works for all these parameters. Thus this is an equivalence of the single diagonal sentences over PA.

## One Boolean function

Instead give just one Boolean function of the $k$ rows. At column $t$, fix those first $t$ columns and count the rows the resulting function **ignores**. A row is ignored if changing its remaining bits can never change the value, whatever the other remaining bits. Use that count in place of the number of settled questions. This again gives exactly RW. Even $k$ are automatic at the endpoint, so one can just ask for odd $k$.

For the upper direction the number $I_t$ of ignored rows is nondecreasing, is determined by the prefix and ends at $k$. For odd $k$ use the palette size $k+1-I_t$, of the same parity, ending at 1. The branching $2^k$ suffices. For the lower direction start with any four-coloring on $d$ rows of width $N=2n$. Pad its data to an even number $D\ge d$ of rows, and add three more rows $z_1,z_2,z_3$. For data $x$ use the Boolean function

$$
 f(x,z)=\bigoplus_{a=1}^D x_{a,N}
 \ \oplus\
 \bigoplus_{i=1}^3\ \bigoplus_{j=2}^N
 [h_{j-1}(x)>i]\,z_{i,j}.
$$

Here $\oplus$ is addition modulo 2. At any $1\le t<N$ all data rows matter by flipping the last bit. No coefficient reads that bit. Row $z_i$ matters exactly when $h_t>i$. If so flip bit $t+1$, and if not all later coefficients vanish on the entire cell. Hence $I_t=4-h_t$ until the end, and $I_N=D+3$ has the parity of $h_N=1$. Use any sufficiently large even $D$ to allow enough plays and simulate the old game on the first $d$ rows. This also proves equivalence if only the **trailing** ignored rows are counted.

An alternative with no parity restriction on $k$ uses the **least positive** number of initial rows on which the restricted function depends. Its value decreases to 1. Use odd $D$ in the construction, giving $D+h_t-1$ before the last column and 1 at the end.

### A geometric consequence

In each cell one can instead count the **codimension of a largest checkerboard**. Choose two possible rows in each of $s$ coordinates, one in every other coordinate, so that switching any one choice always changes the answer. Maximize $s$ and score $k-s$. The maximum cannot increase on restriction, and ends at zero. For the reverse reduction above, independently flipping the $D$ final data bits and the $h_t-1$ active marker bits at position $t+1$ gives a checkerboard of dimension $D+h_t-1$. No larger one exists since the other rows are ignored.

The same argument works with $k$ minus any nonnegative integer measure of the restricted function which decreases under restriction, is at most its number of essential arguments, and attains $s$ on parity of $s$ independently switchable bits. For example, the deterministic decision tree depth with queries of whole rows works by the usual adversary argument for parity.

### Linear algebra

Use any function with values in $\mathbb F_2^3$. Count the dimension of the space of linear functionals on the output which are settled through column $t$. Equivalently, score the codimension of the affine span of all possible outputs. This lies in $[0,3]$, increases weakly and ends at 3. Every such prescription is realizable for $k\ge3$. In the binary labeling construction, at a node of length $j$ assign its children all $2^{3-j}$ possible remaining words cyclically, truncating each child's word to its required length. By induction each child realizes its entire remaining subcube in its descendants, so the parent realizes its entire subcube too. The affine codimension is exactly $j$.

There is also a version in which the function is an involution on the input matrices themselves. Score the length of the forced initial segment of the first output column, read downwards. This measure ends at $k$, so for odd $k$ the same palette argument works and even $k$ are automatic. Conversely, take an even number $D$ of data rows as above and append three rows. Add the three answers of the initial-run version to the first bits of the three extra rows modulo 2, leaving all other entries alone. This map is its own inverse. At every positive column the forced length is $D+q_t$. Thus even allowing only involutions which can change three fixed entries is enough.

## What returning to Woodin suggested

In the [predicate formulation of Woodinness, §§5.4–5.9](https://karagila.org/files/LC-2025.pdf#page=30), the parameter $A$ is arbitrary, but one critical point can be used for agreement with $A$ up to each requested height. This suggested measuring **how far agreement goes**, and keeping a common cut across many demands. This is a design analogy. The actual reduction comes from the determinacy side. [Aguilera, Müller and Schlicht, Theorem 2.1](https://arxiv.org/pdf/2011.04947#page=2) record the equivalence of projective determinacy with determinacy of all clopen games of lengths $\omega\cdot k$ for finite $k$. The finite words in our game form successive stretches of alternating bits. The column test cuts across those stretches. A single published strategy faces several continuations.

A simple collapse test is to let each play pick its own column. Solve a single game in which Odd wins if the settled count is odd at some odd column. If Even wins, the counts at odd columns are all even. Among three odd columns two successive ones then have the same count, so the intervening even column works. The winning side can use the resulting fixed strategy on all plays. Thus six columns suffice for this relaxation.

I found related work on the minimal prefix coloring, finite games and determinacy [in the checkpoint](MATRIX.md#5-other-views-and-scope), but no exact previous version with three Boolean questions. Search by forced output bits, online Ramsey games and Boolean restrictions did not settle priority. The witness supplies strategies for ordinary strings. No finite model or truth predicate is requested. The existing [RW bounds and caveats](UNIFORM.md#interpretation-and-prior-art) transfer, including the external input in the one-Woodin consistency implication. These are paper reductions, not new Lean theorems or an exact consistency-strength calculation.

**Decision.** Continue. The main question left by this formulation is whether one really needs to publish the whole strategy at the beginning of each row.
