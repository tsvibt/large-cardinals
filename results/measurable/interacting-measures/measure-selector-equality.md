> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/measure-selector-equality.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A parameter that survives descent through normal measures

*Research note · December 24, 2026*

The earlier small-witness argument considered existential patterns among strict predecessors, with no saved relation to the starting point. Here is a different experiment. Use a single function selecting a local measure and let successive ultrapowers read **the same function**. Its two observable effects are the existence of a path and the equality of two returned values. They have markedly different finite behavior.

The following is my proposed reduction. No priority claim is intended. The finite problem permits a varying rule, a global test, and a chosen selector. This distinction is important for the search for a single natural independence statement.

## 1. An operation on actual measures

Take a coherent sequence of normal measures through $\kappa$ with $o(\kappa)\ge\omega$, and write $U_i=U(\kappa,i)$ for finite $i$. As in [1], in the ultrapower by $U_i$ the sequence at $\kappa$ has exactly the first $i$ entries.

A selector $f$ on $\kappa$ chooses at $\xi$ either a measure in the local sequence at $\xi$ or a distinguished undefined value. At $U_i$ read the selector by
$$
R_f(U_i)=j_{U_i}(f)(\kappa)=[f]_{U_i}.
$$
By coherence this is either undefined or some $U_j$ with $j<i$. In the defined case, for every $X\subseteq\kappa$,
$$
X\in R_f(U_i)
\quad\Longleftrightarrow\quad
\{\xi<\kappa: f(\xi)\text{ defined and }X\cap\xi\in f(\xi)\}\in U_i.
$$
This uses $[\,\xi\mapsto X\cap\xi\,]_{U_i}=X$. So a later observation of a set can be pulled back through the selector to the original measure.

The same $f$ can be read again at the returned $U_j$. Even inside the original ultrapower the restriction $j_{U_i}(f)\upharpoonright\kappa$ is the original $f$, since every local value has rank below $\kappa$. For instance for a second selector $g$, define $(f*g)(\xi)$ to be $[g\upharpoonright\xi]_{f(\xi)}$ when defined. Use the undefined value if either step fails. On the finite indices
$$
R_{f*g}=R_g\circ R_f .
$$
Indeed in the first ultrapower the second computation uses $g$ on $\kappa$ and the returned measure. The displayed membership equation is absolute there because every subset of $\kappa$ is present. Alternatively, in the coherent sequence the assertion that the second answer has a particular finite index is just a test of membership of a set of local indices in the returned measure.

**Exactly which maps arise?** Every partial strictly decreasing map on a finite initial segment of the indices arises, even simultaneously on all finite indices for a specified map on $\omega$. For $r(i)=j$ choose $f(\xi)=U(\xi,j)$ when $o(\xi)=i$ and leave undefined inputs undefined. These disjoint strata have measure one for their respective $U_i$. In particular there is a canonical $L$ selecting the last local measure at positive finite length. It sends $i$ to $i-1$ and is undefined at zero. The set of choices available is very large. This will also be the limitation of the construction.

## 2. A finite decision problem

Take a nonempty chain $0,\ldots,N-1$, its partial predecessor $L$, and one unknown partial map $R(i)<i$ wherever defined. A word is a composition of $L,R$, undefined after the first failed step. Words start at the current point. An input consists of two Boolean tests, one required at every point, one required at the last point. Is there a finite chain and choice of $R$ meeting both?

**Claim A.** With atoms saying only that a word is defined, the problem is decidable with a computable witness bound.

**Claim B.** Allow equality of two defined word endpoints. The problem is then recursively enumerable complete. In fact one form of endpoint comparison suffices, $L^b(R(i))=R(L^b(i))$ for a block length $b$ specified by the instance. All other tests can be made with definedness alone.

These are claims about varying finite tests. They are not claims about the consistency strength of the existence of a measurable cardinal.

### Proof of A

Close the tested words under removal of the first move, including the empty word. If there are $m$ resulting words, the vector of definedness bits at a point takes at most $2^m$ values. When building a chain upwards, record the most recent vector, or an initial marker, and the set of all vectors seen. A next point uses the last vector for $L$, and for $R$ can choose any previously seen vector or undefined. These data determine its new vector. Discard transitions failing the universal test and accept a nonempty run when its last vector passes the last-point test. Each abstract transition is realizable by choosing any witness for the selected vector. A shortest accepting run never repeats a state, so $(2^m+1)2^{2^m}$ bounds the length. The same proof handles finite colours if vectors also record the tests of colours at endpoints.

### Proof of B with temporary colours

Reduce the blank-input halting problem for deterministic one-tape machines on a one-sided tape. Use a fixed left wall convention and a halting state. For now allow finitely many colours and tests of them at a word endpoint. The following finite local conditions are Boolean combinations of such tests. They describe consecutive rows, ordered from left to right within a row, in order of increasing chain index.

1. Mark starts and ends. Index zero starts a row. At other indices a start is equivalent to the preceding index being an end. The last point is an end. Each row has length at least two. Copy a flag along each row saying whether it is initial. Exactly on initial rows $R$ is undefined. Each initial row is blank, with the start state and head only at its leftmost cell.
2. On every other row $R$ is defined and preserves **and reflects** the start and end flags. At each nonstart $i$ in such a row require
$$
L(R(i))=R(L(i)).
$$
Consequently each noninitial row maps consecutively onto one whole earlier row of the same width. The image starts at a start, advances by one per step and ends at an end. Its starting index is strictly smaller. Skipping rows is harmless.
3. Each cell records a tape symbol and optionally a state marking the head. Require the current row to be the one-step successor of its image row. For an interior cell the next symbol and head data are determined by the previous three neighbouring cells. Check this at the **right neighbour** of the current cell. The three source cells can then be read by $R$, $R\circ L$, $R\circ L^2$, with the target at $L$. Require the test only when all three cells are in the same row, as recognized by the two start flags. Check the left boundary at the second cell and the right boundary at the last, with the missing neighbour replaced by a wall. Forbid any move through the right boundary and any transition from an already halted row. All tests are finite tables obtained from the machine's transition function.
4. Copy a final flag along a row. Require it at the last point. In every flagged row require that any head present be in the halting state.

Every row is a genuine reachable configuration by induction on its starting index. In particular it has exactly one head, so the last test cannot hold vacuously. Conversely a halting computation fits by choosing a sufficient common width with a spare blank cell on the right and mapping each successive row to the preceding one.

### Removing all auxiliary colours

Use $k$ bits for the combined colour and replace each point by a block of length $b=6+2k$. The bits below describe **definedness of $R$** at successive physical points, from low to high index.

- Begin with $0,1,1,1,0$.
- For each colour bit $c$, append $c,0$.
- Append one pointer slot. Here $R$ goes to the last slot of the target block, or is undefined.

A block endpoint is recognized from the five-bit header at the prescribed offset behind it, also requiring all $b$ positions to exist. At each recognized endpoint require correct formatting including the zero separators, a valid colour, and either exactly $b-1$ predecessors or a recognized endpoint $b$ steps back. Require the final physical point to be a recognized endpoint. Chaining backwards forces a partition from the first point. Conversely well-formatted blocks have no accidental triple of consecutive ones outside the header. Every specified nonpointer one can be realized by choosing the immediate predecessor, since the first physical bit is zero.

At endpoints require each defined pointer to hit another endpoint. Translate the earlier tests by replacing logical $L$ with $L^b$ and reading colours through the fixed offsets. Apply the universal test at endpoints and the last-point test at the physical last point. Only the commuting square uses equality. The construction is effective in the machine description. Conversely one can enumerate all chain lengths and partial decreasing maps and check both tests, proving recursive enumerability. A computable bound on the least witness in positive instances would decide halting.

## 3. What has been isolated

Even given the predecessor, a global constraint and an arbitrary shared selector, a bounded list of path-existence observations has a finite summary. Equality of the returned objects changes that conclusion. In the square, the predecessor of the selected measure must agree with what **the same selector** does at the predecessor of the original measure. Replacing either call by an unrelated existential choice loses that constraint.

There is a cost. Coherence realizes every decreasing selector, including those encoding computation histories. Accordingly the reduction detects expressive power supplied by the chosen parameter and the changing tests. A better target for the large-cardinal program would generate the selector from the measures by one fixed operation, leaving no arbitrary transition data to supply.

[1] Golshani and Poveda, [The tree property at double successors of singular cardinals of uncountable cofinality with infinite gaps](https://apoveda.scholars.harvard.edu/sites/g/files/omnuum10651/files/apoveda/files/1808.06390-2.pdf), Definition 2.1. The two finite decision arguments above are included in full.
