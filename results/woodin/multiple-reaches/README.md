> **Provenance.** Imported 2026-12-31. Source: branch cardinals/woodin-multiple-reaches, commit ec225533b749, path jobs/2026-12-26-woodin-multiple-reaches/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped, inventory of files outside this folder cut, headings renamed. Not peer reviewed.

# A ZFC upper bound for the Woodin row game

26 December 2026 · [Detailed proof](woodin-multiple-reaches.md) · [Finite checks](check-woodin-reach.py) · [Original project question](../../program/questions-by-cardinal/README.md#woodin)

**Result.** ZFC proves $W_{\mathrm{reach}}$, the finite game in which an address supplies several increasing maps with the same first moved point. The construction works even if every previously filled entry at every earlier address must survive a move. This closes the question left by [the single-shift construction](earlier/woodin-row-copies.md).

The result rules out this game as a route to independence from ZFC. It still has substantial arithmetic strength. Write $D_d$ for the assertion that, for each $k$, there is a bound on lengths of descending lists of ordered trees with one $d$-ary constructor, under the order in [§7](woodin-multiple-reaches.md#7-a-finite-upper-bound-with-no-shifts), where the tree at index $i$ has depth at most $k(i+1)$. The proposed reductions give

$$
\mathsf{PA}\vdash D_5\longrightarrow W_{\mathrm{reach}}\longrightarrow D_3.
$$

The exact strength between those bounds is open here. These are mathematical proof drafts. The programs test finite instances. There is no machine formalization or claim of priority.

## What a move has to accomplish

The motivation comes from choosing one critical point for a predicate and using embeddings with that same critical point at different strengths. The predicate can code all the earlier maps. After applying an embedding, part of the earlier system is still available on its original inputs and the whole system is available on the images. [The Woodin upper proof](earlier/woodin-row-copies.md#7-the-multiple-reach-candidate) explains how those two prescriptions can coexist.

The finite game retains the following features.

* Positions form a finite linear order. The address $u$ is a triple of positions, ordered lexicographically. It has a start $c_u>\max u$ and shifts $J_{u,t}$ indexed by reaches $t\ge c_u$. Each shift first moves $c_u$ and sends it past $t$. A shorter shift fixes the head of a longer one at the same address.
* Each round expands the table by a prescribed number of fills. The player then chooses a registered shift $e=J_{u,t}$. It has to act as already specified on its filled inputs.
* Copy the entire table along $e$, including the addresses and reaches. Also keep the earlier part generated from positions through $t$ in place, strictly below the new head $e(c_u)$. Coincident prescriptions must agree.
* After the unrestricted first copy a branch continues if the chosen start is below the preceding head. A final choice must still admit a legal copy. For each fill parameter the keeper must exhibit a finite tree covering all player choices.

[Section 1](woodin-multiple-reaches.md#1-the-game-being-proved) specifies the exact rules. No score, external search procedure, or test of satisfaction of a logical theory occurs in the game.

## Why the crossing looked promising

Let $p<q$ be starts at two increasing addresses $v<u$. There is a short shift $A=J_{v,p}$ fixing $q$, a longer shift $L=J_{v,q}$ moving it, and the later shift $B=J_{u,q}$. On a sufficiently filled table the laws force

$$
A(q)=q,\qquad p<A(p)<q<L(p)<L(q)<B(q).
$$

No iterate of $A$ can act like $L$ on $q$. When $B$ is played, the earlier table keeps the old $L$ at reach $q$. The copy has another shift at the same start $p$ with reach $B(q)$. This demands

$$
J'_{v,B(q)}(B(x))=B(L(x))
$$

on the old filled inputs. At the next fill the surviving old shift must fix $B(q)$ while its companion moves $B(q)$. Both are available for the next choice. The single-shift simulation left all later roots fixed, so it missed this interaction.

## How the proof resolves it

A position is represented by a finite term. When an active input $x$ is moved at $(u,t)$, the new term $P(u,t,x)$ records enough to undo the map. At addresses earlier than $u$ the action is recursive on the arguments of the term. The block lemma in §3 determines exactly where these two behaviors apply.

Here is the proof in three identities, with $g$ the finite change of labels for the chosen copy.

| Identity | What it ensures |
|---|---|
| $g(J_{u,t}(x))=x$ | Every copied position has its original pre-move label. |
| $g(J_{v,s}(x))=J_{g(v),g(s)}(g(x))$ for $v<u$ | The surviving entries are also canonical, even when their addresses, reach indices and inputs all move. |
| $g(h_{u,t})=c_u$ | The new head has the label of the chosen start. Continuing choices give strict descent in one fixed well-order. |

The second identity is the critical compatibility test. For example, when copying at $q$ in the crossing, the old $q$ gets a fresh mark $m$ with $p<m<q$. Its image $B(q)$ gets label $q$. Now the shift at reach $m$ fixes the position labeled $q$, while the one at reach $q$ sends it to $P(v,q,q)$. The same label $p$ still names their common start.

The solution works because the copy only needs to act recursively on the old data at **earlier** addresses. At a later root it can treat a term as one position and move it as a unit. Preserving arbitrarily much earlier data does not remove that freedom.

## Reproducing the checks

From this directory use Python 3.10 or later with assertions enabled. All programs use the standard library.

```sh
python3 check-woodin-reach.py
for script in earlier/check-woodin-*.py; do
    python3 "$script" || exit 1
done
```

The main checker includes the crossing after copying, four successive relabelings, 171 shifts and 57 choices of copy. It checks 1,824 inverse equations, 112,736 transport equations and 116,638 comparisons using a separate implementation of the five-ary tree order. In 4,140 transport checks all of the address, reach, input and output change.

The final test explicitly merges the two prescriptions. It checks all 65 terminal choices after the unique first move at $n=1$ and all 28 first moves at $n=2$. Only the $n=1$ strategy tree is covered in full.

## Earlier results

The first two files above are the main proof and checker. The earlier experiments are included to distinguish the failure mechanisms. Their infinitary equivalences and consistency bounds are proposals for review. Each row links to its own proof or calculation.

| Investigation | Result and scope | Check |
|---|---|---|
| [Binary words](earlier/woodin-binary-words.md) | A proposed characterization of Woodinness using two child operations on selectors. Finite periodic versions admit compression. | [Word tests](earlier/check-woodin-binary-words.py) |
| [Interval searches](earlier/woodin-intervals.md) | Replaces child operations by directed interval searches. With arbitrary additional selectors the finite behavior depends sharply on the number of directions. | [Interval tests](earlier/check-woodin-intervals.py) |
| [Increasing piles](earlier/woodin-deals.md) and [score audit](earlier/woodin-deals-audit.md) | The known consistency lower bound uses a recursive score inherited from a Friedman construction. Removing that score gives a primitive recursive construction. | [Deal tests](earlier/check-woodin-deals.py) |
| [Single shifts](earlier/woodin-row-copies.md) | Woodin upper proof, Goodstein reduction, single-shift simulation and the original formulation of multiple reaches. | [Single-shift tests](earlier/check-woodin-row-copies.py) |
| [Multiple reaches](woodin-multiple-reaches.md) | The ZFC proof, the full crossing and the arithmetic bounds. | [Multiple-reach tests](check-woodin-reach.py) |

For the older linked-replies investigation, see [its own folder](../linked-replies/README.md).

## Next steps

For a proof audit I would start with the block lemma and the transport argument in §§3–5. Check in particular that the test for moving an input remains true after its root changes and that the temporary completion never becomes an extra retained entry. The reduction to $D_5$ is a separate argument. The direct ZFC proof does not depend on the quantitative slowdown.

For the large-cardinal program I would set this family aside. A future candidate should specify which part of the interior of a later term must still be visible when an earlier map moves it. Before adding such a requirement, check that genuine Woodin embeddings supply it. Merely keeping more earlier entries, changing the fixed arity, or letting the player request longer reaches still admits the present construction.
