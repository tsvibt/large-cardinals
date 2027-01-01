> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/arrow-insertion-and-determinacy.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Two insertions and a descending subsequence

Research note • December 24, 2026

**Result.** I get a small finite principle equivalent over Peano arithmetic (PA) to the ordinary Kirby–Paris Goodstein theorem. The jump occurs between one insertion per round and two. The rule uses no externally supplied coloring, strategy, model, ordinal or clock. The proof below is a research argument, checked in part by computation, without formal proof verification or a claim of priority.

**Scope.** This reaches uniform Σ₁ reflection for PA. It gives no Woodin-level lower bound. Sections 6–8 explain exactly how the same insertion operation enters analytic determinacy and where the finite version loses the crucial quantifier.

## 1. The entire finite principle

Start with n tokens in a line. Every token except the first points to its immediate predecessor.

**Insertion.** Choose a token Y whose arrow lands on a token P other than the first token. Insert a new token immediately before Y. Its arrow points to the immediate predecessor of P. No existing arrow changes its target.

**Round.** Make two insertions. Mark the second new token. Each new mark must lie strictly left of the previous mark. The first mark is unrestricted.

> **For every n there is a bound on the number of rounds possible from n tokens.**

There is no appending. A mark stays on its token as the line grows. The only choice at each insertion is Y. The bound is uniform over all choices. For fixed n and r one can check all attempts at r rounds by finite search, so the assertion has the form ∀n ∃r with a primitive recursive test.

For example, start with A,B,C,D pointing left to their neighbors. Insert X before D. It points to B, since D points to C. Now insert Y before X and mark it. Y points to A. The resulting order is A,B,C,Y,X,D. The next round's first insertion can create a fresh opportunity to the left of Y, including by inserting before C.

With just one insertion per round, marking each one, the exact maximum for n ≥ 1 is

> (n−1)(n−2)/2.

Number the initial tokens 0 through n−1. In the gap before token j the first mark can point at most to j−2. Subsequent marks in that gap have to point successively farther left. All previous insertions lie to the right of the new mark, so targets are original tokens. This gives at most j−1 marks for j ≥ 1. Exhaust the gaps from right to left to attain the bound. The two-insertion maxima for n = 1,2,3,4 begin 0,0,1,5.

## 2. Two simplifications used in the proof

**Relax the arrows.** Allow arbitrary strictly leftward setup arrows. At insertion before Y, allow the new arrow to point anywhere strictly left of Y's target. This does not enlarge the set of possible sequences of chosen gaps. Replay a relaxed run from the prescribed setup, each time choosing the same gap and assigning the prescribed rightmost legal target. Every target stays at least as far to the right as its relaxed counterpart. This invariant persists under insertion, so every requested move remains legal.

**Use finite terms.** For the reduction, a term is a finite non-increasing list of terms, compared lexicographically with a proper prefix smaller. The empty list is 0. A list with entries β₁,…,βₖ denotes the ordinal sum of ω raised to those exponents, in that order. Repetition represents a coefficient. The terms are the usual Cantor normal forms below ε₀. Height is zero for the empty list and one plus maximum entry height otherwise. Maximum coefficient includes all nesting levels.

For base b ≥ 2, terms with maximum coefficient below b are exactly hereditary base-b expressions with the base replaced by ω. Their comparison agrees with comparison of the numbers. One ordinary Goodstein move increases the base by one and subtracts one from the resulting positive integer. In terms this takes the **largest smaller term** allowed by the new base. Zero terminates the process. These claims follow recursively from positional notation. No transfinite induction is needed to manipulate finite terms.

## 3. Upper bound from Goodstein termination

Give the first token rank 0. Rank the initial tokens in order from left to right. Use the same rule for each new token X with immediate predecessor L and arrow target P at the moment it is created.

> rank(X) = rank(L) + ω raised to rank(P).

The sum deletes all trailing exponents smaller than rank(P) from the list for rank(L), then appends rank(P). The ranks of old tokens stay fixed. The new rank is above that of L. If there is a right neighbor Y, its last exponent is the rank of its target, strictly greater than rank(P). Adding the indicated power to anything below rank(Y) stays strictly below rank(Y). This follows by comparing the first differing entries of the lists, or by inspecting the last summand of rank(Y). Thus the ranks increase strictly along the line, including after all insertions.

The marked ranks α₀,α₁,… therefore decrease strictly. Every coefficient and the height of each rank at creation are at most the number of tokens present. This follows by induction since each new sum appends one exponent. In particular the coefficients of αᵢ are at most n+2i+2.

Here are explicit details for getting a *uniform arithmetic bound*. Replace each αᵢ by two successive terms

> ω raised to αᵢ, taken twice as a sum, then ω raised to αᵢ once.

This is a strictly decreasing list, since αᵢ > αᵢ₊₁. Let T₀ = 1 and Tⱼ₊₁ = ω raised to Tⱼ. Prepend the n+3 terms T₂ₙ₊₆ down through Tₙ₊₄. They have coefficients 1 and dominate the first pair by its height. With positions starting at 0, the term at position j now has all coefficients strictly below j+2.

Consequently the ordinary Goodstein run starting at the base-2 evaluation of T₂ₙ₊₆ lasts at least as long as this list of positive terms. At each step it takes the largest permitted smaller term, so induction gives the comparison. This provides a bound depending only on n, even though the original play had arbitrary choices.

## 4. Lower bound by constructing long plays

The challenge is to keep the marks moving while making at most **one** preparation move per round. A construction with arbitrarily much preparation time would prove nothing about this rule.

### 4.1 A slow descent that dominates Goodstein

Start from the hereditary base-2 term for m. At stage i use b = i+3. Define S(a,b) for positive a by inspecting its last summand, retaining the prefix before it.

- If the last exponent is 0, delete that summand.
- If it is a successor γ+1, replace this last summand by b copies of ω raised to γ.
- If it is a nonzero limit δ, replace the last exponent by S(δ,b).

For terms, a successor ends in a zero entry and its predecessor drops that entry. In particular these are entirely finite instructions.

**Comparison lemma.** S(a,b) is strictly below a and at least every smaller term whose coefficients are all below b. For limit a the latter inequality is strict.

For a successor the assertion is immediate. For a limit, write a as its prefix followed by the last power. A competing term below the prefix is already smaller than the result. Otherwise it extends the prefix or equals it. If the last exponent of a is γ+1, the competing tail can start with at most b−1 copies of the power with exponent γ, followed by smaller powers. It loses to b copies. If the last exponent is a limit δ, the competing tail's first exponent, if present, is strictly below S(δ,b) by the strict part of the same lemma at smaller term height. This proves both clauses.

Put a₀ equal to the initial term, and aᵢ₊₁ = S(aᵢ,i+3) while positive. At each step the next ordinary Goodstein term has coefficients below i+3 and is smaller than the current slow term so long as the Goodstein run is active. Induction shows that this slow descent lasts at least as long as the ordinary one. Its height never exceeds h, the initial height.

### 4.2 A line can grow the terms it needs

Reserve four initial tokens d₀,d₁,d₂,Z in this order, with ordinary neighbor arrows. Z represents the empty term. To the right of Z keep a region of tokens representing positive terms, in increasing term order. A positive term points to its last exponent. Keep the region closed under prefixes and entries of represented terms.

To install a missing term x, first install the prefix omitting its last entry, and its last exponent. Then place x in sorted position. During setup one may simply arrange the resulting finite collection in order. During play all requested new terms are below the original term, so each has a right neighbor y in this region.

**Legality.** The prefix of y omitting its last entry already occurs. It is strictly smaller than x, since x is missing and there is no token between x and y. Thus x extends this prefix and its next entry is strictly smaller than the last entry of y. All subsequent entries of x are at most this new entry. In particular the target for x lies strictly left of the target of y. The target is also below x, since an exponent is smaller than its containing nonempty term. This proves legality under the relaxed rule.

**Cost.** Once a is represented, S(a,b) costs at most b+h further insertions. A successor uses an existing prefix. Replacing the last summand by b copies adds at most b successive prefixes, since γ is already a prefix of γ+1. Recursing into a limit exponent costs at most one more new token on each return. No enumeration of all smaller terms is required.

### 4.3 Keep marking while preparing the next term

Start with the region for a₀ including all its required subterms and prefixes. Append in the setup an anchor A₀ pointing to a₀, and then h+6 spare tokens each pointing to d₂. These setup arrows use the relaxed version of the rule.

At stage i there is an anchor Aᵢ pointing to aᵢ and a block of s = h+i+6 spare tokens just to its right. This block lies to the left of every previous mark. Process the spares **from right to left**. Each supplies two marks.

1. Insert immediately before the spare, pointing to d₁. Mark this new token.
2. Insert immediately before that mark, pointing to d₀. Mark the new token.

Each of these is the second insertion of a separate round. All 2s marks move strictly left. Use the first insertions of these rounds, in order, to do the following work.

1. Install aᵢ₊₁ in the term region, using at most i+3+h moves.
2. Insert Aᵢ₊₁ immediately before Aᵢ, pointing to aᵢ₊₁. This is legal by strict decrease.
3. Insert s+1 new spares immediately before **Aᵢ**, each pointing to d₂. They end up between Aᵢ₊₁ and Aᵢ, safely left of every current mark.
4. Spend any unused moves immediately before d₂ pointing to d₀. The arrow from d₂ still points at d₁, so this can be repeated.

The work costs at most (i+3+h)+1+(s+1) = 2s−1 moves before padding. The next block is therefore ready in time. The location of the next block matters. Putting it to the right of the old block would spoil the descent.

This constructs finite plays of at least r rounds whenever the ordinary Goodstein run from m takes at least r steps. The setup size depends only on m. The relaxed-arrow observation converts the construction to the exact rule without adding tokens or moves.

### 4.4 Logical conclusion

The two directions give arithmetic bounds in terms of each other. The setup, term comparison, finite recursion, and simulation of any specified number of moves can be carried out in PA. In particular, in the lower bound one only needs to simulate up to the asserted bound for the setup size and use ordinary induction on the simulated steps. No infinite well-ordering assertion is being used inside that reduction.

Thus my conclusion is that **PA proves the equivalence of the two-insertion principle and ordinary Goodstein termination**. By the standard calibration this is uniform Σ₁ reflection for PA, also called 1-consistency. The result is conditional on the mathematical arguments here standing up to checking. It has not been formalized in a proof assistant.

## 5. Why this particular insertion rule?

In the original game each pair of bits chooses a gap in a growing order. Red wants an infinite descending subsequence, Blue wants to prevent it. For any insertion, call the immediate right neighbor at that instant its **parent**. If it is appended it has no parent. Keep these parent links fixed. They are separate from the leftward arrows used as labels in the finite problem.

**Observation.** There is an infinite descending subsequence if and only if there is an infinite path from parent to successive children.

A path gives the subsequence directly. In the other direction the final order places the subtrees of each node's children, in order of their birth, before the node. Roots and their subtrees likewise occur in birth order. These assertions hold after each insertion and persist in the limit. In the absence of an infinite path the forest is well-founded. Induction from the children gives a well-order at each subtree, by taking a sum indexed by a finite or natural-number order followed by the node. The sum over the roots is again a well-order.

Consequently a natural way for Blue to certify success is to give each token a label in a well-order, using a strictly smaller label than its parent. The finite rule takes these labels from the line itself. Each new token becomes available as a label for future insertions. The rightmost legal choice is precisely the arrow rule of section 1. The two successive moves are a window of size two with its second position selected. Dropping the first move makes the process quadratically bounded.

**A way to merge plays.** Enumerate all the nonempty finite histories of a binary insertion game by increasing length, with a fixed tie order, treating one round as one level. Insert the token for each history immediately before its local parent, or append a root. Its parent, if any, is a strictly shorter history. Restricting to the prefixes of any single infinite play recovers the insertion order of that play. Moreover a path in the merged forest consists of nested histories, so it belongs to a single play. The merged order has an infinite descent exactly when some play has one. The same argument works after fixing a strategy and merging only the histories compatible with it.

This merger is a concrete operation realizing existential projection. Its finite behavior needs caution. For example, create k roots, then one child per root in reverse root order. The children form a decreasing subsequence of length k even though no parent path has more than two vertices. An infinite equivalence can hide severe finite distortion.

## 6. Exactly where determinacy enters

Allow arbitrary causal insertion rules again. One round consists of a Red bit and then a Blue bit. The public rule places the next token based on the play so far. Appending is allowed here. Consider two ways to ask Red to defeat a labeling.

- **Visible.** Fix a countable ordinal α. After the insertion each round Blue must give its token a label below α, strictly below the parent's label if there is a parent. Red sees the past labels and wins upon failure to label. This is an open game for Red.
- **Hidden.** Red uses one strategy on the original bits alone. On every compatible play, even with full hindsight, there must be no successful labeling by any countable ordinal.

**Claim over ZFC.** Analytic determinacy is equivalent to the following implication for all causal rules.

> If for each countable ordinal Red can win the visible game, then Red can win the hidden game.

To see this, suppose first that Blue can prevent infinite descent in the original game. Merge all histories compatible with this strategy. The merged forest has no infinite path. It is countable, so it admits a countable ordinal ranking decreasing from parents to children. For example use the positions of its nodes in the merged well-order. Blue can use this single ranking online for an appropriate α. Conversely any Blue win for some α projects to a Blue win in the original game by keeping track of the labels privately. Open determinacy therefore says that the premise is exactly the absence of an original Blue win.

On each individual play, absence of a countable ordinal labeling is exactly existence of an infinite path. Thus the conclusion is exactly an original Red win. The reverse implication from hidden to visible is automatic. The interesting direction removes dependence both on α and on the revealed labels.

Finally, these original games exhaust analytic payoffs. A descending subsequence is a real witness. Conversely an analytic payoff is a projection of a tree. Enumerate candidate finite witness strings in increasing order of length plus sum of entries, with fixed ties, starting at time one. At time t the string considered has length at most t, so membership in the section of the tree is known. Place present strings in Kleene–Brouwer order, extensions before their prefixes, and other comparisons by the first differing coordinate. Place absent strings above all present strings in increasing time order. A branch descends, and if there is no branch the ordered-sum argument of section 5 gives a well-order. Any descending chain has a subsequence with increasing arrival times. The binary version suffices by encoding integer moves one at a time in unary, ignoring the other player's dummy bits during each code and charging an infinite stall to its author.

This argument is closely related to Martin's auxiliary game with ordinal moves. Here only the local parent comparison is needed. At this first level the large-cardinal connection is to sharps. Passing to full projective determinacy requires further levels of projection and complement.

### Two obstructions to a finite version

**A fixed finite supply loses the strategic distinction.** With m ordered labels, the optimal online label for a node at depth d, counting roots at depth zero, is m−1−d. A play can be labeled exactly if there is no path of m+1 nodes. Whenever Red has a winning visible strategy, Red can internally simulate these canonical labels, ignoring any labels actually supplied. This forces a path of m+1 nodes, which defeats even a labeling assigned after play. The same argument works for arbitrary finite horizons. Merely increasing m keeps this argument intact.

**Any fixed countable list of well-orders misses some instances.** Take a countable ordinal γ strictly larger than the types on the list. Build, independently of either player, the tree of all nonempty finite strictly decreasing strings below γ. Enumerate parents before children, inserting each child before its parent and appending roots. Such an enumeration exists by coding the countable alphabet by natural numbers and using the weight order above. There is no infinite path. But any decreasing labeling must give a string ending at ξ a label at least ξ, by induction on ξ. None of the listed supplies suffices. Red wins every listed visible test, yet Blue wins the original game.

There is a more general obstruction. If a rule on countable move histories generates a linear order by successive insertions and **every** possible output is well-founded, merge the histories as in section 5. For countably many moves per position, enumerate finite histories in the same weight order so that each is processed after its prefixes. All outputs embed into a single countable well-order. Countably many such generators still have a common countable bound. Thus this particular route to providing universally adequate labels cannot work. This argument concerns a uniform simulation of all real-parameter games. It gives no general upper bound on the arithmetic strength of finite rules.

## 7. A finite game where seeing the labels matters

I tried the following version to see if the strategic distinction is already visible at small sizes. Blue starts with the same n-token line. Red requests a root or a child of a specific previous request. For each request Blue must perform one legal insertion and use the new token as its label. A child must be labeled strictly left of the label of its parent. In particular an insertion immediately before the parent's token is allowed. These parent links are the requests. The arrows on the line control which tokens Blue can create.

At **four initial tokens**, Red can defeat Blue by seeing the first label, even though each of the two request lists considered separately can be met. Number requests from 1 and write 0 for a root. Red starts by requesting a root, then chooses between the two lists below. Number the current line from position 0, and describe an insertion by the pre-insertion position of its right neighbor.

| Parent requests in order | First insertion at 2 | First insertion at 3 |
|---|---:|---:|
| 0, 1 | 0 solutions | 2 solutions |
| 0, 0, 2, 2, 4, 5, 6 | 1 solution | 0 solutions |

Positions 2 and 3 are the only legal first choices. After 2, choose the short list. After 3, choose the long list. If the first label is hidden and Red must choose the list immediately, neither list wins against all responses. The long list's unique solution uses positions 2,4,4,5,5,4,3.

Here is a reproducible check of the table. Write each arrow as its target's current position, with a dummy zero at the first token. The initial list is (0,0,1,2). For a request with parent at position p, try every j ≤ p whose target aⱼ is positive. For a root consider every position. Insert aⱼ−1 at j and increment old target positions and old label positions at or above j. The numbers of surviving histories on the long list after successive requests are 1,2,2,5,6,4,1 for first choice 2 and 1,3,4,10,9,3,0 for first choice 3. The companion script enumerates these histories directly.

**What to measure next.** For n and horizon t let C(n,t) be the least m such that, starting from m tokens, one online policy can meet every request list of length at most t that can be met with n tokens in hindsight. Each C(n,t) is computable by finite search. For instance m = t+2 always suffices, since a chain of t left-moving labels works for every list. The example gives C(4,7) > 4, by monotonicity under adding initial tokens on the left. In fact C(4,7) = 5, as shown below. Is C(n,t) bounded as t varies for each n? This is a question about an intrinsic finite statistic. Its boundedness statement has an extra universal quantifier over t. I do not have a determinacy or reflection lower bound for it.

**Upper bound for the example.** With m initial tokens one can meet every forest of height at most (m−1)(m−2)/2 online, counting vertices along a longest path. Assign depths to the original gaps from right to left, j−1 consecutive depths to the gap before original token j, for j = m−1 down to 2. At the first depth assigned to gap j, insert before original token j pointing to original token j−2. At subsequent depths in that gap insert before the parent, pointing one original token farther left than the parent does. This works even with multiple siblings, using the relaxed rule and then replaying canonically. The replay is online. A seven-request forest feasible with four tokens must have height at most six, since height seven would require all seven moves to descend consecutively, exceeding the one-move bound of three. Five tokens suffice for height six. This proves the stated value.

There is a useful distinction from section 6. Blue is now required to **create a fresh label** on each move, and those choices change later legal insertions. This models one possible source of dependence on visible labels. The four-token example does not establish that the dependence has large-cardinal strength.

## 8. What survives for the program?

The successful finite principle lets the very objects being ordered supply future labels. Its strength is accounted for by one operation, ordinal exponentiation below ε₀. The choice between one and two insertions demonstrates an actual threshold. This is a positive control for the research method, and a negative result about this rule as a Woodin-strength candidate.

The large-cardinal step in section 6 is a statement about **strategies**, specifically eliminating information. The arrow principle can be stated entirely about individual runs. It therefore leaves out this step. The strategic experiment in section 7 survives the simplest test for a collapse to a locally optimal labeling rule. Its strength remains open in this investigation.

## Checks and references

The companion script checks the comparison lemma on small terms, checks the one-insertion formula through n = 9 and the two-insertion maxima through n = 4, and constructs the lower-bound plays for fourteen starting values through up to fourteen stages each. It replays only the requested gaps with the prescribed immediate-predecessor arrows. For example, starting with the term for 16, a setup of 19 tokens gives a verified prefix of 462 rounds. These are prefixes, not proposed maximum lengths.

- [Kirby and Paris, Accessible independence results for Peano arithmetic, Theorem 1](https://logic.amu.edu.pl/images/3/3c/Kirbyparis.pdf). Classical independence for special Goodstein termination.
- [Rathjen, Goodstein revisited, §§2–3](https://arxiv.org/pdf/1405.4484). Finite ordinal comparison and slow descents. [Fernández-Duque and Weiermann, A walk with Goodstein](https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/walk-with-goodstein/FA21BEB7DF1B04340FBD0E962A7327B4) discusses the fundamental-sequence comparison.
- [Beklemishev, Gödel incompleteness theorems and the limits of their applicability I, §8, p. 892](https://www.mathnet.ru/links/1e9d12dec02ef94acdc8b1575b52b6d1/rm9378_eng.pdf#page=36). Calibration by 1-consistency of PA. For a nearby process on finite words see [the Worm principle](https://homepage.mi-ras.ru/~bekl/Problems/gpa5.html).
- [Martin, Determinacy of Infinitely Long Games, chapter 4, Theorem 4.1.6](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=188). Ordinal labeling in the proof of determinacy from a measurable cardinal. [Harrington, Analytic determinacy and 0#](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/analytic-determinacy-and-0/BBF9EC7CF0907F5DC79F9B1C0A4CB2F2) gives the converse involving sharps.
- [Müller, Schindler and Woodin, Mice with finitely many Woodin cardinals from optimal determinacy hypotheses](https://arxiv.org/abs/1902.05890). Higher projective levels and the resulting iterable models.

The cited work supplies background and strength comparisons. The single-line insertion rule, its reductions here, and the formulation with visible and hidden labels should be treated as research drafts. I have not established whether the exact insertion formulation has appeared elsewhere.
