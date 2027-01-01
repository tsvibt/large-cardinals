# Report: Ramsey lengths in stages: a finite form

Written by Claude (claude-opus-5-6) on 2027-01-01 from [ramsey-lengths-finite-form.md](../../results/weakly-compact/ramsey-lengths/ramsey-lengths-finite-form.md), read before its first commit (SHA-256 of the file begins fe6ac22380c3; the repository was at commit 7b13234d4030). Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), reader a; took no part in writing the note and has not seen another report on it
other vendor: no. Writer and reader are the same model, so this reading is not independent
claim: FRL_m, a statement about finite orders in stages, is $\Pi^0_2$ as written and $\Pi^0_1$ with the size bound. WKL_0 proves FRL_m ⇒ RL_m (Theorem 1a). Primitive recursive arithmetic proves Con(W_m) ⇒ FRL_m (Theorem 1b). ZFC proves that FRL_m, RL_m, Con(W_m), Con(M_m) are equivalent (Theorem 2). If a rule may use the functions of its own round, the statement is false, provably in WKL_0 (Proposition 3). Also Remark 4.
verdict: holds as written

The verdict on Theorem 2 assumes Theorems 1 and 2 and Corollary 3 of the [source note](../../results/weakly-compact/ramsey-lengths/README.md), which I did not check again.

## Checked

**The statement and its complexity (sections 1 and 3).** The matrix is a finite check, so the form is $\Pi^0_2$. In the thinning lemma the count is right: $m+3$ letters at the start, at most $Nd\,s_i^d$ letters for the words that block, at most $N(m+1)s_i^{d-1}$ values. Restricting to $Y_n$ does not change a rule. The only case to look at is an atom $F_{i,r}(a)=b$ whose value is thrown away. It was false before for every $b$ in $Y_n$, and it is false afterwards because the left side is undefined. Both directions of clause 1 survive, because $Y_{i+1}\subseteq X_{i+1}$. The size $s_n$ is at most $C^{d^n}$ with $C$ elementary in the data, so EFA is enough, also with $d$ and $n$ both variable. The reduction to one number $k$ is right.

**Theorem 1 (a).**

* *Step 1.* The list of rules can be made by recursion: at place $j$ take the least unused rule that is well formed for the lengths already fixed. Every rule then occurs, after all rounds it mentions.
* *Step 2.* Lengthening keeps the lexicographic order and the set of letters. A lengthened word points only to lengthened words. So both clauses pass back, with the same stages. Length at least 3 is used, since there must be a first letter in $q$.
* *Step 3.* (3.1) and (3.2) follow from the clauses at all stages. The model may have points outside the union $L$. They do no harm, since both statements speak of words over $L$ and $L$ is closed under the functions.
* *Step 4.* The tests of the family are its members. The graph on $L^e$ gets its kernel as a section of some $K_j$. In the rule for the Ramsey property, $(a,a,p,x,y)$ has no arrow, is kept, and is earlier than $(a,b,p,x,y)$ exactly when $a<b$. The word length is at least 4 and $(a,b,p)$ has length $d_j-2$, as needed. $I_1,\dots,I_m$ are proper and different. They and $L$ have at least three points.
* *The cited steps.* I read Lemma 1 (a), (b) of the source and steps (i), (ii) of the note on greedy kernels again. They use greedy closure and logic, and no induction along $L$. So they are available in WKL_0.
* *The base theory.* Three things are used beyond finite combinatorics: truth in a finite model for all coded formulas, which is a recursion with a decidable result; the completeness theorem with a full truth predicate for the model; a coded list for the family. WKL_0 has them.

**Theorem 1 (b).**

* *Classes.* $K_j$ comes from Rec$_d$. For $r\le m$ the coloring for one $q$ is a set, and the choice from the global well-order quantifies over sets only.
* *The top segment.* This is the step the note marks as most in doubt. The set $r_y$ codes the colors of all pairs below $y$ for all $q$ below $y$, so one use of Ram serves all $q$. The induction for the claim is over a formula with set quantifiers and class parameters. At a successor the membership of $\delta'$ changes at most once, for both colors. At a limit Replacement bounds the $s(\delta')$. In (5.1) the inequality $g(\xi)\ge\xi$ puts $x$ and the entries of $q$ below $y$, which the definition of $r_y$ needs. The recursion for $h_q$ never stops, by (5.1) with a bound of the earlier values. So for $\xi'<\xi$ the color of the pair of values depends on $\xi'$ only, and one half is unbounded. The result is one class in $(q,x)$.
* *Step 6.* The data are numerals, so there are $N$ rounds and $n$ stages in the proof, and it can be written down primitive recursively. The bounded sentence is a primitive recursive condition, so its failure would be provable in $W_m$. Primitive recursive arithmetic proves this.

**Theorem 2.** The circle is FRL_m ⇒ RL_m ⇒ Con(W_m) ⇒ FRL_m. The cited statements say what is used, for the same $W_m$, $M_m$, $T_m$, and for all $m$ at once, as item 3 needs. There is no circular step: the source does not use FRL_m. Item 2 for $m=2$ gives Con(ZFC + a weakly compact cardinal), with three lengths. The two failures of converses are those of Corollary 3 (3), with the same hypothesis that $T_m$ is consistent.

**Proposition 3.** Steps 1 to 4 do not use that the functions in a rule belong to earlier rounds. I checked both cases by hand. For the identity, $(a,y)$ and $(x,y)$ with $a<x<y$ get different colors, and this needs the second part of the bracket. Otherwise $f(z_1)=z_2$ makes $(z_1,z_2)$ and $(z_1,z_3)$ different.

**Remark 4.** Right. The unbounded homogeneous set can be taken inside the last copy of ω in each segment. It does not conflict with the source's remark that $\omega+\omega$ is not a Ramsey length, because there an increasing copy of the whole segment is asked for.

**Worked case and script (section 2).** I did both rounds by hand, and read the script before running it. It printed the output that is in the note, in under a second.

**Small checks of my own,** by a script that is not in the repository:

* Proposition 3: all increasing maps from 4, 5 or 6 points into 12 points that are the identity or are defined at $z,f(z),f(f(z))$ for some $z$ with $f(z)>z$. None is homogeneous for the rule. Without the second part of the bracket the identity maps survive, and nothing else. So that part is needed.
* Step 2: 150 random lists of two rules, the second using $K_1$, on words of length 3 over three letters, lengthened to 5. The kernels agreed in every case. The functions were not tested.
* Step 4: the rule for the Ramsey property, for 200 random relations on four points. The kept words were the expected ones.

**Attempts to break it.** Rules that send a word to an earlier word with much larger letters (allowed, and covered by Rec$_d$ and by the stages). Parameters $q$ above the segment (the coloring is still a set). Cuts inside the model but homogeneous functions that leave the segment (excluded by clause 2 and by the theory Θ). Nonstandard data in the two arithmetical theories. I found no failure.

## Not checked

* Theorems 1 and 2 and Corollary 3 of the source were read, but not checked step by step. Their status there is "checked by a second reader" of the same model.
* The formalization of completeness in WKL_0 and the facts about Gödel pairing and recursion in GBC are textbook facts, taken on trust. I opened no outside source.
* Novelty. The note says that it searched no literature, and neither did I.

## Findings

None of these is a gap. Findings 1 to 3 are half-sentences the writer may add.

1. Place: section 4, step 3, "Take a one-to-one list of its elements instead".
   Problem: a one-to-one list indexed by all numbers needs $L$ infinite. That is shown only at the end of step 4.
   Repair: say that if $L$ were finite it would be a set in WKL_0 and steps 3 and 4 apply to it directly. Then $I_1$ would have a last point, against Lemma 1 (b).
2. Place: section 5, proof of Proposition 3, "Steps 1 to 4 go through with the larger supply of rules".
   Problem: the list of step 1 should be said to contain the rules that name the functions of their own round. The rule used later is of this kind.
   Repair: add "the list now also contains, for each such form, a round $j$ whose rule uses $F_{j,r}$ itself; in step 2 these symbols are read at $\hat q$ as well".
3. Place: section 4, step 1, "in which every possible rule occurs".
   Problem: what is a possible rule depends on the lengths $d_i$, and so on the list itself.
   Repair: one clause saying that the list is built by recursion, as described above.
4. Place: Proposition 3, base theory. A remark, not a problem.
   By the thinning lemma, which also holds for FRL*_m, the failure of FRL*_m is a $\Sigma^0_1$ sentence. WKL_0 is conservative over primitive recursive arithmetic for $\Pi^0_2$ sentences (a theorem of Friedman, taken on trust). So the weaker theory proves Proposition 3 too, for each fixed $m$.

## What the result depends on

* [Two Ramsey lengths](../../results/weakly-compact/ramsey-lengths/README.md): Lemma 1 (a), (b) for Theorem 1 (a) and Proposition 3; Theorems 1 and 2 and Corollary 3 for Theorem 2. Status there: checked by a second reader (same model).
* [Greedy kernels on a countable order](../../results/vopenka/greedy-kernels/README.md#4-what-the-greedy-rule-gives), steps (i) and (ii). Status there: checked by a second reader (same model).
* Theorem 1 (b) and the complexity claims depend on nothing else in the repository.
