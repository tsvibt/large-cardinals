# Report: Ramsey lengths in stages, a finite form (reader b)

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/weakly-compact/ramsey-lengths/ramsey-lengths-finite-form.md`, a text not yet committed when it was read, on top of commit 69f6259e42c7. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that took no part in writing the note
other vendor: no. Writer and reader are the same model, so this reading is not independent.
claim: $\mathsf{FRL}_m$ is $\Pi^0_2$ as written and $\Pi^0_1$ with the stated size bound. WKL$_0$ proves $\mathsf{FRL}_m\Rightarrow\mathsf{RL}_m$, and PRA proves $\mathrm{Con}(W_m)\Rightarrow\mathsf{FRL}_m$. With Theorems 1 and 2 of the source note, ZFC proves that $\mathsf{FRL}_m$, $\mathsf{RL}_m$, $\mathrm{Con}(W_m)$ and $\mathrm{Con}(M_m)$ are equivalent. If a rule may use the functions of its own round, the statement is false (Proposition 3).
verdict: holds as written

The whole note was read. The findings below are remarks on wording. None is needed for the theorems.

## Checked

**Definitions.** The rules for round $j$ do not mention $K_j$ or $F_{j,r}$, so there is no circle. The clauses for different stages agree, since one set $K_j$ serves for all of them. When a structure is cut down to fewer letters, a value that leaves the smaller set becomes undefined. The condition "$F(\dots)=b$" was already false there for every $b$ that is left. So the convention about undefined values is the right one, and truth values of rules are kept.

**Section 2.** Recomputed by hand. $K_1$ is the set of words with middle letter $0$. $K_2$ alternates, and starts again at $c$. The identity and the shift fail where the note says. The step from $a$ to $\max(a+1,2a-1)$ letters gives $3,5,9,17$ and $1,2,3,5$, as printed. I read the script and ran it again: the output is the printed one, line by line. A second checker of the clauses, written for this report, accepts the same three structures.

**Section 3.** The count in the bound is right: at most $s^d$ dropped words with $d$ letters each in each of $N$ rounds, and $s^{d-2}\cdot s$ values for each of $N(m+1)$ functions. I carried out the thinning on the structures of section 2. The sizes became $4,7,11,18$ for $n=3$. All clauses held again, for $n=1,2,3$. The bound is an elementary function of all data together, so EFA is enough, and the bounded form is $\Pi^0_1$.

**One number instead of three (end of section 1).** This works. Take $k$ at least $3,d,N,n$, lengthen the words, add rules that are never true, and cut after stage $n$.

**Step 2, lengthening.** Checked by hand: the order of words, the form of targets, both clauses. Also by machine: 150 random lists of three rules with mixed word lengths from 3 to 5, on three letters, with random partial functions in place of homogeneous ones. In all 450 rounds the short kernel was exactly the set of words whose long form is in the long kernel. This tests the translation and clause 1, not clause 2, which carries over word for word.

**Steps 1, 3 and 4.** The theory Θ is computable, and each finite part has a finite model. So WKL$_0$ gives the model. (3.1) and (3.2) follow, also for the values: for $q,x$ over $U_i$ the value is in $U_{i+1}$, so $L$ is closed. Greedy closure: an arrow keeps the parameters, so the section of $K_j$ at $p$ is the kernel asked for. The Ramsey step: words with two equal first letters point to nothing. For $a<b$ the word is kept exactly when $\rho$ is false. The function of that same round is homogeneous for it, in all $m+1$ segments at once. I tested the two-letter device on six random relations on four letters, with no mismatch. Lemma 1 (a), (b) of the source and steps (i), (ii) of the greedy-kernels note were read with their proofs. They use only what is available here, and not that $L$ is infinite.

**Step 5.** For $r\le m$: the homogeneous set has size $c_r$ and $c_r$ is a cardinal, so its list has length $c_r$. For $r=m+1$: the claim by induction on δ holds in the zero, successor and limit cases and for both colors. It quantifies over sets only. (5.1) holds for every $q$, including $q$ with letters above $x$, because $\pi(q,x)\in r_y$ asks only that $q$ and $x$ lie below $y$. The recursion for $h_q$ never stops. On either half of its values the color is the one that $B$ gives to the smaller point. The result is one class for all $q$. Lexicographic order on $\mathrm{Ord}^d$ has least elements for classes, so "the least $v$" exists. The set $X_0$ has $m+3$ members, as the bound asks.

**Step 6.** For each list of data the argument is one proof in $W_m$, which uses one instance Rec$_d$. A false bounded instance is refuted by a computation that $W_m$ can verify. So PRA is enough.

**Theorem 2.** The arrows close to a circle. The list agrees with Corollary 3 of the source, with the same assumption that $T_m$ is consistent.

**Proposition 3.** The rule has word length 4, so $F$ has the three arguments $(a,b,x)$, as used. Both cases were checked by hand. The identity fails with any $a<x<y$. Any other map fails with $z,z_1,z_2,z_3$. By machine: among all strictly increasing partial maps $f$ on nine points with $f(x)\ge x$, I listed those that are the identity on at least three points including the least one, and those with $z<f(z)$ and $f^3(z)$ defined for some $z$. There are 4561. None is homogeneous for $\rho$.

**Remark 4.** Correct. $\omega\cdot(m+1)$ is well-ordered, so kernels exist. An unbounded homogeneous set is found in the last copy of ω in each segment.

## Not checked

* Theorems 1 and 2 of the source were taken as proved there. I read their statements and the text of sections 4 to 9, but did not check those proofs again.
* No literature was looked up. The note cites none for its proofs. Gödel's completeness theorem in WKL$_0$ is standard and was taken on trust.
* The comparison with Greedy Words was compared only with section 1 of that note.
* The random tests are small. They support the bookkeeping and are no evidence for the strength.

## Findings

All three are optional.

1. Place: section 5, last line, "So some order of rounds is needed".
   Problem: Proposition 3 shows less. A rule may not use the functions of its own round without any restriction. It does not exclude a single scan with a limited kind of self-reference. The note itself names Greedy Words as a statement with one scan.
   Repair: write "So free reference to the functions of the same round is impossible".
2. Place: section 5, proof of Proposition 3, "Steps 1 to 4 go through with the larger supply of rules".
   Problem: true, but the reader must supply two small changes. The infinite list needs a separate symbol for "the function of this round", and in step 2 that symbol is lengthened like the earlier ones.
   Repair: one sentence saying so.
3. Place: step 3, "Take a one-to-one list of its elements instead".
   Problem: at this point $L$ is not yet known to be infinite, and the list might be finite. This does no harm, because the proof that $L$ has no last point does not use that $L$ is infinite. It then excludes the finite case.
   Repair: add "a finite list, if $L$ should be finite; step 4 excludes this".

## What the result depends on

* [Two Ramsey lengths](../../results/weakly-compact/ramsey-lengths/README.md), Theorems 1 and 2, Corollary 3, Lemma 1 (a), (b): checked by a second reader of the same model as the writer.
* [Greedy kernels on a countable order](../../results/vopenka/greedy-kernels/README.md), section 4, steps (i) and (ii): part of a result checked by a second reader of the same model. I read these two steps again and they hold.
