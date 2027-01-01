# Report: Inner Moves with fixed letters allowed, the weak form is equivalent to I (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/laver/inner-moves/inner-moves-weak-form.md) as it stood before its first commit (SHA-256 begins 195b50d2b23c; the branch was at commit 69f6259e42c7). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), in a separate instance that wrote no part of the note and did not open the other report on it
other vendor: no. Writer and reader are the same model, so they can share blind spots
claim: ZFC proves that the weak form W of Inner Moves, where covered letters above the first letter of a block may be fixed, is equivalent to I, hence to the consistency of T_ch (Theorem 3). With it Propositions 1 and 2, Lemmas 1 to 5, Theorems 1 and 2 and the corollary.
verdict: holds as written

The verdict assumes what the note assumes: the coding and facts 1 to 5 of "One request at a time", and Lemma 1, the first half of Lemma 2, Proposition 2 and Theorem 3 of Inner Moves. I found no gap in the mathematics. The four findings below concern wording and the list of dependencies.

## Verdict for each part

| part | verdict |
|---|---|
| Section 1, I implies W; Proposition 1 | holds as written |
| Lemma 1 | holds as written |
| 3.1, the limit order and the one structure | holds as written, given the coding |
| Lemmas 2 and 3 | hold as written |
| Lemmas 4 and 5 | hold as written |
| Section 4 and Theorem 1 | hold as written |
| Theorem 2 and the corollary | hold as written |
| Theorem 3 | holds as written, given Theorem 3 of Inner Moves |
| Proposition 2 | holds as written |

## Checked

I read the whole note, the whole Inner Moves page, and sections 6.2 to 6.4 of "One request at a time". I concentrated on the logical skeleton and the base theory.

**Definitions and the limit order.** In a witness for I the family is the whole domain, and every covered letter moves, so it is a witness for W with the same size bound. For distinct letters, $D(x,y,z)$ still gives $y<z<x$. So the equality test, the gadget for $D$-atoms and locality are unchanged, and a pair $y\mapsto y$ never decides whether two words are neighbors. The ultraproduct step needs no size rule. The symbol for the full graph occurs only in the family axioms, whose quantifiers are bounded by $\beta_{i+3}$, so they survive the cut to letters below some $\beta_k$.

**Secret uses of fact 6.** I looked for these in every step of section 3 and found none.

* *Lemma 2.* The formula $\theta(v,u)$ has explicit bounds below $u$. Its witness at level $f(\beta_i)$ is $\beta_i$ itself, and (1) pulls the existence statement back with $v$ fixed. Only $f(\beta_i)>\beta_i$ is used.
* *Lemma 3.* Separation and Collection code sets at a level $v'<\beta_i$, so fact 5 alone suffices. Power Set is not claimed.
* *Lemma 5.* In (a) the values of $g$ on $\mu$ are below $\kappa_i$, hence fixed, and $\xi$ and $\zeta$ are single letters, so finitely many requests suffice. In (b) the set $L_\eta$ that holds all the surjections exists by Collection, and $f(\eta)$ stays below $\kappa_{i+1}$, so (b) does reduce to (a). In (c) the descending induction needs (a) at $i=t$, so a $t$-map, and Lemma 4 covers it since $t<k-1$. The collapse fixes $y$ because $L_{\kappa_i}\cup\{y\}$ is transitive.

**Fixed letters in Lemma 4.** The bound $u$ may be fixed or moved. In both cases $N_{<u}$ and $N_{<f_r(u)}$ are transitive sets that satisfy $\chi$, and each relation has its true meaning in both.

**The forcing.** The order on $\mathcal P$ uses moved parts only, which are definable from $D$ and $<$. So $\mathcal P$, its order and the sets $\Delta_x$ are in $N$. I tried to break the Claim by a member that covers $x$ as a fixed letter while a stronger condition moves it. This cannot happen after meeting $\Delta_x$: if no extension of $b$ moves $x$, then neither does $r\le b$, and no member of $H$ moves $x$, as it has a common extension with $b$. The member $r$ need not lie in $H$, and the proof does not say that it does. Each relation has a fixed standard number of arguments, so the Claim for standard $l$ gives its preservation for all arguments in $N$. This includes nonstandard codes of formulas, since the code is itself an argument.

**From $L_\eta$ to $L_\lambda$.** The induction on $n$ runs inside $N[H]$. It needs Collection in $L_\lambda$ for all formulas in the sense of $N$. Lemma 5 gives this, because $\lambda$ is inaccessible in $M$ and $M$ has $L_\lambda$ as a set. The inequality $g(\eta)\ge\eta$ is enough.

**Base theory.** Lemma 1 is used with the outer model $N[H]$, which has no Power Set. The tree argument needs only that a tree without an infinite branch on a well-ordered set has a rank function, which Replacement gives. The inner model $L_\rho$ satisfies ZFC, by Lemma 5 at $i=t$. The theorem is proved uniformly in $m$ inside ZFC, as Theorem 3 needs.

**Theorem 2.** I checked each place where an object is said to be fixed. Since $\nu<\delta$ and $\delta$ is a cardinal of $L$, $L_{\nu^+}\subseteq L_\delta$. So the least cofinal map $c$, the sets $E_\alpha$ and $C$ are elements of $L_\delta$ that are definable from $\nu$. In step 5 the least element of $C$ above $\gamma$ is at least $\kappa$ and fixed, which contradicts the choice of $\nu$. Proposition 2 of Inner Moves applies, since $\Lambda(\kappa,\nu)$ holds and $\nu$ is inaccessible in $L$. It is what makes $E_\kappa$ a set of $\beta$ with $\Lambda(\kappa,\beta)$, and not the default value $\nu$. The images $\kappa_l$ stay below $\nu$ because $j(\nu)=\nu$.

**Circularity.** Theorem 3 uses I implies W, Theorem 1, the corollary, and then $\operatorname{Con}(T_{\rm ch})$ implies I from Inner Moves. Theorems 1 and 2 use nothing that depends on W being equivalent to I. Proposition 2 uses Theorem 3 only for its first half.

**Computation.** The note has no script. I wrote a short one for two elementary parts. It built the structure of Proposition 1 with blocks of finite length in place of $\omega$, for 214 random choices of $F$ with $(n,d)=(3,2),(4,2),(3,3)$, and tested the greedy rule, the size rule, the members and the requests. All passed, and each run had rejected words. It also tested the equality test $U$ on 60000 triples from random weakly upward maps, among them 4690 triples with $f_x(y)=y$. None failed. This does not test W.

## Not checked

* The coding in section 6.2 of "One request at a time" was read but not verified again in detail.
* Theorems 4 and 5 of Inner Moves, which section 6 quotes, were read but not verified again.
* Two standard facts were taken on trust: set forcing preserves ZF without Power Set, with Collection; and condensation and the canonical enumeration of $L$ work in that theory.
* No literature was looked up. The note cites none.

## Findings

None of these is a gap in an argument.

1. Place: "Depends on", and section 7, item 2.
   Problem: Inner Moves is called a draft. Its own status line now says "checked by a second reader", under named assumptions.
   Repair: state its present status with those assumptions.
2. Place: "Depends on".
   Problem: the list is short. Lemma 3 uses an argument from section 6.4 of "One request at a time". Section 6 uses Theorems 4 and 5 of Inner Moves.
   Repair: add them.
3. Place: Summary, "strictly stronger than the consistency of one virtually rank-into-rank cardinal".
   Problem: section 6 shows only that the theory $S_1$, ZFC with one such cardinal, does not prove W. The summary compares W with the statement $\operatorname{Con}(S_1)$. It is also missing a consistency hypothesis.
   Repair: add one line. Suppose ZFC with $\operatorname{Con}(S_1)$ proves W. Then it proves $\operatorname{Con}(T_2)$. Since $T_2$ proves $\operatorname{Con}(T_1)$, hence $\operatorname{Con}(S_1)$, the theory proves its own consistency. So it is inconsistent.
4. Place: Lemma 5(a), "for a successor ordinal take $\mu=1$".
   Problem: this case does not occur, since $\beta_i$ has no predecessor. Harmless.
   Repair: none needed.

## What the result depends on

* [Inner Moves](../../results/laver/inner-moves/README.md): checked by a second reader (same model), assuming the coding and facts 1 to 5 of the next item, and published results for parts of its Theorems 4 and 5.
* [One request at a time](../../results/supercompact/one-request-deletion/README.md), sections 6.2 to 6.4, part of the proof of its Theorem 3: checked by a second reader (same model), by its own status line.
