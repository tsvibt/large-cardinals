# Report: Replay Windows with fewer replay points

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from `results/rw/replay-windows/fewer-replay-points.md`, which was not yet committed when it was read (repository at commit 32234a0a8ff2; SHA-256 of the file read starts with a01c0d555a6f). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader a. A fresh run that took no part in the note and has not seen the report of reader b.
other vendor: no. No reader of the other vendor was available in this job.
claim: PA proves, for all $d\ge0$, $k\ge1$, $N>k$ and each board, that Keeper wins under one of the rules $R^{+},R,R^{-},R^{c}$ if and only if Keeper wins under each of them. So PA proves $RW^{-}\leftrightarrow RW$ and $\forall d\,(RW^{-}_d\leftrightarrow RW_d)$ with the same $N$, and the same for the registration form Q. (Theorem 1, Corollary 2.)
verdict: holds with repairs named

**How to read this verdict.** Theorem 1, Corollary 2, the transfer to Q, Corollary 4, Proposition 5 and Proposition 7 hold as written. The repairs concern Proposition 6, a side result in section 5. Its proof has a wrong step, and what it proves is weaker than what it states. Nothing in sections 1 to 4, 6 and 7 uses Proposition 6.

Read: the note in full; its script; `replay-windows.md` sections 1 to 4; `replay-windows-audit.md` sections 1 and 2; `research-status.md` section 6; `principles/rw.md`, `principles/fp.md`, `principles/et.md`; `one-whole-word.md`, only after finding 1 was reached, to see whether a repair exists. No web source was used.

## Checked

**Rules and inclusions (section 1).** The rules agree with the definition of RW in `replay-windows.md` section 1 and in `principles/rw.md`. Each rule in the list $R^{+},R,R^{-},R^{c},R^{0}$ gives the Challenger a subset of the earlier options. Writers alternate, so a Challenger word $z_i$ with $i\ge2$ follows a Keeper word.

**Lemma 3.** All five cases were redone.

- Case 2: the stored strategy is a function of the earlier bits of the same play. Bits before the boundary come from a play of the same occurrence, so the finished pair $(x,y)$ is compatible. A boundary before a bit of Keeper's side is harmless, since that bit is forced.
- Case 4 needs the old play to be on record in $h'$ at the same occurrence. Equality of contents, which includes occurrences, gives this.
- Case 5 is the heart. If the resumed word $z_i$ is a Keeper word and $i\ge3$, then $z_{i-1}$ is a Challenger word of index at least 2, so the boundary before it is allowed under $R^{c}$. If $i=2$, then $z_1$ is a Challenger word and a fresh play reaches it. Keeper is asked for nothing before $p$ is reached.
- $d=0$ and $d=1$ were checked separately. There is no hidden use of $d\ge2$.

**Simulation.** From $p$ on the two games have the same player to move and the same moves. The new occurrence, its designation, the cut and the inspected rows depend on the content only. So contents agree again at the end of the round.

**Base theory.** For given $d,k,N$ the predicate "Keeper wins from $h$ under rule $*$" is primitive recursive, and the quantifiers over histories are bounded. The induction on the rounds left is an instance of induction for a primitive recursive formula, with $d,k,N,F$ as parameters. One step is not spelled out: inside a round there is a second induction, on the moves left in that round. It is needed because $d$ may be nonstandard. It has the same form and causes no difficulty. Nothing is circular. Corollary 2 follows by quantifier placement only.

**Registration form.** In $Q_d$ the new table and Keeper's designation come before the Challenger's opening. Copying them first and then using Lemma 3 works without change.

**Corollary 4 and "resumption only at the start of the words".** Correct. Under $R^{c}$ no boundary is left for $d\le1$, and for $d=2$ only the one before $z_2$ at side A.

**Proposition 5.** Redone by hand in all branches. Correct. Keeper picks $t_1$ after seeing row 1 and $t_2$ after seeing row 2, as the argument needs.

**Lower end of section 5.** $RW^{0}_d\to RW^{0}_e$ for $e\le d$ and $RW^{0}\to RW^{0}_e$ are correct. Starting the clock at $\max(k,e)$ in place of $k$ changes only an interval in which nothing is inspected.

**Proposition 6.** The run, the parts of section 3 of `replay-windows.md` said to use fresh plays only, the determinacy of payoffs $\exists z_1\operatorname{Inf}P$, and the comprehension step for the formulas $\theta$ were all redone. They are correct. In the comprehension step the table is causal, both side B cases give a quiet row with unboundedly many 1s, and the answers of side A are right. The failure is in "Normal forms": finding 1.

**Proposition 7.** Correct. A tuple taken for the first time in FP$^{+}$ is in the FP pile at that moment, because its parent was taken before and the set chosen there was the same.

**Script.** Read and rerun (Python 3, standard library, 21 seconds). It printed the numbers of section 7: 256, 256 and 4096 boards, 9300 random ones, no violation, 28 separating boards at $(2,3,7)$ and none at $(2,3,6)$, and the board of Proposition 5.

**A second program.** The script does not test bits or $R^{+}$. I wrote a separate minimax for boards that read $x_1$, $y_1$ and the first bit of each $z_i$, with all 6 designations that matter there, and resumption allowed literally before every move for $R^{+}$. On random boards at $k=3$, $N=7$ (150 for $d=0$, 150 for $d=1$, 60 for $d=2$, 12 for $d=3$) the rules $R^{+},R,R^{-},R^{c}$ always had the same winner. $R^{0}$ differed on one board, with $d=2$. It confirmed Proposition 5. The program is not kept in the repository.

## Not checked

- Sections 3.1 to 3.4 of `replay-windows.md` were read for their use of resumption, not refereed again from the start.
- The proofs in `one-whole-word.md`, which is itself a draft. The repair (b) below rests on its Theorem 3(c).
- The equivalences between RW, Q, FP and ET.

## Findings

1. Place: section 5, proof of Proposition 6, paragraph "Normal forms", the sentence saying that in $\mathrm{ACA}_0$ every $\Pi^1_1$ formula about $n,u$ is equivalent to $\forall v\,\exists m\,\delta(n,u{\restriction}m,v{\restriction}m)$ with $\delta$ bounded, and the two conclusions drawn from it.

   Problem: **this is false for the words of the game.** In the normal form $v$ must range over functions from numbers to numbers. Here $v$ ranges over $\mathcal S$, that is, over binary words. For binary $v$, weak König's lemma, which $\mathrm{ACA}_0$ proves, makes $\forall v\,\exists m\,\delta(n,u{\restriction}m,v{\restriction}m)$ equivalent to a $\Sigma^0_1$ formula: some height $\ell$ is such that each binary $v$ of length $\ell$ has a good $m\le\ell$. If every $\Pi^1_1$ formula had this form, then every $\Pi^0_1$ formula would be $\Sigma^0_1$ with parameters fixed in advance. The complement of the halting set refutes that in every model of $\mathrm{ACA}_0$.

   Coding functions by binary words does not help with this $\theta$. "$v$ codes a total function" is $\Pi^0_2$, so the matrix after $\forall v$ becomes $\Sigma^0_2$, while the game needs $\operatorname{Inf}$, which is $\Pi^0_2$. In fact the negation of $\forall v\operatorname{Inf}P_n(u,v)$ says that for some $q$ the binary tree of all finite $\sigma$ along which $P_n(u,\cdot)$ has no 1 beyond $q$ is infinite. So $\forall v\operatorname{Inf}P_n(u,v)$ is $\Pi^0_2$ in $u$, and
   $$\theta(n)\equiv\exists u\,\forall v\operatorname{Inf}P_n(u,v)\quad\text{is only }\Sigma^1_1 .$$
   The comprehension argument therefore gives $\Pi^1_1$-comprehension. It does not give $\Pi^1_2$-comprehension. So the proof does not show that $(I,\mathcal S)$ is a model of $T_2$, and **Proposition 6 as stated is not proved by this argument.**

   The determinacy half survives, but not "in the same way". For $\Sigma^1_1$ payoffs the function is under $\exists z_1$, and there "$z_1$ codes a function, and $\forall m\,\delta$" is $\Pi^0_2$, hence $\operatorname{Inf}$ of a causal table. This coding has to be stated. The same coding shows that each $\Sigma^1_1$ formula has the form $\theta$.

   Repair, two possibilities:

   (a) *Weaken the statement.* Replace $T_2$ by $\Pi^1_1\text{-}\mathrm{CA}_0$ with determinacy of bit games with $\Sigma^1_1$ payoff, set parameters allowed. The rest of the proof then works as it stands, with functions coded as above. By Theorem 3(a) of `one-whole-word.md` (a draft) this theory is the same as $\mathrm{ACA}_0$ with that determinacy, called $T_1$ there.

   (b) *Keep the statement and change the proof.* This makes Proposition 6 rest on Theorem 3(c) of `one-whole-word.md` (a draft): $T_1$ proves that every real $b$ has a sharp $y$. Work in $T_1$, which contains $\Pi^1_1$-comprehension. Let $\varphi(n)\equiv\exists u\,\psi(n,u,b)$ with $\psi$ a $\Pi^1_1$ formula. Then $\{n:\varphi(n)\}=\{n:\text{the sentence }\varphi(n)\text{ is in }y\}$. From right to left: a countable well-founded model built from $y$ satisfies ZFC and $\varphi(n)$, and $\psi$ passes from it to the truth. From left to right: let $u$ be a witness, and let the well-founded tree that $\psi$ attaches to $u$ have rank $\rho$. Take a countable model built from $y$ whose height is above $\rho$. In it, the tree of attempts to build a witness together with a ranking into $\rho+1$ has an infinite branch in the real world, so it has one in the model. This is Shoenfield's argument. So $T_1$ proves $\Pi^1_2$-comprehension, and $T_2$ has the same theorems as $T_1$. I made this sketch for this report. It is a draft and needs its own reading. Since $RW^{0}_2\to RW^{0}_1\leftrightarrow RW_1$ (Corollary 4), Theorem 2 of that note then gives Proposition 6 at once.

   With either repair, the section no longer shows that two whole words give more than one. It should say so.

2. Place: section 5, "Where the argument stops".

   Problem: the paragraph places the obstacle at $\exists u\,\forall v\,\exists w$. By finding 1 the obstacle is met earlier. A true $\Sigma^1_2$ formula needs a number to be named after $v$, and that is already a move after $v$ that depends on the cut.

   Repair: restate it together with finding 1.

3. Place: section 8, "$RW^{0}$ against ZFC" and "Smallest open sub-question".

   Problem: both are affected by finding 1 and by facts in the repository. First, $RW^{0}\to RW^{0}_1\leftrightarrow RW_1$, and Corollary 4 of `one-whole-word.md` (a draft) says that $\mathrm{PA}+RW_1$ proves Con(ZFC). If that is right, ZFC does not prove $RW^{0}$, if ZFC is consistent. Second, at $d=2$ A's condition $\exists z_1\forall z_2\operatorname{Inf}$ is $\Sigma^1_1$, by the computation above. So $RW_2$ has no visibly harder payoff than $RW_1$. This may make the question $RW^{0}_2\to RW_2$ easier. I do not claim an answer: the known upper proof also uses more induction than the cut is known to have.

   Repair: point to `one-whole-word.md` with its status, and add the remark on the payoff at $d=2$.

4. Place: section 2, "Statement and scheme", "Hence every known bound passes from RW to $RW^{-}$ with the status it has for RW"; repeated in section 8.

   Problem: a wording slip about status, not about mathematics. A bound for $RW^{-}$ also rests on Theorem 1, which the note calls a draft. Its status cannot be higher than that of Theorem 1.

   Repair: write "with the lower of the status it has for RW and the status of Theorem 1".

5. Place: section 2, "In PA".

   Problem: the induction inside a round is not mentioned (see "Base theory" above). It is needed for nonstandard $d$. This is an omission, not an error.

   Repair: add one sentence: "Within a round the same is proved for all positions after $p$ with equal content, by induction on the moves left."

6. Place: script, comment on the rule `core`.

   Problem: it says the note calls the rule "core". The note calls it $R^{c}$.

   Repair: change the comment.

## What the result depends on

- Theorem 1, Corollaries 2 and 4, and Propositions 5 and 7: only the definitions of RW, Q and FP.
- Proposition 6, repaired as in (a): sections 3.1 to 3.4 of `replay-windows.md`. Those were read by two readers as part of a claim on the scheme of all $RW_d$.
- Proposition 6, repaired as in (b): also `one-whole-word.md`, a draft.
