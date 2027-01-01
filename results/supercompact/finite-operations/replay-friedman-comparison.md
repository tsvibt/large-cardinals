> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/replay-friedman-comparison.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# What survives translation to Friedman's finite functions?

26 December 2026 · Comparison note and draft reduction

**Decision.** Treat replay after stabilization as a variant of Friedman's finite functions. The comparison between prescribed powers and stabilization remains interesting. The stabilized statement by itself gives little evidence for a separate mechanism associated with supercompactness.

The closest reference is Harvey Friedman, [Finite functions and the necessary use of large cardinals](https://arxiv.org/pdf/math/9811187), §5.1, especially the definitions of DFNL and RCN on p. 837 and Lemma 5.3 on p. 840. The published headline Proposition B is farther away.

## A single-rule formulation

Write $h(x)=\max x$. Use a finite ordered alphabet $X$ and a domain $A\subseteq X^r$ containing all constant tuples and closed under coordinate reselection. A Friedman rule computes
$$
 u(x)=\min\left(\{h(x)\}\cup
 \{j\in X:\exists y^1,\ldots,y^t\in A\ 
 \big[(\forall i\ h(y^i)<h(x))\land B(x,j,\bar y,u(\bar y))\big]\}\right)
$$
where $B$ is a finite test of the joint order type including ties. Thus $u$ is exactly the kind of recursion in Lemma 5.3. In the paper the alphabet is the field of the domain, equivalent to our convention by closure and increasing renumbering.

Say a function on $A$ has a replay of length $p$ if there are $a_0<\cdots<a_p$ with $\{a_0,\ldots,a_p\}^r\subseteq A$ and increasing maps $s_i:X_{<a_p}\to X$ for $i<p$. Each fixes points below $a_i$ and sends $a_j$ to $a_{j+1}$ for $i\le j<p$. For $x\in A$ below $a_p$ require $s_i x\in A$ and $u(s_ix)=s_i(u(x))$.

Let $Q$ say that **for each rule and each $p$ some domain has a replay of length $p$ for its output**. This changes the conclusion of Lemma 5.3. The lemma asks for regressive regularity on the designated cube. The following is an equivalence with $Q$, not a claim that Friedman's original conclusion suffices for replay.

## Proposed equivalence over ZFC

Let $R$ be the simultaneous stabilized replay statement in [replay-after-stabilization.md](replay-after-stabilization.md). I get $R\iff Q$.

**From $R$ to $Q$.** Given $r,p,t,B$ use word length $n\ge\max(r,p,t+2)$. Pad each $r$-tuple $x$ by repeating its last letter to get $Px$. On padded keys define an operator by the rule above using current input values at padded lower keys. Test $j<h(x)$ only when the diagonal key $j^n$ is present. Use the maximum letter elsewhere. This guard makes the rule invariant under increasing partial renaming. The result is decreasing under graph extension, depends only on strictly lower rows, and has a certificate with at most $t+2$ entries including the current key. Its stabilized output on $Px$ is $u(x)$ on $A=\{x:Px\in D\}$ since every diagonal is present in $D$. Padding commutes with the shifts, which restrict to the first $p+1$ anchors. This retains the full replay equations, before passing to the weaker regressive conclusion.

**From $Q$ to $R$.** Fix $n$. There is one finite list of local order-type rules for all the operators in $R$, valid uniformly once the alphabet has at least $q=n(n+1)$ letters. To see this, at $x$ take every restriction of the input on at most $n-1$ strictly lower keys, adjoining $x\mapsto h(x)$. The least of the answers at $x$ on these graphs equals the full answer. The order law gives one inequality. A width witness and delay give equality. Each graph uses at most $q$ letters, and relabeling forces the answer to be one of them and to depend only on their order type. The stabilized output therefore obeys a Friedman rule. An offer from the current coordinates alone can be described without any lower witness. The next paragraph explains dummy witnesses. This is the same argument as §3 of the original note.

Pack this finite list into one Friedman recursion on longer tuples. For each index $i$ choose a distinct binary string of a common length. Encode the calculation at $x$ using an extra letter $c<\min x$ and the key
$$
          e_i(c,x)=(c,x,\text{the string for }i
                    \text{ written using }c\text{ and }h(x)).
$$
The first letter recovers $c$, the next $n$ recover $x$, and the last block recovers the index. The key has the same height as $x$. At this key use just rule $i$, requiring that every genuine witness be of the form $e_i(c,y)$ with the same marker and index and $c<\min y$. Restrict candidates to $j>c$ that are selected from the letters of the tested graph as above. The offer tests are finite order tests. Pad short witness lists by the constant tuple on $c$, available strictly below every encoded key. Give all other keys their maximum by allowing no offers. This is one rule of the required form, including for rules with zero genuine witnesses.

Apply $Q$ with enough anchors to have at least $q$ anchors above the first, as well as at least $n+1$ above it. Now choose $c$ to be the first anchor. On letters above $c$, retain those $v$ for which the two letters $c,v$ occur together in a key of the resulting domain. Use the domain $D$ of $n$-words $x$ above $c$ with $e_i(c,x)$ present. This is independent of $i$ by closure under coordinate reselection, since all encodings have precisely the same letter set. The domain contains all diagonals on the retained alphabet and is closed under coordinate reselection. By height induction, the separate encoded parts compute all the stabilized outputs on this one $D$. Every selected letter other than $c$ is in the retained alphabet, by the encoded witnesses and induction.

Use the next $n+1$ anchors after $c$ and the corresponding shifts, restricting each to the retained prefix. They fix $c$ and carry retained letters to retained letters, as witnessed by the encoded diagonal words. They preserve all encodings and hence every output simultaneously. Increasing renumbering gives $R$.

## What is unresolved

This removes the entire transformation monoid and the apparent extra quantification over many rules from the stabilized principle. The genuine remaining issue is the shift conclusion. Exact replay implies regressive regularity by sliding occupied slots across neighboring gaps. That argument does not reverse. I have not proved or ruled out a reduction from Friedman's original principles to the strengthened conclusion. Similar outer consistency bounds do not decide that implication.

The comparison between prescribed powers and the final power in §5 of the original draft involves intermediate states, which the translation above does not identify with Friedman's regressive conclusion. The compilation also increases tuple arity and uses arbitrarily many lower witnesses. It does not decide the width-two problem.
