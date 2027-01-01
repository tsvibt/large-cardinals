> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/finite-squares.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# How long can a finite increasing map keep moving?

*Research note, December 23, 2026. Proposed proof, without independent verification.*

The question below is about families of subsets of a finite interval. I claim a lower bound by adapting Boyang Hu's proof for Laver tables [1]. The main modification is in §5. The reduction uses a single commuting square with an initial segment condition. Different squares can be completed independently. The set theory in the lower bound is suggested by a feature of the resulting model. An elementary embedding exists externally, and we can use its action on predicates even when the model has no set coding its graph.

## 1. The finite question

Take any positive integer $s$. View a subset of $\{0,\ldots,s-1\}$ as the map that lists its elements in increasing order, starting at index $0$, then repeats $s$ forever. We use just the inputs $0,\ldots,s$. Equivalently, $f(s)=s$ and $x<y$ implies $f(x)<f(y)$ or $f(x)=s$. In particular $f(x)\ge x$.

Let $c(f)$ be the first omitted point, using $s$ if there is none. This is also the first point moved, with the same convention. Use ordinary composition, rightmost map first.

A family $F$ of these subsets is admissible when

$$
\forall f,g\in F\quad\exists h\in F\qquad
hf=fg,\qquad c(h)=f(c(g)). \tag{1}
$$

The equation prescribes $h$ on the range of $f$. The other condition says how far the initial run of fixed points must extend. Indeed $c(h)\ge f(c(g))$ would suffice, since if $f(c(g))<s$ the equation forces that point to move.

**Principle P.** For every $n\ge1$ some admissible family has a member $f$ with

$$
0<f(0)<f^2(0)<\cdots<f^n(0)<s.
$$

Let $D(n)$ be the least such $s$ when defined. This is one search with a finite test at each size. The maps and the entire family can be encoded by $s$-bit strings and a $2^s$-bit string, respectively.

**A first obstruction.** $D(1)=2$, $D(2)=3$, but $D(3)=5$. At $s=4$ the only possible three-step map lists $1,2,3$. Completing $(f,f)$ forces the map $r$ listing $0,2,3$. Completing $(r,f)$ would require $h(0)=2$ and $h(2)=3$, leaving nowhere for $h(1)$. The example in §2 supplies $s=5$. For the first two values use all subsets at $s=2,3$ respectively. Removing the initial segment condition makes the problem trivial — the maps $x\mapsto\min(x+k,s)$ commute, so one can always take $h=g$.

**Claim.** Write $T$ for ZFC plus “there is a proper class of strongly uplifting cardinals.” My proposed implications over PA are

$$
\mathrm{LT}\ \Longrightarrow\ \mathrm{P}\ 
\Longrightarrow\ \mathrm{RFN}^{\mathrm{arith}}_{\Sigma^0_1}(T).
\tag{2}
$$

Here LT means that the first-row periods of the classical Laver tables are unbounded. The last statement asserts correctness of all $T$-proofs of existential arithmetic sentences with bounded matrix, uniformly in the codes and numerical parameters. It implies $\operatorname{Con}(T)$. There is also a growth conclusion in §7.

The upper implication is immediate from [1, §3.1]. At level $s$ take the set of underlying maps $t\mapsto v_s(a*2^t)$ for all row indices $a$, where $v_s$ is the truncated two-adic valuation and $v_s(0)=s$. For each pair, choose any representatives and take the map given by their Laver product. Equations (3.2)–(3.3) there give (1). Under LT, equation (3.5) gives the first row as the truncation at $s$ of a strictly increasing total function on the naturals sending $0$ to $1$. Take $s$ above its $n$th iterate at $0$. This also gives an upper bound from I3 by the classical theorem of Laver.

I do not know if either implication in (2) reverses. In particular the argument does not identify an independent large-cardinal upper bound below the Laver one.

## 2. A real loss of algebraic structure

For a map $f$ use the integer mask $\sum_{i\in\operatorname{range}(f),\,i<s}2^i$. At $s=5$ take

$$
F=\{0,1,2,3,4,5,6,7,8,9,10,11,12,15,16,17,18,19,20,21,22,23,24,27,28,31\}.
$$

This is the family of underlying Laver maps at that size, after forgetting row indices. Mask 22 lists $1,2,4$. The following entries are forced for **every** operation $*$ choosing witnesses to (1) on $F$.

| $a$ | $a*21$ | $a*6$ | $a*28$ |
|---|---|---|---|
| 7 | 5 | 6 | 4 |
| 15 | 5 | 6 | 12 |

Also $21*6=28$. Thus left distributivity applied to $a*(21*6)$ would give $5*6=4$ and $5*6=12$. Here is an exhaustive check, independent of the Laver construction.

```python
s = 5
F = set(range(32)) - {13, 14, 25, 26, 29, 30}
def row(m):
    return [i for i in range(s) if (m >> i) & 1] + [s]*(s + 1 - m.bit_count())
def c(f):
    return next((i for i, v in enumerate(f) if i != v), s)
def lifts(a, b):
    f, g = row(a), row(b)
    return {m for m in F if c(row(m)) == f[c(g)]
            and all(row(m)[f[i]] == f[g[i]] for i in range(s+1))}
assert all(lifts(a, b) for a in F for b in F)
assert lifts(21, 6) == {28}
for a, t in [(7, 4), (15, 12)]:
    assert [lifts(a, b) for b in (21, 6, 28)] == [{5}, {6}, {t}]
for s in [2, 3]:
    F = set(range(1 << s))
    assert all(lifts(a, b) for a in F for b in F)
```

This separates the laws on individual families. It leaves open whether one can build some other, possibly larger, family with coherent choices from sufficiently long orbits. Dougherty and Jech [2, Definition 5.1] put left distributivity into their definition of an embedding algebra on $\omega$.

## 3. Making long trials from a single orbit

Adjoin the identity and close $F$ under composition. The result still satisfies (1). To lift $g$ through $f_1 f_2$, first lift through $f_2$, then through $f_1$. To lift $g_1 g_2$ through $f$, compose the two lifts in the given order. The latter uses $c(uv)=\min(c(u),c(v))$. For a formal induction first lift a generator through an arbitrary word, then lift an arbitrary product of generators through that word. The identity causes no problem. Write $L_f(g)$ for **any** witness, using the same witness throughout a calculation where it has already been fixed. In particular

$$
g\text{ fixes }[0,a)\quad\Longrightarrow\quad L_f(g)\text{ fixes }[0,f(a)).
\tag{3}
$$

We use [1, §§5–9] as a reference for the proof. The rest of this note gives the changes needed to apply that argument. In a trial, replace Hu's indexed rows by this monoid of actual maps. An edge $S\to T$ between increasing $(H+1)$-tuples below $s$ requires $S_H<T_0$ and, for each $1\le r\le H$, a map $Q$ fixing $[0,S_0)$ with

$$
QS_i=T_i\quad(i<r),\qquad QT_{r-1}\le T_r.
$$

Images of edges remain edges up to saturation by (1) and (3). Edges compose. For the $r$th witnesses $Q$ of $S\to T$ and $J$ of $T\to V$, use $L_J(Q)$. Here $J$ fixes $S$, and $L_J(Q)V_{r-1}=JQT_{r-1}\le JT_r<JV_{r-1}\le V_r$.

**Orbit lemma.** Put $H\ge6$ and $N(H)=(H+1)2^{(2H+3)(H+1)}$. An orbit $u_i=f^i(0)$ strictly increasing through $u_{N(H)}<s$ gives a trial of length and height $H$ admitting every $x\le H$ in the sense of [1, Definition 5.3].

*Proof.* Lifting $f$ through $f^a$ gives a map fixing $[0,u_a)$ and moving $u_i$ to $u_{i+1}$ for $a\le i<N(H)$. Consequently we can prescribe a finite list of moves $u_{a_i}\mapsto u_{b_i}$ when the $a_i$ increase, the displacements $d_i=b_i-a_i$ are nonnegative and nondecreasing, and the targets are within the orbit. Apply the shifts at $a_i$ in descending order of $i$, each $d_i-d_{i-1}$ times with $d_{-1}=0$. The map fixes everything below $u_{a_0}$. If applied also to any later orbit point, it translates its index by the last displacement whenever that output stays in range.

Thus, for two separated tuples of orbit points with source indices $a_i$ and target indices $b_i$, the inequalities $b_i\ge2b_{i-1}$ suffice for an edge. Indeed the displacements increase since all the $a_i$ are below $b_0$. For position $r$ prescribe just the first $r$ moves. At index $b_{r-1}$ the output index is $2b_{r-1}-a_{r-1}\le b_r$.

Take $B=(u_0,\ldots,u_H)$ and blocks

$$
S^j_i=u_{(H+1)2^{(H+1)j+i}}
\qquad(0\le j\le 2H+2,\ 0\le i\le H).
$$

Every block follows $B$ and every earlier block by an edge. Take as the synchronized chain $S^{H+2},\ldots,S^{2H+2}$. A single map $P$ advances every block except the last, by prescribing all the moves together. Target indices are source indices multiplied by $2^{H+1}$, so the displacements increase.

In the cell notation of [1, §5.2], take $c=(S^0_0,(S^0_1,\ldots,S^0_6))$ and $d$ the corresponding cell from $S^1$. Then $Pc=d>c$ and $P$ fixes everything below the first coordinate of $c$. Both cells have the required witnesses at the start of the synchronized chain by the six-move construction just proved. Finally, deleting the last coordinate from $B$ and the first $x$ blocks gives a chain of $x$ edges ending before the synchronized chain. This is precisely the bound $e(x)<S^{H+2}_0$ needed for admission. $\square$

All this construction fits in PA. The exponential expense here is harmless for eventual domination.

## 4. Which part of Hu's argument needs changing?

Use the tests, label domains, and logical calculus of [1, §§5–6]. The notation below recalls the interfaces for the proof. Write $M$ for the submonoid fixing $B$ pointwise. It is closed under taking any witness to (1) for its members. All actions from here on belong to $M$.

- A positive cell $c$ has coordinates $p_c<a_c=A^c_0<\cdots<A^c_5$ above $B_H$. At time $v$ they lie below $v$. A lower cell ends below $p_c$, or is the bottom cell. Eligibility $E_c$ is the six-move condition of [1, (5.2)].
- Write $X|v$ for extension to time $v$, $JX$ for transport from time $t$ to $Jt<s$. Slots compose by ordinary composition of the maps. An action fixing $[0,t)$ acts on $X$ by extension. These are [1, (5.3)].
- A rank $r$ test sees the first $r+1$ column entries. It persists under transport and increasing the last coordinate. The command $[z\,;\,\Delta]$ rules out a simultaneous instance of its premises $\Delta$ with fresh inputs $z$ after any action defined through the command's last coordinate. It has rank one above the largest premise rank. Write $KA$ for the unbound one-premise command. We use the compression rule [1, Lemma 5.4]. In particular, a contradiction on chains of uniformly bounded length with extra premises implies the corresponding command after one additional edge.
- In [1, §6], $H_x$ denotes low qualification of a label, of rank at most one, and $G_x$ adds eligibility of its cell. The preorder $\preceq$ compares both signs of all readings, including in later slots, within one cell. A map fixing the cell of $x$ gives $Jx\preceq x|Jt$ by [1, Lemma 6.1]. In that proof take any $L_I(J)$ to compare the two labels in a later slot indexed by $I$. Its effect after $I$ is fixed by (1). No relation between two choices of a lift is used.
- Use $D^\pm_\varphi$ for formula signs and $B^\pm$ for the guarded signs [1, (6.4)] for two inputs $u=(x,y)$. We use [1, §§6.2–6.3] for complementarity and comparison. In particular, if three low-qualified pairs satisfy $u\preceq w_1\succeq w_2$, then $B^\epsilon(u),KB^\epsilon(w_2)$ close in some uniform number $m$ of edges. One can pad these two comparisons by four equalities in [1, (6.5)].

These results use only composition, (1), and (3). In particular slot equality is equality for the same composite map. The main issue is [1, §7]. A record there retains a shift as part of its data. Transporting that shift repeatedly would need coherence of the choices of lifts. We instead aim for the following unrestricted ordinary comprehension in the auxiliary structure, for every positive $c$ and formula of its language with parameters $\vec p$.

$$
R(Z,x,y)\quad\longleftrightarrow\quad
x<c\ \land\ y<c\ \land\ \varphi(\vec p,x,y),
\qquad \operatorname{cell}(Z)=c.
\tag{4}
$$

Here $x<c$ means $\operatorname{cell}(x)<c$. No occurrence of the external shift is allowed in $\varphi$. The price is that (4) supplies no graph of the elementary embedding. The gain is that a record can be based on just **one prefix**.

## 5. The replacement for the record lemma

Choose $b=1+\max(6,\operatorname{rk}KB^+,\operatorname{rk}KB^-)$ and take sufficient height, in particular $H\ge b+1$. At a column $O$ with fully qualified parameters $\vec p,c$, retain

$$
\lambda=(O_{\le b},\vec p,c),\qquad r(\lambda)=O_b.
$$

Allow all transports of these data defined through $O_b$. Transport acts on each coordinate and parameter directly. At time $v>r(\lambda)$ propose a label $Z(\lambda,v)$ in cell $c$ with slot $(w,J)$ equal to $Z(J\lambda,w)$. In particular transport of the stored data composes on the nose.

### 5.1. Readings

At prefix $(v,t_1,t_2)$ use constant negative answers outside the range $x,y<c$ (positive reading false, negative reading true). In range, put $u=(x,y)$. The reading $R^\epsilon$ holds if some $W\in M$ fixes $[0,a_c)$ and, on writing $A=WO_{\le b}$, satisfies

$$
A_0=v,\qquad A_1=t_1,\qquad A_b<t_2,
$$

together with the command

$$
[\,w_1,w_2\,;\,
u\preceq w_1\succeq w_2,\ H_{w_1},H_{w_2},
KB^\epsilon(W\vec p,w_2)\,](A\,;t_2).
\tag{5}
$$

Here $H$ on pairs is componentwise. The notation means that the premises are evaluated on their respective prefixes of $A$, with the terminal bound of the command set to $t_2$. In full, for every $J$ with $Jt_2<s$ there must be no two pairs at time $JA_0$ satisfying the displayed premises on $JA$, with $Ju$ and $JW\vec p$ as parameters. There is no qualification premise for $u$.

Both readings increase with the input labels. They persist when $t_2$ increases. For covariance by $L$ use $\widehat W$, that is, any lift of $W$ through $L$. The new image prefix and parameters are exactly $LA,LW\vec p$, so composition proves the command. For [1, (6.2)], if $L$ fixes $[0,a_c)$, a witness $W$ for the data $L\lambda$ gives the witness $WL$ for $\lambda$ at any common time. Both data have the same lower range as $Lp_c=p_c$. Finally if $L$ fixes $[0,v)$, then $L\lambda=\lambda$ literally, including the parameters by the slot rule. All future fields therefore agree as well.

### 5.2. Admission to the label domain

Use the two bits of [1, §7.2] with the new readings. For clarity denote the three tests there by

$$
L_0=[x,y<c\,;\, R^+,R^-],\quad
D_1=K L_0,\quad
D_2=[x,y<c\,;\, K R^+,K R^-],
$$

where each binding includes low qualification. For $i=1,2$ set bit $S_i$ at time $v$ if some $W$ fixing $[0,a_c)$ gives $r(\lambda)<WA^c_0$, $WA^c_5<v$ and $D_i$ on $W A^c$ using this same source $\lambda$.

Here are the details ensuring that these definitions can be used before the label has been admitted.

1. They refer only to the proposed readings and the already enumerated lower inputs. Each $D_i$ uses the readings under two command negations. Thus for $L$ fixing $[0,a_c)$, truth for $L\lambda$ implies truth for $\lambda$ at a common prefix. After a further action $J$, compare $JL\lambda$ with $J\lambda$ using a lift of $L$ through $J$, which fixes $[0,Ja_c)$. This is exactly the same two-reversal argument, since the witness substitution of §5.1 works at every common time.
2. Covariance of the bits follows by lifting the storing witness. Fixed slots agree because the source is unchanged. If $E_c(T)$ and $r(\lambda)<T_0$, a witness $Q$ of eligibility stores $D_i(T)$ at a successor column. Conversely suppose $S_i$ holds at $T_0$ via $W$. Then $QWA^c_5<QT_0\le T_6<s$. Transport $D_i$ by $Q$ and change the source from $Q\lambda$ to $\lambda$ by step 1. A lift of $W$ through $Q$ fixes $[0,T_0)$ and sends $T_j$ to $QWA^c_j$ for $j\le5$. This contradicts $KD_i(T)$.
3. As in [1, Proposition 7.3], two readings on fully qualified inputs force $D_1$ by covariance, hence $S_1$ one edge later, contradicting the record's $KS_1$ if there is a successor. Two rejections force $KD_2$, contradicting its $S_2$ immediately. These are exactly the clash restrictions in the enumeration. Descending induction on time now admits the records, since strict future slots are already available, and fixed slots carry identical data. When $E_c,L_0,D_2$ hold, the record becomes fully qualified within two edges. Indeed $D_2$ stores $S_2$, and $L_0$ gives $KD_1$ after compression, excluding $S_1$ and hence giving $KS_1$ after another compression.

### 5.3. Why the readings are correct

Suppose $O\to T$ and keep the qualified source data at $O$. At $T$ take any low-qualified $u=(x,y)$ in range. Write $B^\epsilon$ using the original parameters extended from $O$. The following two pairs of assumptions close uniformly along further edges.

$$
B^\epsilon(u),\,K R^\epsilon(Z,u)
\qquad\text{and}\qquad
R^\epsilon(Z,u),\,K B^\epsilon(u).
\tag{6}
$$

**First pair.** Take $T=T^0\to\cdots\to T^m\to F$ with $m$ from §4. For $W$ use the position-two witness of $O\to F$. It extends the old parameters and sends the first two entries of $O$ to those of $F$. In addition,

$$
WO_b < WT^m_H < WF_0 \le WF_1 \le F_2.
$$

If (5) fails at $F$, the offending action $J$ is defined through $F_2$, so $JW$ acts on the entire chain through $T^m$. Pass the counterexample on $JA$ to $JWT$. This uses only the prefixes of the edge $O\to T$ transported by $JW$, since every premise has rank at most $b$. The positive-rank argument of [1, Lemma 5.4] works on these prefixes even when the full column is unavailable.

At time $WT_0$, $Wu\preceq u|WT_0$ by the cell comparison, since $W$ fixes the input cells. Extend the original query at $F_0$ to this time and apply $J$. Thus at $JWT_0$ the first comparison can be strengthened to $JWu\preceq w_1$. The transported guarded sign holds there on $JWu$, as $W$ fixes the old parameters at $O_0$. The remaining $m$ edges contradict the comparison bound. Hence (5) holds at $F$, contradicting the rejection carried there.

**Second pair.** Let $W$ witness the reading at $T$, with $A=WO_{\le b}$. Take the position-$(b+1)$ witness $Q$ of $O\to T$, and let $I$ be a lift of $W$ through $Q$. We have

$$
QA_b<QT_2\le QT_b\le T_{b+1}<s,\qquad
IT_i=QWO_i=QA_i\quad(i\le b).
$$

Consequently $Q$ is an allowed action in (5). Transport $K B^\epsilon$ by $I$ onto $QA$. The parameters there are $QW\vec p$ because $IQ=QW$, and $Q$ takes the source parameters at $O_0$ to their extensions at $T_0$. The input there is $Iu$.

At time $QA_0=QT_0$ we have

$$
Qu\preceq u|QT_0\succeq Iu.
$$

Indeed $Q$ fixes $[0,O_0)$ and $I$ fixes $[0,Qa_c)=[0,a_c)$. Both fix the input cells. All three pairs are low-qualified on $QA$. For the two images use $Q,I$, each of which takes the first two entries of $T$ to those of $QA$. For the center use any lift of $Q$ through itself. It takes those same two entries to their $Q$-images because $QO_i=T_i$ for $i=0,1$, and fixes $[0,T_0)$. Now $w_1=u|QT_0,\ w_2=Iu$ violate (5) under $Q$. This proves the second closure immediately.

**Conclusion.** By compression in (6), $KR^\epsilon$ leads to $KB^\epsilon$ and $R^\epsilon$ leads to $KKB^\epsilon$. Two rejected readings therefore close by guarded complementarity. For two readings branch on $B^+,B^-$. Either branch rejects the opposite guarded sign, contradicting the corresponding double rejection. Abstracting the two inputs yields $L_0,D_2$ after a bounded number of edges. The bounds depend only on syntax. In these compressions one can retain the earlier $O$ by composition of edges, or transport it with the rest of the chain. It is independent of the fresh inputs. Eligibility persists, so §5.2 gives a fully qualified record. On fully qualified arguments the opposite formula sign forces rejection of the guarded sign by [1, (6.4)], and the second closure rules out a wrong reading. This is the requisite replacement for [1, Proposition 7.4].

## 6. From the finite construction to strongly uplifting cardinals

Here is the precise transfer claim. Suppose $T$ proves the arithmetic translation of $\forall x\,\exists\vec y\,\theta(\vec a,x,\vec y)$ for a bounded arithmetic matrix $\theta$. Then some $\ell\ge1$ suffices so that in every trial of length $\ell$ in the monoids of §3, each admitted input $x$ has witnesses $\vec y<s$ for that matrix. The bound on a tuple is componentwise. As in [1, Theorem 5.1], the assertion is to be read arithmetically, uniformly in proof and formula codes.

**Using the construction in [1, §8].** Assume failure at every length. Keep the offending input as a distinguished numerical name and use the open conditions of that section, with two changes.

- For a record, require just an earlier edge $O\to U$ to the current start, the source parameters and cell at $O$ extending to the specified names, and $Z(\lambda,U_0)$ as the record. Advancing the start is valid by edge composition. Transport uses ordinary action on $\lambda$. A new request is met by §5 after dropping a bounded initial part of a sufficiently long trial.
- In transporting a whole realization by $J$, take **one** lift $P'$ of its shift $P$ through $J$ for that realization. Every old pairing is preserved by the same equality $P'J=JP$, also on labels by slot composition. The distinguished cell cut is preserved by (3). There is no shift index inside any record to be reconciled with $P'$. After a second transport, the new shift need only satisfy the requirements of the transported realization.

The command decisions of [1, §8.1] now apply, since a transported initial segment is still an allowed realization. Pairing a name still takes just one edge. The arithmetic least-extension construction, truth equations and quotient by interchangeability are unchanged. In particular [1, Lemma 8.1] gives an elementary map $h$ of the auxiliary structure into itself, taking the distinguished cell $c_0$ to a higher one and fixing labels and cells below $c_0$. Its proof of elementarity compares paired names in one realization, and its proof of fixation uses the preorder comparison of §4. Use §5.3 for the record conclusion (4). The bottom-number argument [1, Lemma 8.2] applies without change. Its short chains come from the base-column witness by (1), (3), as in [1, Lemma 5.2].

**Interpreting sets.** In [1, §9] put $c_i=h^i c_0$ and $B_i$ equal to the labels below $c_i$. Use $R(X,0,y)$ for the unary membership reading in addition to the bottom numerical order as in that section. For [1, Lemma 9.1], (4) gives unary comprehension by ignoring the first input. It gives binary comprehension on a member row squared directly, by restricting both variables to that row. More explicitly, for a label $s$ below $c_0$, apply $h$ to the desired existence assertion with all parameters. Since $hs=s$, its member row is still below $c_0$. Code the desired relation at $c_0$ inside $B_1$ using (4) with the image parameters. Reflect back to $B_0$, then transfer the universally closed result by $h^i$. This works even for parameters outside the segment.

Thus the well-founded representatives, bisimulation quotient, and adjacent-segment argument of [1, §§9.1–9.2] give structures $N_i$ satisfying ZF. The only comprehension used in that argument is the unary and binary comprehension just verified. Both the inclusion and $h$ are elementary from $N_i$ to $N_{i+1}$. As in the proof of [1, (9.2)], the old universe is a transitive set $Y_i=V_{\kappa_i}$ in the next one, with $\kappa_i=Y_i\cap\mathrm{Ord}$. We have

$$
\kappa_0<\kappa_1,\qquad h\kappa_0=\kappa_1,\qquad h|_{Y_0}=\mathrm{id}.
$$

The $N_i$ need not be externally well-founded. These rank equalities, like the following set-satisfaction assertions, are internal. We stop before the embedding-graph construction of [1, §9.3].

### 6.1. A lower bound using just images of predicates

Use the definition of Hamkins and Johnstone [3]. A strongly uplifting cardinal $\kappa$ is inaccessible and for every $A\subseteq V_\kappa$ there are arbitrarily large inaccessible $\gamma>\kappa$ with a predicate $A^*\subseteq V_\gamma$ for which

$$
(V_\kappa,\in,A)\prec(V_\gamma,\in,A^*).
$$

Put $C_i=L^{N_i}$. Use the standard constructible-universe interpretation of ZFC in ZF. Both inclusion and $h$ remain elementary between adjacent $C_i$ by relativization. Under inclusion, $C_i$ is precisely $L_{\kappa_i}$ as computed in $N_{i+1}$, by absoluteness of the constructible stages in the transitive old rank. In particular every ordinal of $C_i$ is less than $\kappa_i$.

First, $\kappa_0$ is inaccessible in $C_1$. It is above $\omega$. A cofinal map from an ordinal below $\kappa_0$ into $\kappa_0$ in $C_1$ would be sent by $h$ to one cofinal in $\kappa_1$ with exactly the same values. All arguments and values are fixed, and the old domain acquires no new members. This gives regularity and cardinality. Likewise there is no surjection from the constructible power set of any $\alpha<\kappa_0$ onto $\kappa_0$. That domain itself belongs to $Y_0$, as do all its elements. Apply the same argument and choice in $C_1$ to obtain the strong limit condition. By elementarity of $h$, $\kappa_1$ is inaccessible in $C_2$.

Now take any $\theta\in\mathrm{Ord}^{C_1}$ and any $A\in C_1$ with $A\subseteq V_{\kappa_0}^{C_1}$. In $C_2$ use $\gamma=\kappa_1>\theta$ and $A^*=hA$. Every point of $V_{\kappa_0}^{C_1}$ is fixed, and this rank has the same elements in $C_2$ by elementary inclusion and transitivity. Hence the predicates agree there. For elementarity use the single formula defining satisfaction for set-sized structures. For each formula code $b$ and finite assignment $v$ in the smaller rank, transfer

$$
\operatorname{Sat}((V_{\kappa_0},\in,A),b,v)
$$

from $C_1$ to $C_2$ both by inclusion and by $h$. One transfer gives the smaller structure's answer and the other gives the larger one's. The answers coincide because $b$ and $v$ are fixed. This covers **all** codes and assignments in $C_2$ for the smaller structure. They lie in the old rank, including assignments of internally finite length. Thus it proves the required internal elementary extension assertion. The existence of such an extension above $\theta$ reflects by inclusion back to $C_1$, with parameters $\kappa_0,A,\theta$. This proves strong uplifting there.

Finally every ordinal of $C_0$ lies below $\kappa_0$. For each such ordinal, existence of a strongly uplifting cardinal above it in $C_1$ reflects to $C_0$. So $C_0$ satisfies $T$. This argument uses no set representing the function $A\mapsto hA$.

### 6.2. Why this gives arithmetic reflection

The numerical identification at the end of [1, §9] uses bottom induction and ordinary unary comprehension. It identifies the bottom names, modulo equality, with $\omega^{N_0}$, with the correct arithmetic operations and bounded satisfaction. The constructible inner model $C_0$ has this same arithmetic. Apply the supplied proof inside the arithmetically defined satisfaction relation for $C_0$ to the distinguished input. Choose bottom names for the resulting witnesses. The bounded matrix holds on these names. Take one common failing realization of that numerical test together with the facts fixing the parameter numerals by successors from zero. It gives genuine witnesses below the size $s$ of that very trial for its own offending input. This contradicts failure and proves the transfer claim.

For the uniformity in PA it matters that these are interpretations on formula codes. Use the same arithmetic predicate for openness and the same induction on the history of requests as in [1, §8]. The changed record predicate is still arithmetic, its finite tables are computed before the decisions, and its closure bounds use just the syntax bounds of §4 and fixed additional edge counts. No truth predicate for the surrounding arithmetic is required. Relativizing formulas to $L$ is a primitive recursive syntax operation. The standard proof of the inner-model interpretation is uniform on axiom instances — for separation and replacement, apply the corresponding scheme to the relativized formula, using the usual constructible reflection argument on its finite subformula list. The extra large-cardinal axiom is a single fixed sentence. Thus the argument evaluates an arbitrary coded proof by induction on its lines, as required for uniform reflection. I have not machine-checked this proposed PA argument.

## 7. Quantitative consequence

Given the proof in §6 and an input $x$, apply P at $N(H)$ with $H\ge\max(6,x,\ell)$. The trial in §3 admits $x$. Truncate its tail to length $\ell$. Therefore there are witnesses with every component below $D(N(H))$. Dummy inputs give (2) for existential sentences.

In fact, assuming P, **$D$ eventually strictly dominates every numerical function computed by a program whose totality $T$ proves**. For such a program, $T$ also proves totality of the program which on input $H$ computes the maximum of its outputs through $N(H+1)$. Express the output and a computation certificate as separate existential witnesses for a bounded matrix. For all sufficiently large $H$ this maximum is below $D(N(H))$. For $N(H)\le n<N(H+1)$ use monotonicity of $D$.

This is a bound on the size of the finite search in §1. It uses no proof codes in the definition of the search. In particular, if $T$ is consistent, $T$ cannot prove P, subject to the proposed reduction.

## References and status

1. Boyang Hu, [Classical Laver tables and the Wholeness Axiom](https://hexagonmath.org/pdf/2612.03816v1), arXiv:2612.03816v1, December 18, 2026. Section numbers throughout refer to this version. Hu proves the theorem for LT. The replacement of the record construction and the lower bound for P here are my proposed adaptation.
2. Richard Dougherty and Thomas Jech, [Finite left-distributive algebras and embedding algebras](https://arxiv.org/pdf/math/9209202), especially §5.
3. Joel David Hamkins and Thomas Johnstone, [Strongly uplifting cardinals and the boldface resurrection axioms](https://jdh.hamkins.org/strongly-uplifting-cardinals-and-boldface-resurrection/), author's summary and definition.

The finite examples have been checked by exhaustive enumeration of their pairs and possible witnesses. The main mathematical point to audit is §5, followed by the uniformity argument in §6.2. No priority claim, exact strength classification, or proof of a separation in consistency strength is intended.

