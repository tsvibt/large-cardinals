> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/supercompact-lift-tables.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# A finite word operation from supercompactness embeddings

**26 December 2026 · [Large cardinal research agenda](../../program/questions-by-cardinal/README.md#supercompact) · Companion program `check-lift-tables.py`**

**Main example.** On words in $1,\ldots,m$, change every $i$ to $i+1$ and every $i+1$ lying after the last original $i$ to $i$. If $i$ is absent change all $i+1$ to $i$. Do it simultaneously. Thus the move on letters 1 and 2 takes $21212$ to $22221$.

This is the exact effect of crossing two adjacent maps in the chains built here from supercompactness embeddings. For $n$ stages there are $2^n$ objects and $3^n$ arrows. For consecutive nonidentity arrows $f,g$ the two new arrows are $g$ restricted to the domain of $f$, and $g(f)$ evaluated on the entire graph of $f$. The inputs are already finite, since a word just says which of the successive steps belong to which link of the chain. The new chain can be used again. **Sections 7–9** give the construction, the finite tables and the period theorem, and can be read first.

The outcome is mixed. Two programs of moves can agree on every word missing even one of the $m$ letters and yet disagree on $12\cdots m$. But for any single program, one-letter inputs taken together determine its eventual period and two-letter inputs determine its entire delay before periodicity. This rules out period growth as the number of embedding stages increases with $m$ fixed.

| What we track | Finite result | Embedding structure used |
|---|---|---|
| Adjacent restrictions and copies (§§7–9) | The last-occurrence rule, braid relations and exact eventual periods | Closure large enough to put the entire restricted graph in the next model |
| Two kinds of set image (§§1–3) | A crossing acts on two bits. A permutation leaves as many distinct sets as it has increasing subsequences, including the empty one. | Internal access to the pointwise image |
| Critical points of compositions and copies (§§4–6) | Insertion into decreasing words. The longest shortest expression has length given by a binomial coefficient. | A sequence of measures increasing in the Mitchell order suffices |

These are research arguments with elementary proofs of the resulting finite laws. The connection to supercompactness lies in the construction of the operations. I make no claim of priority or of a large-cardinal lower bound for these laws.

## 1. The two images and the crossing

For a set-sized argument $X$ write

$$
j_0(X)=j''X=\{j(x):x\in X\},\qquad j_1(X)=j(X).
$$

Take a supercompactness embedding $j:V\to M$ with critical point $\kappa$, $j(\kappa)>\lambda$ and $M^\lambda\subseteq M$. Use embeddings given by set ultrafilters so that restrictions to sets are sets. If $|X|\le\lambda$, both answers belong to $M$, and $M$ sees $|j_0(X)|<j(\kappa)$. At $X=\kappa$ the two answers are $\kappa$ and $j(\kappa)$.

Take an earlier operation $b$ and a later embedding $a$. Put the earlier operation through $a$ to get a copy $a(b)$. In chronological order this changes

$$
b,\ a \quad\longrightarrow\quad a,\ a(b).
$$

For full images this is the familiar identity $a(b)\circ a=a\circ b$. To make it precise for the other choices, work with the **pair of set functions** $B=(b_0,b_1)$ on subsets of a sufficiently long ordinal $\theta$, and with $a(B)$ in the target. There is no application of an embedding to a proper class. The subscripts on $a(B)$ pick a component of this transported pair.

If $a$ has closure through $|\theta|$, then for $X\subseteq\theta$,

$$
\boxed{\quad a(B)_x(a_y(X))=a_y\big(b_{x\wedge y}(X)\big).\quad}
$$

For $y=1$ this is elementarity. For $y=0$, the set $a''X$ belongs to the target and has size below $a(\kappa)$ there. The copied components agree on such small sets because the original components agree on sets of size below $\kappa$. The answer is the set of $a(b(t))$ for $t\in X$. Here $b(t)$ denotes the underlying ordinal map.

Thus a choice made **after** crossing has the following explanation **before** crossing.

| New bits, in order $a,a(b)$ | Old bits, in order $b,a$ |
|---|---|
| 00 | 00 |
| 01 | 00 |
| 10 | 01 |
| 11 | 11 |

This is the four-entry bit operation $R(y,x)=(y\wedge x,y)$. On triples both sides of the braid relation send $(u,v,w)$ to $(u\wedge v\wedge w,u\wedge v,u)$. The meet operation is an elementary example of self-distributivity. What needs explaining here is its exact interpretation for the two set images.

### A worked crossing

Start at $\kappa$. Choose $b$ first, then choose $a$ with closure past $b(\kappa)$. Before crossing the four answers are

$$
\kappa,\quad a(\kappa),\quad a''b(\kappa),\quad a(b(\kappa)).
$$

The middle two are incomparable under inclusion. Their intersection is $\kappa$, and $a(\kappa)$ as an **element** belongs to the pointwise image $a''b(\kappa)$. The crossing loses exactly that pointwise image. After crossing the two ways to continue from $a''\kappa$ coincide.

### Where supercompactness enters

Let $e:\gamma\to\mathrm{Ord}$ be an injection, for example $b\upharpoonright\gamma$. The condition

$$
a''(e''\gamma)\in M_a
$$

is exactly $a''\gamma\in M_a$: apply the image or inverse image under $a(e)$ in $M_a$. For arbitrarily large $\gamma$, with critical point $\kappa$ and $a(\kappa)>\gamma$, this is the standard seed characterization of supercompactness. In the reverse direction derive the normal fine measure by asking which $a(A)$ contain $a''\gamma$.

This is the closure needed for the **internal** calculation at arbitrary widths. The bit identity in isolation is much weaker. Just knowing there is a small set in the target *covering* $a''\gamma$ gives no license to evaluate a target function at the precise set $a''\gamma$.

There is already a failure for a normal measure on $\kappa$. Its ultrapower $a$ is continuous at $\kappa^+$, by bounding the range of each representative $\kappa\to\kappa^+$. If $a''\kappa^+$ belonged to the target it would be a cofinal subset of the target's regular cardinal $a(\kappa^+)$ of order type $\kappa^+<a(\kappa^+)$. Thus this particular internal input is missing.

## 2. A finite lattice of actual sets

Start with $X=\kappa$. Pick $j_1,\ldots,j_n$ with common critical point $\kappa$, each with closure past the ambient ordinal reached by all previous full images. More explicitly, put $\theta_0=\kappa$ and $\theta_i=j_i(\theta_{i-1})$. Choose the closure cardinal at stage $i$ larger than $\theta_{i-1}$. One supercompact cardinal supplies every finite length.

A subset $S$ of the stages specifies the full images. Use pointwise images at all other stages. Denote the resulting subset of $\theta_n$ by $X_S$.

### The representation is faithful

For any two histories one has

$$
X_S\cap X_T=X_{S\cap T},\qquad X_S\subseteq X_T\iff S\subseteq T.
$$

The intersection equation follows by induction. The mixed case uses $j(A)\cap j''B=j''(A\cap B)$. Every intermediate set has size at least $\kappa$, so the full image has at least $j(\kappa)$ elements in the target and the pointwise image fewer. Both operators preserve strict inclusion. This proves strictness for proper inclusions of histories and hence the equivalence by intersection.

In fact the $2^n$ Boolean regions all exist. Starting with one region, at each stage split each old region $C$ into $j''C$ and $j(C)\setminus j''C$. The first still has size at least $\kappa$, and the second has at least $j(\kappa)$ elements in the target. Label a point by the set $D$ of stages at which its region took the second part. It belongs to $X_S$ exactly when $D\subseteq S$.

### Compression is an operation on the same family

Let $e_S$ be the increasing enumeration of $X_S$. Then

$$
\operatorname{otp}(X_S)=j_{i_r}\cdots j_{i_1}(\kappa),\qquad
e_S^{-1}[X_T]=X^{\,S}_{S\cap T},
$$

where $S=\{i_1<\ldots<i_r\}$ and the superscript means run just the subsequence of embeddings in $S$, keeping the original stage names. If the last stage is pointwise in $S$, the enumeration is $j\circ e_{\rm old}$ and the stage disappears on taking ranks. If it is full, the enumeration is $j(e_{\rm old})$ and taking ranks preserves the other history's last bit. This proves both formulas by induction. In finite terms, asking which positions of one list also occur in another deletes precisely the coordinates absent from the first history.

## 3. What survives a permutation?

Write $\pi$ as the final list of original stage numbers. Produce it by inserting the stages in increasing numerical order. At step $m$, move the new embedding $j_m$ left over the desired suffix, transporting each operation it passes through $j_m$. Each pair crosses at most once.

**Theorem.** The sets obtainable by all choices of the two images in the final list are exactly the $X_S$ satisfying

$$
i<j,\quad j\text{ before }i\text{ in }\pi,\quad i\in S
\quad\Longrightarrow\quad j\in S.
$$

In particular the number of distinct sets is the number of increasing subsequences of $\pi$, counting positions and including the empty subsequence.

**Domain check.** A stage can be carried as two possibly partial set functions on subsets of its input ordinal. Both are defined and agree with the pointwise action of the underlying ordinal map on all sets of size less than $\kappa$. This invariant holds initially. When moving $a=j_m$ over a suffix, all possible inputs at the start of that suffix lie in a fixed previous ambient ordinal $\theta$. The full choice gives $a(X)$, so the copied suffix evaluates by elementarity on every old history. The pointwise choice gives $a''X$ of size below $a(\kappa)$ inside the target. Throughout the copied suffix both components then act pointwise, preserving small size. The invariant for later insertions persists since every subset of the copied input ordinal of external size below $\kappa$ belongs to $M_a$ by closure. This argument allows old stages that are themselves copies.

**Bit calculation.** If the new stage is full, all earlier bits survive. If it is pointwise, all earlier stages it passed are forced to zero in the old description. Equivalently, from proposed final bits $z_i$ indexed by original names, the effective bit at $i$ is

$$
s_i=z_i\wedge\bigwedge_{j>i,\ \pi^{-1}(j)<\pi^{-1}(i)} z_j.
$$

One can see this by undoing the insertions. The inversion relation is transitive, so a bit already forced to zero cannot create a new dependency beyond the displayed ones. The result obeys the implication in the theorem. Every compliant bit string is unchanged by the formula, so every one occurs. Faithfulness from §2 separates the outputs.

The compliant subsets are upper sets of the partial order $i\prec j$ given by $i<j$ and $j$ preceding $i$. Each is determined by its minimal elements. An antichain consists of just those positions that read in increasing order. This proves the count.

For example $\pi=312$ imposes $1\Rightarrow3$ and $2\Rightarrow3$. The five histories are $\varnothing,\{3\},\{1,3\},\{2,3\},\{1,2,3\}$. In general the original order gives $2^n$ distinct sets and reverse order gives $n+1$.

This proof concerns the explicit insertion construction. The finite bit operation satisfies the braid relation unconditionally. For repeated crossings, §7 gives the domain argument and follows the underlying graphs themselves.

## 4. A different finite table from the same embeddings

Consider a weakly decreasing word on the digits $0,\ldots,n-1$, of length at most $h$. Include the empty word. For each nonempty such word $ab$ with last digit $b$ define a move.

> If the input begins with the prefix $a$ and the next digit is absent or at most $b$, insert $b$ just after $a$. Otherwise do nothing. Keep only the first $h$ digits.

These moves generate a finite monoid under composition. The table below gives all generators for two digits and length two. The blank word is $\epsilon$.

| Move | $\epsilon$ | 0 | 00 | 1 | 10 | 11 |
|---|---|---|---|---|---|---|
| 0 | 0 | 00 | 00 | 1 | 10 | 11 |
| 00 | $\epsilon$ | 00 | 00 | 1 | 10 | 11 |
| 1 | 1 | 10 | 10 | 11 | 11 | 11 |
| 10 | $\epsilon$ | 0 | 00 | 10 | 10 | 11 |
| 11 | $\epsilon$ | 0 | 00 | 11 | 11 | 11 |

There are 15 different transformations, including the identity. Exactly two require three moves. The question of how long an arbitrary composition can resist shortening has an exact answer in §6.

## 5. Deriving the digit rule

Renumber the embeddings from zero, with higher indices still indicating later stages. Choose them to be ultrapowers by set ultrafilters $U_i$ on $I_i$. Enlarge each closure cardinal in advance to dominate the ranks and transitive closure sizes of all previously chosen measures and their index sets. Write $M_i$ for the target of $j_i$. For $i<r$ we then have

$$
U_i\in M_r\cap V_{j_r(\kappa)},\qquad {}^{I_i}M_r\subseteq M_r.
$$

For a finite word $w$ let $J_w$ be the ordinary composition of its letters' embeddings, leftmost outermost, and let $\lambda_w=J_w(\kappa)$. Empty composition means identity. These are external compositions of class maps on sets. We only use their action on ordinals and on set-sized functions. The order types in §2 are the special case of distinct decreasing digits.

### Why a lower letter disappears in front of a higher one

Say an ordinal is fixed by small measures if every ultrapower by a countably complete ultrafilter in $V_\kappa$ fixes it. This is first-order expressible using the well-order of equivalence classes of functions into the ordinal. The inaccessible $\kappa$ has this property. For a small index set, all initial segments of its ultrapower of $\kappa$ have size below $\kappa$, and the constant functions are cofinal.

If $\beta$ has the property, $M_r$ thinks $j_r(\beta)$ is fixed by all its countably complete ultrafilters in $V_{j_r(\kappa)}$. It therefore thinks this about every original small measure and every $U_i$ with $i<r$. For each such measure the internal and external ordinal ultrapowers agree, because all functions from its index set into the ordinal belong to $M_r$. Hence $j_r(\beta)$ has the property again and

$$
j_i(j_r(\beta))=j_r(\beta)\qquad(i<r).
$$

Induction applies this argument to every $\lambda_w$. Thus adjacent letters $ir$ with $i<r$ reduce to $r$. The surviving words are exactly the weakly decreasing ones, and they are distinct. Indeed every word using only letters below $r$ takes $\kappa$ strictly below $j_r(\kappa)$, since all its letters fix that bound. A word starting with $r$ reaches at least that bound. Cancel common initial letters by strict monotonicity to get lexicographic order, with a proper prefix smaller.

This is precisely ordinal addition in Cantor normal form. Identify $w=w_1\ldots w_l$ with $\omega^{w_1}+\cdots+\omega^{w_l}$, including zero for the empty word. From now on use ordinal subscripts to denote the corresponding words. In particular

$$
J_a(\lambda_z)=\lambda_{a+z}.
$$

### Why a copied operation inserts a digit

For a digit $b$ take the ordinal function $j_b$ restricted to an ordinal $\Theta$ larger than all $\lambda_w$. Use a set restriction whose graph records the first moved point $\kappa$. Transport that graph by $J_a$ and call the result $K$. Its first moved point is $\lambda_a$. To justify this even for an external composition, transport one graph at a time. Being an increasing function on an ordinal with a specified first moved point is absolute between each transitive target and the universe. Transport of function evaluation works one step at a time as well.

On the ordered orbit the rule is therefore

$$
K(\lambda_x)=
\begin{cases}
\lambda_x & x<a,\\
\lambda_{a+\omega^b+z} & x=a+z.
\end{cases}
$$

In the second case $z$ exists uniquely by taking the order type of the tail of $x$ after its initial segment of type $a$. The equation follows by applying $J_a$ to $j_b(\lambda_z)=\lambda_{\omega^b+z}$.

Suppose the digits of $a$ followed by $b$ are weakly decreasing. The formula is precisely insertion from §4 before truncation. If $x$ first differs from $a$ by a larger digit, that digit absorbs the inserted letter. When $a$ is a prefix, a larger next digit likewise absorbs $b$. Otherwise $b$ stays. Thus the first $h$ output digits depend only on the first $h$ input digits, even for words much longer than $h$. This proves the quotient assertion for these generators and all their compositions.

The restriction on the digits matters. For instance, take $a=00$ as a two-digit word and $b=1$. Inserting the higher power can erase both initial zeros. Inputs 00 and 000 agree to length two, but the unrestricted formula gives 1 and 10. So the finite table does not capture every possible copy.

### Which cardinal strength was used?

For §§4–5 an increasing sequence of normal measures on the same $\kappa$ in the Mitchell order suffices. In that case $U_i\in M_r$ for $i<r$, the measures have rank below $j_r(\kappa)$, and each target is closed under $\kappa$-sequences. These were the only features used. This explains why critical points alone lose the distinction exposed by the whole-set calculation in §1.

## 6. Size and shortest expressions

Let $A(n,h)$ be the number of transformations and $D(n,h)$ the largest minimum number of moves needed to express one of them. Then

$$
\begin{aligned}
A(n,0)&=A(0,h)=1,\\
A(n,h)&=(1+A(n-1,h))A(n,h-1),\\
D(n,h)&={n+h-1\choose n}\qquad(n,h\ge1).
\end{aligned}
$$

Moreover two transformations with the same range are identical. For example $A(2,h)=\prod_{i=1}^h(1+2^i)$.

**Proof.** Let $p=n-1$. Split the ordered state set into $L$, words without $p$, and $R$, words beginning with $p$. These are copies of the state spaces for $(n-1,h)$ and $(n,h-1)$ respectively. The generators other than the one-digit move $p$ act independently on the two blocks. The exceptional move $B$ prefixes $p$ everywhere, truncates, and maps onto $R$.

Without $B$ the map is a pair of independent transformations. With $B$ it has the form $v\circ B$ for a transformation $v$ on $R$. Here are details of moving $B$ to the start of the execution.

* A move labeled by the word $t$ before $B$ can be performed after $B$ by the move labeled $pt$. If $|t|=h$ it becomes invisible. This follows directly by prefixing and truncating.
* A second $B$ acting after the first acts on $R$ by the one-digit move on its suffix, or by the identity if $h=1$.

The two cases are disjoint because only the second misses $L$. Since $B$ is onto $R$, different $v$ give different maps. This proves the count and, by induction on the same blocks, uniqueness from the range.

The maximum minimum length without $B$ is $D(n-1,h)+D(n,h-1)$ since no expression involving $B$ preserves $L$. With $B$ it is at most $1+D(n,h-1)$. For one digit the maximum is $h$, since the empty word can grow by only one letter each time and the reduction gives the matching upper bound. For $n>1$ and $h>0$ the first bound dominates. With $D(n,0)=0$ this gives the displayed binomial coefficient.

| Digits | Length | States | Maps | Maximum shortest expression |
|---:|---:|---:|---:|---:|
| 1 | 5 | 6 | 32 | 5 |
| 2 | 2 | 6 | 15 | 3 |
| 2 | 3 | 10 | 135 | 6 |
| 2 | 4 | 15 | 2,295 | 10 |
| 3 | 2 | 10 | 64 | 4 |
| 3 | 3 | 20 | 8,704 | 10 |
| 5 | 2 | 21 | 1,956 | 6 |

## 7. Repeated crossings give a word algebra

The two-bit calculation described a crossing with a fresh, larger embedding. To cross again we have to know whether the graph being copied is available inside the next source. The following construction keeps exactly such graphs. It gives a different finite rule for arbitrarily many crossings.

### The rule, without set theory

Use words on $1,\ldots,m$. There is a move $R_i$ for each adjacent pair $i,i+1$.

* Change every $i$ to $i+1$.
* Change every $i+1$ **after the last original $i$** to $i$. If there is no $i$, change every $i+1$ to $i$.
* Leave everything else alone. All changes use the original word.

For example $R_1(21212)=22221$. Equivalently, put the numbered positions of a word into boxes according to their letters. A move on adjacent boxes $X,Y$ replaces them by

$$
\boxed{\quad R(X,Y)=(U,(X\cup Y)\setminus U),\qquad U=\{y\in Y:y>\max X\}.\quad}
$$

Use $\max\varnothing=-\infty$. The equations $R_i R_{i+1} R_i=R_{i+1} R_i R_{i+1}$ and $R_iR_j=R_jR_i$ for $|i-j|>1$ hold. For the first, on three boxes $X,Y,Z$ with maxima $x,y,z$, both orders leave $Z_{>\max(x,y)}$ in the first box, $Y_{>x}\cup\{t\in Z:x<t\le y\}$ in the second, and everything else in the third. The moves need not be invertible. Here and below the letter $R$ refers to the operation on boxes, distinct from the bit operation in §1.

### Why these boxes are actual embedding data

Use $n$ supercompactness ultrapowers $j_t:V\to N_t$ with critical point $\kappa$, chosen successively with increasing closure as in §§2 and 5. Put $\theta_0=\kappa$ and $\theta_t=j_t(\theta_{t-1})$. Strengthen the choice at stage $t$ so that its closure cardinal and $j_t(\kappa)$ exceed $2^{|\theta_{t-1}|}$. Write $J_A$ for the composition using the stages in $A$ in increasing chronological order, and $\theta_A=J_A(\kappa)$. In this section a subscript that is a set of indices denotes a subcomposition. The $\theta_A$ are distinct by §5.

Use a transitive set $M_\varnothing=V_\rho$ for a regular $\rho>\kappa^+$, and put $M_A=J_A(V_\rho)$. These finite-diagram models are distinct from the class targets of the individual ultrapowers. Write $W_A=J_A(\mathcal P(\kappa))$, the subsets of $\theta_A$ belonging to $M_A$.

For each $A\subseteq B$ define $h_{A,B}:M_A\to M_B$ recursively, with identities for equal indices. For the greatest stage $t$ in $B$ write a prime for deleting $t$. Put

$$
h_{A,B}=
\begin{cases}
j_t(h_{A',B'}) & t\in A,\\
j_t\circ h_{A,B'} & t\notin A .
\end{cases}
$$

In the second line restrict $j_t$ to the necessary set. This is an elementary map between the indicated set structures. The first line uses transport of a set-sized elementary map, and satisfaction for these transitive set structures is absolute. By induction these maps fix $V_\kappa$ pointwise, send $\theta_A,W_A$ to $\theta_B,W_B$, and compose along inclusions. For composition the mixed case is precisely $j_t(h)\circ j_t=j_t\circ h$. The models contain $V_\kappa$ and are closed under sequences of length at most $\kappa$ in the universe. This last assertion starts with regularity of $\rho$ and follows by closure of the outer target and elementarity at each new stage.

Keep the graph
$$
H_{A,B}=h_{A,B}\upharpoonright W_A.
$$

**Availability lemma.** $W_A\subseteq W_B$ and $H_{A,B}\in M_B$.

When $t\in A$, transport the two inductive assertions by $j_t$. When $t\notin A$, let $N$ denote the class target of $j_t$. Then $M_B=j_t(M_{B'})$ contains $(V_{j_t(\kappa)})^N$, and in $N$ it is closed under sequences of length at most $j_t(\kappa)$. Every element of $W_A$, and $W_A$ itself, is in that low rank of $N$ by the chosen closure bound. Each graph value $j_t(h_{A,B'}(X))$ lies in $M_B$. All pairs in the graph therefore belong to $M_B$, and the whole list of pairs belongs to $N$ by its external closure through $2^{|\theta_{t-1}|}$. Its length is below $j_t(\kappa)$ there. The internal sequence closure puts the list and hence the graph in $M_B$. The same rank argument gives $W_A\subseteq W_B$. The identity case at the empty index is immediate.

**Crossing lemma.** If $A\subseteq B\subseteq C$, let $X=B\setminus A$, $Y=C\setminus B$ and $D=A\cup Y_{>\max X}$. Then

$$
\boxed{\qquad h_{B,C}\upharpoonright W_A=H_{A,D},\qquad h_{B,C}(H_{A,B})=H_{D,C}.\qquad}
$$

The second expression is an application to the **whole graph**, licensed by the availability lemma. Induct on the largest stage $t$ in $C$.

1. If $t\in A$, copy both equations at the previous stage by $j_t$.
2. If $t\in C\setminus B$, apply $j_t$ to the values in the first equation and to the entire resulting graph in the second equation. Here $D=D'\cup\{t\}$.
3. If $t\in B\setminus A$, then $D=A$. The map $h_{B,C}=j_t(h_{B',C'})$ fixes the entire low rank $(V_{j_t(\kappa)})^N$ pointwise. In particular it fixes $W_A$ and its members. Acting on the graph thus just acts on its values, giving $h_{B,C}\circ h_{A,B}$ on $W_A$, which is $H_{A,C}$.

This proves the finite rule. A word of length $n$ on $m$ letters is a chain $\varnothing=A_0\subseteq\cdots\subseteq A_m=[n]$, by putting stage $t$ into box $w_t$. The adjacent graphs have endpoints $A,B,C$. Restrict the next map to the earlier domain and let it copy the previous graph. The new middle index is $D$. The two new boxes are exactly $R(X,Y)$. The domains $W_A$ determine their indices, since $\theta_A$ is their greatest ordinal member and these ordinals are distinct. The last endpoint is fixed. The rule may now be iterated without any freshness condition on the crossing.

For example the stages 1 and 2 initially in separate boxes give $12\to21\to22$. The second crossing produces an identity followed by the composite. This calculation concerns the graphs themselves. The action on the choices of full versus pointwise images in §1 is a separate calculation.

### A finite table in which one restricted map actually evaluates another

There is a useful strengthening. In the preceding proof $h_{B,C}$ is a larger map that knows how to copy $H_{A,B}$. We can arrange for the **restricted map itself** to perform the evaluation. This gives a finite partial algebra for each $n$.

Take
$$
L_A=J_A(V_\kappa)=(V_{\theta_A})^{M_A},\qquad
g_{A,B}=h_{A,B}\upharpoonright L_A:L_A\to L_B.
$$
At each fresh stage $t$ also choose closure and $j_t(\kappa)$ greater than all the external sizes $|L_E|$ for $E\subseteq [t-1]$. There are only finitely many such requirements, all known before taking the ultrapower. Each $L_A$ is transitive, has ordinal height $\theta_A$, and is a model of ZFC since it is an image of $V_\kappa$ as a set structure. The restricted maps are elementary between these set structures.

The key fact is
$$
A\subsetneq B\quad\Longrightarrow\quad L_A\in L_B,\qquad g_{A,B}\in L_B.
$$

Here is the rank check. If the largest stage $t$ in $B$ belongs to $A$, transport the induction hypothesis. Otherwise, $L_A$ and its members belong to $(V_{j_t(\kappa)})^{N_t}$ by transitivity, the size bound and closure. In detail, code the membership relation on the transitive closure of $\{L_A\}$ by ordinals below the closure bound and collapse it in $N_t$. The rank is $\theta_A<j_t(\kappa)$. This puts $L_A$ in $L_B$. Each value $j_t(h_{A,B'}(x))$ lies in $L_B$. As in the availability lemma the list of all graph pairs, indexed by an ordinal below $j_t(\kappa)$, belongs to $M_B$. Inside $M_B$, the ordinal $\theta_B$ is regular and inaccessible, by transfer from $V_\rho$. Each pair has rank less than $\theta_B$, and the list has length below $j_t(\kappa)\le\theta_B$. Hence the graph has rank below $\theta_B$ there. This proves the fact.

Regard the maps as arrows with their specified sources and targets. On any consecutive pair of nonidentity arrows $f:L_A\to L_B$ and $g:L_B\to L_C$, perform the following operation.
$$
\boxed{\qquad (f,g)\longmapsto\big(g\upharpoonright\operatorname{dom} f,\ \ g(f)\big).\qquad}
$$
Here $g(f)$ means ordinary evaluation on the set of pairs constituting the graph of $f$. Its domain is $g(L_A)$, the target of the new first arrow. Its specified target is $L_C$. If either arrow is an identity, move the other arrow across it, placing the identity at the appropriate new endpoint. This convention is needed since the graph of the identity of $L_B$ does not belong to $L_B$.

The crossing lemma gives the same indices for these restricted maps, with the stated identity conventions. Indeed the same induction copies the two equations when the greatest stage is common, adds it to the new middle index when it is last in the second arrow, and fixes $L_A$ pointwise when it is last in the first arrow. In the last case evaluation gives the composite. Formally the induction can be run first with the larger map $h_{B,C}$ acting on the graph, including identity graphs in $M_B$. On a proper first edge, the rank check identifies this evaluation with $g_{B,C}(g_{A,B})$. Thus both outputs are again in the table, and the rule on indices is
$$
(A,B),(B,C)\ \longmapsto\ (A,D),(D,C),\qquad
D=A\cup\{y\in C\setminus B:y>\max(B\setminus A)\}.
$$
We have $2^n$ objects and $3^n$ typed arrows, with ordinary composition along inclusions and the crossing operation on adjacent arrows. Different targets must be recorded even if two functions agree pointwise. For example, every arrow out of $V_\kappa$ fixes its elements. The equality of the composite before and after a crossing is just $g(f)(g(x))=g(f(x))$ where the evaluation is defined. Reading an $m$-arrow path from the empty index to $[n]$ gives precisely the word rule.

**Why this particular graph contains supercompactness information.** Already with two stages put $\theta=j_1(\kappa)$. For the arrow from $\{1\}$ to $\{1,2\}$ the graph is $j_2\upharpoonright L_{\{1\}}$. Its availability in $L_{\{1,2\}}\subseteq N_2$ gives $j_2''\theta\in N_2$ simply by taking its values on ordinals. In particular if $\lambda\le\theta<j_2(\kappa)$, the same argument gives $j_2''\lambda\in N_2$. This yields a normal fine measure on $\mathcal P_\kappa(\lambda)$ for every cardinal $\lambda\ge\kappa$ in that range. Thus the existence of these two-stage realizations at unbounded widths with the given critical point and height bound implies supercompactness. Conversely a supercompact supplies them. The unrestricted width and the internal graph are doing the work in this equivalence. The finite table of indices alone forgets them.

## 8. Finite questions about the word operation

### A full twist forgets everything except the last letter

Write programs in execution order. Put $\Delta_m=(1)(2,1)(3,2,1)\cdots(m-1,\ldots,1)$, where $i$ denotes $R_i$. Then for each nonempty word $w$,

$$
(\Delta_m w)_t=m+1-\min_{s\ge t}w_s,\qquad (\Delta_m^2w)_t=w_n.
$$

Indeed, first reverse the first $m-1$ boxes by the smaller half twist. The final sweep sends each of their old entries one box to the right. An entry of box $m$ moves left until it encounters a larger position number, stopping just to its right. The rightmost box with such a number is determined by the smallest earlier-box letter in the suffix, by induction. This gives the formula, and applying it twice gives the constant word. The image after a half twist consists of all weakly decreasing words of length $n$, hence has size $\binom{m+n-1}n$.

### How long a word can two different programs need?

Let $d(m)$ be the least length up to which testing every input distinguishes all inequivalent programs on $m$ letters. The word length is unbounded in the definition of equivalence. Then

$$
\boxed{\quad m\le d(m)\le m+1\qquad(m\ge2).\quad}
$$

**Upper bound.** An output position sees only its suffix. Keep that position and just the last occurrence of every distinct letter strictly later. This suffices for any program. After a move the last occurrence of $i+1$ is the old last $i$, if one existed. If there was no $i$, the output contains no $i+1$. The new last $i$ is the old last $i+1$ if it existed and was later than every $i$, and otherwise $i$ is absent. All other last occurrences are unchanged. Thus the compressed list of last occurrences updates exactly. It determines the next action on the distinguished position. Induction gives the bound.

**Lower bound.** Write $T_i=R_i^2$. This turns every occurrence of the pair into whichever of its letters occurs last. Start on two letters with the empty program and $T_1$. They differ on $12$ but agree whenever either letter is missing. Maintain these additional invariants whenever two outputs differ. They agree outside the top two letters $a=m-1,b=m$, their positions occupied by that pair coincide, and the last letter of that pair is the same.

To add $c=m+1$, append $T_b$ followed by $R_a^3$ to both programs. The old programs ignore $c$. Removing the $c$'s from the input recovers their former action.

* Without $c$ the final $R_a^3$ merges the pair and then interchanges its names, erasing the difference. If any older letter is missing, there was no difference to begin with.
* If the last of $a,b,c$ is $b$, both outputs merge to the same answer on these positions. If it is $a$, the last $a$ survives $T_b$ and then becomes $b$. All other affected positions become $b$ or $c$. If it is $c$, all old $b$'s become $c$, and all $a$'s become $b$. The invariants therefore persist for $b,c$.
* On the increasing input $12\cdots m c$, the last case simply renames the two different prior answers, so they remain different.

This produces programs of length at most $2+5(m-2)$ agreeing on every input missing even one letter of the alphabet.

**Small tables.** Each entry counts distinct transformations on all words up to the indicated length. The last column counts the entire monoid of programs acting on arbitrary finite words.

| Alphabet | 1 | 2 | 3 | 4 | 5 | All |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 4 | 4 | 4 | 4 | 4 |
| 3 | 6 | 47 | 66 | 66 | 66 | 66 |
| 4 | 24 | 1,421 | 5,277 | 6,256 | 6,256 | 6,256 |

**Unresolved question.** Is $d(m)=m$ always? For $m=2,3,4$, even testing just the words without repeated letters suffices. The extra position in the upper bound occurs when the distinguished letter also appears later, and the suffix contains all $m$ letters. There is no claim of high proof-theoretic strength for this question. Its attraction is that it asks how much of a reusable copying operation can be detected in a finite table.


## 9. The period problem has an exact answer

This is the strongest test here of the analogy with Laver tables. Hold the number $m$ of boxes fixed and increase the word length $n$, hence the number of supercompactness embeddings in the diagram. Deleting initial positions is a surjective map to a smaller table commuting with every move, since the rule looks only to the right. We can ask whether periods grow up this sequence of tables.

Let $P$ be any program. On **one-letter words** it acts by a permutation $\pi$, since $R_i$ just interchanges $i$ and $i+1$. Put $q=\operatorname{ord}(\pi)$.

**Period theorem.** On every table with $n\ge1$ the sequence of transformations $P^0,P^1,P^2,\ldots$ has least eventual period exactly $q$. In particular

$$
\boxed{P^{2q}=P^q.}
$$

Thus every program fixing each letter in isolation is idempotent. The period here is for the whole transformation. An individual orbit can have a smaller period. For example, cycles of lengths two and three give order six on the table of single letters even though no single letter has period six.

**Preperiod theorem.** For every $n\ge2$, the first $d\ge0$ such that $P^{d+q}=P^d$ is the same. It can be computed just by tracing the crossings of pairs of wires. Run copies of the program, counting the initial copy as number one. For every pair that ever crosses, record the copy in which it crosses for the second time. Then $d$ is the largest recorded number, or zero if there is no crossing. In particular $d\le q$.

### Proof of both theorems

Label the boxes by their starting names and let those names swap places at every crossing, whether or not the boxes are occupied. Call such a traveling name a wire. At a crossing of a left wire $A$ with a right wire $B$, the rule in these moving coordinates is especially simple.

> Transfer from $B$ to $A$ all positions preceding the last position on $A$.

An empty wire stays empty. A nonempty wire retains its last position until it becomes empty. When two occupied wires cross, either $B$ becomes empty, or their last positions satisfy $\max A<\max B$. At the next crossing of that pair the roles are reversed. They cannot both survive. In particular once they have crossed twice, every later crossing of that pair acts trivially in moving coordinates.

After $q$ copies the wires are back in their initial positions. Every pair that met has met an even number of times. Future copies repeat exactly these wire crossings. Consequently, starting at the end of copy $d$, no further transfer occurs, and another $q$ copies change nothing. Constant words of length $n$ carry the permutation $\pi$, so every eventual period is divisible by $q$. This proves the period statement and the upper bound on $d$.

For sharpness, use a pair whose second crossing occurs in copy $d$. Initially let only these two wires be occupied, with every position on the initially left wire preceding every position on the initially right wire. The first crossing keeps both alive. The second empties one. Hence the outputs after $d-1$ and $d-1+q$ copies differ even on this input. This works starting at length two. On length one the preperiod is zero.

### The longest possible preperiod

For $m\ge2$ it is exactly

$$
D_m=\max\big(\{m\}\cup\{\operatorname{lcm}(a,b):a,b\ge1,\ a+b\le m\}\big).
$$

Indeed, if the wires are in the same permutation cycle of length $a$, their joint positions repeat after $a$ copies. For different cycles they repeat after the least common multiple of the lengths. Each pair meeting at all must meet at least twice in its first such return.

For equality the sweep $R_1 R_2\cdots R_{m-1}$, in execution order, takes the initial leftmost wire to the far right. The last two initial wires meet in copies $m-1$ and $m$.

For two cycles use the ordered slots

$$
X_1,\ldots,X_{a-1},Y_b,X_a,Y_1,\ldots,Y_{b-1}.
$$

Move each $X$ to the next $X$ slot cyclically, and similarly for $Y$. Use a shortest sequence of adjacent swaps, so two wires cross exactly once when their relative order changes and otherwise never. This can be done by placing the required wires left to right, one at a time. Leave any extra slots untouched.

Put $h=\operatorname{lcm}(a,b)>1$. Follow the two wires that start in the successor slots of $X_a$ and $Y_b$ in their respective cycles. They are in the opposite order at a copy boundary exactly when they occupy $X_a,Y_b$ simultaneously. The first such boundary is after $h-1$ copies. They cross in copies $h-1$ and $h$, as required.

| $m$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $D_m$ | 2 | 3 | 4 | 6 | 6 | 12 | 15 | 20 | 21 |

The distinction between §§8 and 9 matters. Distinguishing two arbitrary programs can require long words. Determining the period and preperiod of a single program never requires words longer than two.

## 10. Assessment for the research agenda

The natural operation here is taking a restriction and copying a whole graph. Its finite action on a chain is exact. The large-cardinal work was making the graph available at the next step. The obstruction to using its periods for a strong arithmetic principle is now explicit. Once a wire loses its last position, it is gone permanently. The surviving wires have no further interaction after their second crossings. All the period growth comes from permuting names, and the finite proofs use elementary arithmetic.

I would retain the actual operation on graphs and change what is observed. At present an edge is specified by its endpoints. A more promising test would use **two genuinely different maps between the same endpoints**. Can an internal copy distinguish them after all the endpoint data have stabilized? A concrete place to look is a pair of normal fine measures with a common projection. One would need to compare their factor maps in a common target and test where the transported pointwise images first disagree. The first requirement would be a finite observable closed under copying those maps. The construction here does not yet supply it.

I have no implication to a consistency or soundness statement, or lower bound separating the finite principles from ordinary arithmetic. The converse in §7 needs graph realizations at unbounded widths. Arbitrarily many stages as a finite indexing scheme carry no such requirement. These distinctions are important for deciding where to spend further effort.

### Checks and precedents

The companion Python program enumerates the word actions through four letters, compares every action’s powers with the period and preperiod formulas, and checks the extremal constructions through fifteen letters. It tests the twist and distinguishing examples on the compressed probes through six letters. It also checks the bit braid identity, the dependency formula for every permutation through eight strands, all one-step alternative reduced paths through six, and the finite table, range and length formulas at nine parameter choices. It computes the generated transformations by breadth-first search independently of their counting recurrence. These computations check the finite claims only. The arguments about infinite embeddings require mathematical review.

* [Hayut, *Strongly Compact Cardinals*, slides on supercompactness](https://www.logic.univie.ac.at/2020/Yair_Hayut_research_seminar_2020_03_05.pdf) for the distinction between a cover and the precise pointwise image.
* [Laver, *On the Algebra of Elementary Embeddings of a Rank into Itself*](https://arxiv.org/abs/math/9204204) and [Dougherty, *Critical Points in an Algebra of Elementary Embeddings*](https://arxiv.org/abs/math/9205202) for the motivating algebra and critical-point calculations.
* [Dehornoy et al., *Ordering Braids*, chapter on self-distributivity](https://dehornoy.lmno.cnrs.fr/Books/Ordering/Dhr.pdf) for the standard passage from a self-distributive operation to a positive braid action. The two-bit operation above is just this construction for meet, in the indicated orientation.
* [Dougherty and Jech, *Finite Left-Distributive Algebras and Embedding Algebras*](https://arxiv.org/abs/math/9209202), [Van Name, *Generalizations of Laver Tables*](https://arxiv.org/abs/1812.02761) and [Goldberg, *On Products of Ultrafilters*, §1](https://math.berkeley.edu/~goldberg/Papers/OnProductsOfUltrafilters.pdf) are related comparisons. I did not find the exact graph crossing calculation or the insertion quotient stated in the material checked. Priority and independent proof review remain open.
