> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/arithmetic-shifts.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Multiplying arrows without going backward

26 December 2026 · Supercompact project · Proof draft

I get a single binary operation with a finite path principle of the strength of $1$-consistency of Peano arithmetic, using Friedman's calibration of elementary adjacent Ramsey. The statement has no input coloring, test, score, or list of functions. Its only input is the depth $n$.

There is a limitation for the large-cardinal program. ZFC proves the principle, and a uniform upper bound applies to this kind of shift for **every** fixed finite list of primitive recursive operations on the natural numbers. Even making several shifts satisfy the insertion equations on overlapping generated sets still admits a Ramsey proof in ZFC. The argument does not capture the closure of a supercompact embedding's target.

## 1. The principle

Take $\mathbb N=\{0,1,\ldots\}$ with $u\bmod 0=u$. Define

$$
x\star y=
\begin{cases}
2^x+y& y\le x,\\
y\bmod x& x<y.
\end{cases}
$$

Multiply arrows coordinatewise,

$$
 (a\to b)\star(c\to d)=(a\star c\to b\star d).
$$

**Path.** For every $n\ge1$ there is a strictly increasing chain $a_0<\cdots<a_n$ whose $n$ arrows $a_i\to a_{i+1}$ generate no backward arrow in $n$ rounds of multiplication.

Each round retains all earlier arrows and adds the products of all ordered pairs of available arrows, including self-products. An arrow $u\to v$ is backward exactly when $u>v$. Loops are allowed in the products. This is a single $\Pi^0_2$ statement. The finite chain is the only witness and checking it is primitive recursive.

For example, $1\to2\to3$ fails in two rounds. For $p=(1\to2)$ and $q=(2\to3)$ the first round gives $p\star p=(3\to6)$. Then $q\star(p\star p)=(1\to0)$. The chain $2\to4\to8$ works for two rounds, with 24 distinct arrows including the generators.

**Why Path has the claimed strength.** The arrows after $n$ rounds are exactly

$$
 t(a_0,\ldots,a_{n-1})\longrightarrow t(a_1,\ldots,a_n)
$$

for all product terms $t$ of depth at most $n$. This follows immediately by induction. Thus for the upper bound in §3 one can just list their left-hand functions as the coordinates of $F$. For the lower bound use §4 to express any given elementary vector function on increasing inputs by product terms. Choose $n$ at least their maximum depth and the arity, and use the first consecutive arrows for the arguments. The absence of a backward arrow gives precisely the comparison in §5. This proves the calibration for Path directly. Sections 3 and 5 give more detail by proving the same result with a map.

The same proof works if one replaces $\star$ by the three familiar operations $x+y$, $x\bmod y$ and $2^x$, used separately on arrows coordinatewise. In that formulation $x\bmod x$ supplies zero and the only external ingredient for the lower bound is the cited basis theorem. The single product saves two operation symbols at the cost of a case split.

### The corresponding moving-point form

**Shift.** For every $n\ge1$ there are $m$, a strictly increasing list $j(0),\ldots,j(m)$ of natural numbers and an $a\le m$ with $j(a)>a$ such that, starting with $A_0=\{a\}$ and taking $n$ rounds of

$$
 A_{i+1}=A_i\cup j[A_i]\cup\{x\star y:x,y\in A_i\},
$$

we have $A_n\subseteq\{0,\ldots,m\}$ and

$$
 j(x\star y)=j(x)\star j(y)\qquad(x,y\in A_{n-1}).
$$

Every displayed evaluation must be defined. The list may have entries above $m$. The map acts on the whole initial segment, while the product equation is tested only on what the moving point generates. All the sets are nested, so the last test includes every earlier one. There is no requirement to include zero in the starting set.

This is a single $\Pi^0_2$ sentence. A witness can give the list and the successive finite sets, with computations included if desired. Verification is primitive recursive. A strictly increasing list of naturals satisfies $j(x)\ge x$, and $j(y)-j(x)\ge y-x$ for $x\le y$. In particular $a,j(a),\ldots,j^n(a)$ is strictly increasing.

**Example for Shift.** The two formulations are equivalent as universal principles. They need not have the same witnesses at a given depth. At $n=2$ take $a=1$, $m=11$ and

$$
 (j(0),\ldots,j(11))=(0,2,4,6,7,18,20,21,22,66,68,70).
$$

Then $A_1=\{1,2,3\}$ and $A_2=\{0,1,2,3,4,5,6,9,10,11\}$. One of the nine equations is $j(3\star 2)=j(10)=68=6\star4$. The orbit $1,2,3$ fails. It forces $j(3)=j(1\star1)=2\star2=6$. The equal values $1\star2=1\star3=0$ would then have different images, $2\star3=1$ and $2\star6=0$.

## 2. Growth forced by the products

There is a uniform formula for zero from any one input. Put

$$
 s=x\star x,\quad p=s\star x,\quad q=s\star s,\quad t=p\star q.
$$

Then $s=2^x+x$, $p=2^s+x$ and $q=p+2^x$. Since $0<2^x<p$, we have $t=q\bmod p=2^x$. Now

$$
 t\star(t\star t)=(2^t+t)\bmod t=0,
$$

since $t$ is a power of two and $x\le t$. This expression has depth five. It follows that $j(0)=0$ in every witness of depth at least five, by commuting $j$ through this expression on $a$.

Let $T_0=0$ and $T_{i+1}=2^{T_i}$. Once zero has been generated, $x\star0=2^x$. Thus $T_i$ is generated and fixed by round $5+i$. An increasing list fixing $T_i$ fixes the entire interval $[0,T_i]$. In particular

$$
                         a>T_{n-5}\qquad(n\ge5).
$$

**Path has its own tower bound.** The same depth-five term generates the loop at zero from any arrow. Therefore the loops at $T_i$ occur by round $5+i$. Suppose $a\to b$ is any original arrow and $a\le T=T_i$ with $i\ge1$. If $b>T$, multiplying on the left by the loop at $T$ produces a backward arrow, since $2^T+a>b\bmod T$. Otherwise $a<b\le T$. Put $U=2^T>T$ and generate its loop. Left multiplication by this loop gives $2^U+a\to 2^U+b$. Multiply that on the right by the loop at $2^U+U$, available by squaring the loop at $U$. The result is $U-a\to U-b$, which is backward. Hence $a_0>T_{n-8}$ for $n\ge9$.

This elementary observation only gives a tower bound. The stronger proof-theoretic result below uses the ability to express a much wider class of functions.

**Control.** Replace $2^x+y$ by $2x+y$, keeping the same branch condition and the same remainder. The new operation commutes with doubling on all inputs. Take $a=1$, run the finite construction with $j(x)=2x$ and restrict the map to $[0,\max A_n]$. This solves every depth by a primitive recursive construction. For Path the chain $1,2,4,\ldots,2^n$ works because every generated arrow still has the form $x\to 2x$. The order and the orbit requirements alone are therefore compatible with very easy witnesses.

## 3. The upper bound and its generality

Write $D/\mathcal C$ for the following statement, with positive $k,r$ allowed to vary. For every coded $f:\mathbb N^k\to\mathbb N^r$ in the indicated class, there are

$$
 b_0<\cdots<b_k,\qquad
 f(b_0,\ldots,b_{k-1})\le_{\rm cw} f(b_1,\ldots,b_k),
$$

where $\le_{\rm cw}$ is coordinatewise comparison. Write $D/\mathrm{elem}$ for elementary recursive functions and $D/\mathrm{primrec}$ for primitive recursive ones.

**Lemma.** $D/\mathrm{elem}$ implies Shift. The corresponding proof for any fixed finite list of primitive recursive operations of finite arity uses only $D/\mathrm{primrec}$.

**Proof.** Use $k=n+1$ variables. List all pure product terms of depth at most $n$ in these variables, including the variables themselves. Temporarily include a constant zero for the interpolation argument. Evaluate the terms at $b=(b_0,\ldots,b_n)$. For every ordered pair $s,t$ put three coordinates into a single function $F$,

$$
 [s(b)<t(b)],\quad 1-[s(b)<t(b)],\quad \max(t(b)-s(b),0).
$$

Each fixed term is elementary for $\star$. The finite vector function is therefore elementary, and its code is obtained effectively from $n$. For primitive recursive basic operations the vector function is primitive recursive.

Apply $D$ to $F$ to get adjacent windows $b,b'$ of length $n+1$ from one increasing sequence of length $n+2$. The first two coordinates preserve each comparison exactly, including ties by considering both orientations. The third prevents any positive gap from shrinking. Thus

$$
                   t(b)\longmapsto t(b')
$$

is well-defined and strictly increasing on the finite set of term values. It sends zero to zero. Its displacement, image minus input, is nonnegative and nondecreasing. Between consecutive marked values extend the displacement constantly from the left. This gives a strictly increasing $j$ on the whole interval up to the largest source value.

Take $a=b_0$. Each element of $A_i$ is a term of depth at most $i$ on $b_0,\ldots,b_i$. Indeed, applying $j$ shifts its argument indices by one, and forming a product adds at most one level of depth. This proves containment through round $n$ and the product equations at every required pair. The argument works verbatim with several operations. $\square$

There is a direct ZFC proof of the adjacent comparison used here, even for arbitrary $F$. Color each increasing $(k+1)$-tuple by the signs of the differences of the two window values in each coordinate. On an infinite Ramsey-homogeneous set, a decreasing coordinate would give an infinite strictly descending sequence of naturals by sliding the window. This also proves Shift from a supercompact, with all large-cardinal assumptions dispensable.

### What a supercompact embedding does in this proof

Here is a second construction to isolate exactly how little of the embedding survives. Let $J:V\to M$ be a supercompactness embedding arising from a measure, with critical point $\kappa$. Write $\kappa_i=J^i(\kappa)$. These labels form a strictly increasing sequence. The action on finite strings of labels moves the first window to the second. One cannot simply use the ordinals as natural-number witnesses, nor does $J$ move an ordinary natural number.

Fix a nonprincipal ultrafilter $U$ on $\mathbb N$. On formal variables $X_{\alpha_0},\ldots,X_{\alpha_{k-1}}$ with increasing ordinal labels, say a relation holds if it holds for $U$-many values of the first variable, then $U$-many of the second, and so on, with the last quantifier innermost. Ignoring an unused variable makes no difference. Evaluate functions pointwise and identify values equal in this sense. The map $J$ fixes $U$ and each finite-arity function on naturals, so on these expressions it just replaces all labels by their images. In particular $X_{\kappa_i}$ goes to $X_{\kappa_{i+1}}$.

For any $f:\mathbb N^k\to\mathbb N$ its value on the first $k$ variables is at most its value on the next $k$ variables in this interpretation. Prove this by induction on $k$, starting with constants. For each fixed prefix, the function of the last variable either is $U$-almost everywhere constant or exceeds each fixed bound on a $U$-large set. This dichotomy follows by partitioning a bounded range into its finitely many fibers. If the constant case holds for almost all prefixes, replace the function in both windows by the shorter function of the prefix giving that constant, with a default elsewhere. Use induction. Otherwise the second window's final variable beats the already determined first-window value on a large set. This proves the inequality.

Apply the observation to all the finitely many product terms for Path. The formal variables are strictly increasing in this interpretation because $U$ contains the cofinite sets. A finite intersection of the resulting large sets is large, hence contains a tuple of actual natural numbers. This tuple is the required witness.

The only surviving feature of the supercompact embedding here is its shift on the index labels. Relabeling $0,1,\ldots$ by $1,2,\ldots$ works just as well. The ultrafilter here is an ordinary nonprincipal one on the naturals, independent of the supercompact measure. This loss of information is why the construction does not distinguish supercompactness.

## 4. Recovering elementary arithmetic inside a single product

The converse uses a substitution-basis theorem of Prunescu, Sauras-Altuzarra and Shunia. Every elementary recursive function can be expressed by a finite term built from constants, projections, addition, remainder and $x\mapsto2^x$. Their paper also has different one-binary-operation bases. The following calculation is specific to $\star$ and needs only correctness on increasing inputs. The last input can supply a common upper bound.

We already have zero and $2^x$, hence $1=0\star0$. Suppose $x,y$ are represented values with a represented common upper bound $z$. Put

$$
 m=2^{2^z},\qquad M=2^m,\qquad K=2^M,\qquad B=2^K.
$$

Then $m\ge\max(x,y)$, $M>x+y$, $K\ge M+\max(x,y)$ and $B>3M+x+2y$. Compute

$$
\begin{aligned}
 P &= K\star(m\star x)=B+M+x,\\
 Q &= K\star(m\star y)=B+M+y,\\
 R &= Q\star((M\star1)\star0)=(2B)\bmod Q=B-M-y,\\
 R\star P &= P\bmod R=2M+x+y,\\
 M\star(R\star P)&=(2M+x+y)\bmod M=x+y.
\end{aligned}
$$

For the penultimate line one needs $P<2R$, equivalently $B>3M+x+2y$. This follows from the tower choices above. Thus both remainders in the middle really subtract the divisor exactly once. The last line works even for $x=y=0$.

For a correct remainder at every input define

$$
 h(u,v)=v\star(u+v+v),\qquad
 \operatorname{rem}(x,y)=h(h(x,y),x+1).
$$

For $v>0$ the inner specification gives $u\bmod v$. For $v=0$ it returns $u$ unless $u=0$, where it returns one. Reduction modulo $x+1$ corrects exactly this exception and leaves all correct outputs unchanged.

For clarity about uniformity, compile expressions in order, keeping a term bounding all the available inputs and completed outputs. Start from the last variable on increasing tuples, raised to $2^z$ if necessary to bound one. After an addition one can use $B$ above as the new bound. After exponentiation one can exponentiate the previous bound. The remainder formula uses the already compiled additions, and its raw output is bounded by the first input or one. This also supplies every numeral by repeated addition. No maximum operation is needed in any resulting product term.

## 5. The reversal

**Lemma.** Shift implies $D/\mathrm{elem}$.

**Proof.** For a coded elementary $f:\mathbb N^k\to\mathbb N^r$ take the $r$ pure product terms from §4 that compute its coordinates on increasing inputs. Let $d$ bound their depths. Take a Shift witness for $n=k+d$ and put $a_i=j^i(a)$. For any term $t$ of depth $e\le d$ the value $t(a_0,\ldots,a_{k-1})$ belongs to $A_{k-1+e}$. Induction on the product tree gives

$$
 j(t(a_0,\ldots,a_{k-1}))=t(a_1,\ldots,a_k).
$$

The shifted tuple is increasing too, so the same terms still compute $f$. Since $j(u)\ge u$ throughout its domain, we get the desired coordinatewise comparison. $\square$

**Calibration.** With the usual program codes, the two reductions give, over PA,

$$
   \mathsf{Path}\quad\longleftrightarrow\quad\mathsf{Shift}\quad\longleftrightarrow\quad D/\mathrm{elem}
   \quad\longleftrightarrow\quad 1\text{-}\mathrm{Con}(\mathsf{PA}).
$$

I use Theorem 1.1 of Friedman's *Polynomial Incompleteness* for the last equivalence and for the corresponding calibration of $D/\mathrm{primrec}$. Here $1$-consistency means that every existential arithmetic sentence with a bounded matrix proved by PA is true. Thus each of Path and Shift implies ordinary consistency of PA and is unprovable in PA if PA is consistent. The general lemma puts every fixed primitive recursive algebra in §3 at or below this same upper bound for this form of the question.

The reductions concern single sentences with **variable program codes**. For the upper bound it is the code of the finite vector function that is constructed uniformly. There is no elementary universal evaluator for elementary terms of arbitrary depth. For the other direction, the appendix supplies additional detail on uniformity so that the argument need not assume that an extensional characterization of a class is automatically a theorem about codes. This is a mathematical proof draft, with no proof-assistant formalization. I make no claim about the weakest base for these reductions.

### Recovering a map from the arrows themselves

There is also a direct, local reason that Path implies Shift, with a fixed additive loss of depth. Given a desired Shift depth $n$, consider product terms $s,t$ of depth at most $n$ on the first $n+1$ chain entries. By §4, fixed product expressions with a third input $z\ge s,t$ compute

$$
       \max(t-s,0),\qquad [s<t],\qquad 1-[s<t].
$$

For example use truncated subtraction as in Appendix A and $1\mathbin{\dot-}(1\mathbin{\dot-}x)$ to test positivity. The calculations in §4 use only the supplied bound, so $s,t$ themselves need not be sorted. Start with the last of the $n+1$ entries and iterate $u\mapsto u\star u$ exactly $n$ times to obtain such a bound on each side of the arrows. Indeed if $x,y\le u$ then $x\star y\le u\star u$, including the case $x=0$. To include the constant zero of §3 use its depth-five expression and allow five extra rounds.

Consequently a Path witness of length and depth $n+C$, for some fixed $C$, provides the entire list of comparisons and gaps in §3 on the first $n+2$ entries. Its products therefore determine an increasing map on the term values and hence an interpolation to the initial segment. Conversely a Shift witness of depth $2n$ supplies a Path witness of depth $n$ by taking its first $n$ orbit arrows. This equivalence of the universal statements does not require Friedman's theorem.

## 6. What survives of the copying equations

Here is a version allowing many simultaneous copies with common inputs. The upper bound in this section is ZFC. I do not claim the exact calibration of §5 for this strengthening.

Take $N\ge2$, depth $d$, and a finite list of fixed operations on $\mathbb N$. There are $b_0<\cdots<b_N$ and strictly increasing maps $s_i$ on one initial segment for $0\le i\le N$. For every term $t$ of depth at most $d$ the maps satisfy

$$
 s_i(t(b_0,\ldots,b_{N-1}))
 =t(b_0,\ldots,\widehat{b_i},\ldots,b_N).
$$

The hat omits one entry. Thus $s_N$ can be the identity, and $s_0$ shifts all the inputs. On terms in the first $N-1$ inputs of depth at most $d$ both sides are defined and

$$
                 s_i\circ s_j=s_{j+1}\circ s_i
                 \qquad(0\le i\le j<N).
$$

Indeed the substitutions omit the same two slots, $i$ and $j+1$. The intermediate values are terms in the first $N$ inputs. Taking $N=n+1,d=n$ supplies a witness of §1 via $s_0$.

**Proof.** Use the vector of comparisons and gaps of §3 on $N$ inputs. For each $(N+1)$-tuple color by all coordinate signs comparing its first $N$ entries with each of its $N$-entry deletions. Pass to an infinite Ramsey-homogeneous set. For deletion $i<N$, keep its first $i$ entries fixed and slide the remaining window one place at a time along the infinite tail. A negative change in any coordinate would persist forever, which is impossible. Thus every deletion has the required inequalities. Interpolate separately on the same source values as in §3. $\square$

**An important obstruction.** The marked moving point $a$ cannot be required to be the *first* moved integer at all sufficiently large depths. The predecessor $x\mapsto\max(x-1,0)$ is elementary, so one fixed product term represents it. For depth at least five and at least the depth of that term we have $a>0$ and $j(a-1)=j(a)-1>a-1$. In fact for any fixed $k$, the same argument with finitely many predecessors forces the first moved integer to lie more than $k$ steps below $a$ once the depth is sufficiently large.

The substitution argument explains the limitation. A product calculation has a predetermined value on each tuple of generators. All transport questions then reduce to comparisons between evaluations of this same finite list of terms. The maps above do not themselves occur as elements of the algebra being copied. In the original moving-point problem the central equation was $x[y[t]]=x[y][x[t]]$, where $x[y]$ is a new map that can also be applied elsewhere. Composition on the common term values does not enforce this requirement about the image of a map. A promising further test is to require evaluations of such an image on points outside the range of its copier and make those evaluations constrain the next copy. This note proves no large-cardinal lower bound for that proposal.

## Appendix. Why the term translation can be carried out uniformly

This appendix gives a way of justifying the coding step in §5 using elementary finite arithmetic. It can be skipped if one uses the effective form of the substitution-basis theorem. The computational construction below is only a proof about which functions are products. No machine, code, or auxiliary relation occurs in Shift.

### A. Arithmetic available for writing terms

Work temporarily with addition, remainder, $2^x$, and constants. Truncated difference, multiplication and integer division are available by Theorems 1 and 4 of Prunescu, Sauras-Altuzarra and Shunia. Concretely, for $C=2^{x+y}$,

$$
 x\mathbin{\dot-}y=((C+x)\bmod(C+y))\bmod(C+x),
 \qquad x^2=2^{2x}\bmod(2^x+x).
$$

Compute $2xy$ by subtracting the two individual squares from $(x+y)^2$. Then
$\lfloor x/y\rfloor=2(x+1)(x\mathbin{\dot-}(x\bmod y))\bmod(2(x+1)y\mathbin{\dot-}1)$
for $y>0$, since the dividend is $\lfloor x/y\rfloor$ times one more than the divisor and the quotient is below that divisor. Halving $2xy$ gives multiplication. For $L=(x+2)(y+2)$ one has $x^y=2^{Ly}\bmod(2^L-x)$, with $0^0=1$. Thus ordinary variable powers are available too.

The following details give an explicit route to the population count $\operatorname{wt}(a)$ of a binary integer. Write $[z^i]P$ for a coefficient. If the coefficients are nonnegative and smaller than $B$, the coefficient is $\lfloor P(B)/B^i\rfloor\bmod B$.

* For positive $a,b$, the coefficient of $z^{ab}$ in $(\sum_{i=0}^b z^{ai})(\sum_{j=0}^a z^{bj})$ is $1+\gcd(a,b)$ by the integer solutions of $ai+bj=ab$. Evaluate the two geometric sums by division, using $B=2^{a+b+1}$.
* For $q>0$, let $G=\gcd(q,2^q)=2^s$, $r=q+1$, $L=(r+1)^2+1$. Then $G^L\bmod(2^L-2^r-1)=(1+2^r)^s$, since $s\le q$ makes this value smaller than the modulus. Its digit at position one in base $2^r$ is $s$, the exponent of two in $q$.
* Obtain $q=\binom{2a}{a}$ as a digit of $(1+2^{2a+1})^{2a}$. Its exponent of two is $\operatorname{wt}(a)$, by summing the floors in the exponent of two of a factorial, $v_2(a!)=a-\operatorname{wt}(a)$.

### B. Counting bounded solutions by one term

Use a finite box $0\le u_i<t_i$ with positive side lengths. Permit equations between sums of products of coefficients, powers $u_i^e$ with **fixed** $e$, and factors $c^{u_i}$ for positive parameter bases $c$. Parameters are already terms in the input. Form the polynomial-exponential expression $P(u)$ given by the sum of the squared differences. Choose $B=2^w>P(u)$ on the whole box by bounding each absolute monomial separately at the upper endpoints and adding one to the resulting bound for the exponent $w$.

Give the points consecutive mixed-radix indices $I(u)=\sum_i (\prod_{j<i}t_j)u_i$. The integer

$$
  Z=(B-1)\sum_u P(u)B^{2I(u)}
$$

is a term. Indeed expand the finitely many monomials, then factor each box sum into products of $S_e(t,X)=\sum_{i<t}i^e X^i$, where $X>1$ includes the index factor. The geometric sum gives $S_0$. For $e>0$,

$$
 (X-1)S_e=(t-1)^eX^t-\sum_{i=1}^{t-1}(i^e-(i-1)^e)X^i.
$$

The last polynomial has lower degree, so this is a finite syntactic construction. For signed expressions keep the positive and negative parts separate until the known nonnegative difference is taken.

A block $(B-1)p$ with $0<p<B$ has exactly $w$ one-bits, since its halves in base $B$ are $p-1$ and $B-p$, complementary in $w$ bits. A zero block has none. Thus the number of solutions is $\prod_i t_i-\operatorname{wt}(Z)/w$, where $\operatorname{wt}(Z)$ denotes population count. This proves uniform bounded counting for the indicated equations.

### C. A uniform bounded computation

Here are details of the remaining reduction to B, to make explicit why it works for variable programs.

First, disjointness of two binary masks $u,v<H$ can be imposed by equations of B with unique auxiliary variables. Put $Q=2^{2H+1}$. The masks are disjoint exactly when $\binom{u+v}{u}$ is odd, by the binary expansion of $(1+z)^{u+v}$ over the two-element field, or equivalently the no-carry criterion. The binomial coefficient is digit $u$ in the base-$Q$ expansion of $(1+Q)^{u+v}$. Require

$$
 (1+Q)^u(1+Q)^v=(lQ+2b+1)Q^u+r,
 \qquad r+h+1=Q^u,\qquad 2b+1+c+1=Q.
$$

The variables $l,b,r,h,c$ are uniquely determined if the digit is odd, and no solution exists otherwise. A common strict bound $(1+Q)^{2H+2}$ suffices for them. Containment of $u$ in $v$ is equivalent to $u+t=v$ with $u,t$ disjoint. A partition of a specified mask is a sum with pairwise disjoint summands. When a mask in a disjointness test is an expression, give it a separate variable equated to that expression.

Take a deterministic single-tape computation with an elementary time bound $T$, on unary inputs separated by markers, with a unary output track and a stationary halting state. The initial configuration, including the head, can be written with single bits and intervals of ones by powers of two and subtraction. Choose width $W$ allowing the input plus padding of at least $T+2$ at each end. Encode a cell in row $i$ and column $j$ by bit $Wi+j$. Use the following bounded integer variables.

1. One mask for each cell label, including labels with a head and state. They partition all cells of rows $0$ through $T$. Impose the specified first row and fixed blank borders by containment.
2. One mask for each allowed local transition $(l,c,r)\mapsto c'$ of the deterministic computation. They partition the interior centers of rows $0$ through $T-1$. The set of these centers is the product of an interval mask with a geometric sum of powers of $2^W$. For a transition mask $U$ and cell masks $C_s$ impose the four bit containments
   $$
   U\subseteq 2C_l,\quad U\subseteq C_c,\quad 2U\subseteq C_r,\quad 2^W U\subseteq C_{c'}.
   $$
   Here inclusion denotes containment of one-bits. The interior restriction rules out wrapping across the edges.
3. Add one variable $j<W$ requiring $2^{WT}2^j$ to be contained in the mask of output ones. This latter mask is a sum of the disjoint labels with output bit one.

All main masks and shifted masks fit below $H=2^{W(T+2)+2}$. The equations use only kinds allowed in B. By induction on the rows there is exactly one computation, with unique transition masks and unique auxiliary variables. Consequently the number of solutions, with $j$ free, is precisely the output value, including when it is zero.

Finally one can pass uniformly from elementary codes to these clocked computations. For constants, projections, addition and truncated subtraction use unary scans. For composition substitute the input-size bounds from the earlier computations into the later bound. For a bounded sum or product use a loop, with a common bound $U$ for values and times of all its subcomputations, obtained using the endpoint in a monotone bound. Over $b$ iterations the accumulator stays below $(U+2)^{b+1}$, which also bounds intermediate sums. Unary copying, addition and multiplication take polynomial time in the lengths involved. Enlarge the bound by a polynomial in the input length, loop count, time bound and accumulator bound for the complete loop and tape simulation. All these bounds have term descriptions by A. Equivalently use fixed elementary clocks and an interpreter. The box, equations and expanded terms are constructed by finite recursions on the program and expression codes. Correctness uses ordinary arithmetic induction on those codes and the bounded computation. This gives the uniform version needed for §5 without assuming an elementary bound on the evaluator as the *code* varies.

## Checks and sources

The companion [check-arithmetic-shifts.py](check-arithmetic-shifts.py) checks both two-round Path examples, directly checks the Shift examples at depths one and two, rejects the conflicting orbit in §1, tests the power and zero terms, and checks the addition and remainder identities. Large examples of addition use smaller admissible pads satisfying exactly the inequalities in §4. The checker does not establish the universal principle or formalize the metamathematics.

* Harvey M. Friedman, [*Polynomial Incompleteness*](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2024/09/PAIncomp091324.pdf), 13 September 2024, §1, especially Theorem 1.1 on page 2. This is the source for the two adjacent Ramsey calibrations. The paper refers back to *Adjacent Ramsey Theory* (2010).
* Mihai Prunescu, Lorenzo Sauras-Altuzarra and Joseph M. Shunia, [*A Minimal Substitution Basis for the Kalmár Elementary Functions*](https://arxiv.org/abs/2505.23787), Theorems 1 and 4 for the elementary basis and arithmetic identities, Theorem 18 for earlier single binary bases.
* Mihai Prunescu and Joseph M. Shunia, [*Arithmetic-term representations for the greatest common divisor*](https://arxiv.org/abs/2411.06430), §3, for the coefficient method for the gcd. The appendix uses a finite geometric product for the same count.
